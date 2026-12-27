import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s17994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 90170355744804) (lf 57349) (lf 57349)) (lf 57727649128485) (lf 1126020867216195738) (lf 918841538044854318)) (node (node (lf 22541129293831) (lf 1130517868833275972) (lf 22541129293831) (lf 22541129293831)) (lf 64325255864371) (lf 15906676909) (lf 7527055302971760164908)) (node (node (lf 44533509398541) (lf 828737101985349640) (lf 44533509398541) (lf 44533509398541)) (lf 12953559221) (lf 3219847) (lf 698136016963354636)) (node (node (lf 828746454143238280) (lf 1153012775078117412) (lf 828746454143238280) (lf 828746454143238280)) (lf 130306155323589) (lf 3195235) (lf 85222083657748))) (node (node (node (lf 1335435) (lf 1130512369261789222) (lf 1335435) (lf 1335435)) (lf 11745468587) (lf 1925283) (lf 1008900884195016720)) (node (node (lf 11342520453) (lf 1130522267014070342) (lf 11342520453) (lf 11342520453)) (lf 9002857885867424759956) (lf 17181819088) (lf 15033860148)) (node (node (lf 15944596496403) (lf 91268994875406) (lf 15944596496403) (lf 15944596496403)) (lf 1441187619047702584) (lf 3375389) (lf 891797947766325260)) (node (node (lf 87421510402190) (lf 1071957873766367280) (lf 87421510402190) (lf 87421510402190)) (lf 1843409) (lf 3252619) (lf 140754333892628))) (node (node (node (lf 10000343173) (lf 107762541953072) (lf 10000343173) (lf 10000343173)) (lf 8707709974640019669132) (lf 15906676901) (lf 7527046286976412385308)) (node (node (lf 86321394720907) (lf 1130538760359821392) (lf 86321394720907) (lf 86321394720907)) (lf 516157) (lf 17114783959) (lf 1130480481410842632)) (node (node (lf 6641530511650192507012) (lf 10066722838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11953940565910645915652) (lf 3440941) (lf 698139315632504846)) (node (lf 125905692598437) (lf 9002984002601856041108) (lf 756694357259911184) (lf 85222218334230))) (node (node (node (lf 2617368583) (lf 882806692436803640) (lf 2617368583) (lf 2617368583)) (lf 26941189365777) (lf 16577781959) (lf 6420241649148895789096)) (node (node (lf 96217938911371) (lf 138005219033192) (lf 96217938911371) (lf 96217938911371)) (lf 2056371) (lf 140753864687800) (lf 1130511267736879112)) (node (node (lf 1253401) (lf 13959299120) (lf 1253401) (lf 1253401)) (lf 14027366537) (lf 3178821) (lf 1130517865209397262)) (node (lf 783718705347707014) (lf 14564384921) (lf 94568940027948) (lf 13288824902)))) (node (node (node (node (lf 548871) (lf 972867689868099620) (lf 548871) (lf 548871)) (lf 57728186064937) (lf 140752589652176) (lf 1835203)) (node (node (lf 9740061028098481635332) (lf 1062957274601717828) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 64324987297813) (lf 17114718443) (lf 1008911881190506540)) (node (node (lf 79724190736521) (lf 140746615554056) (lf 79724190736521) (lf 79724190736521)) (lf 12685058205) (lf 3514795) (lf 698140415009931276)) (node (node (lf 1286299) (lf 972867685371478052) (lf 1286299) (lf 1286299)) (lf 8707854109071898132676) (lf 3260777) (lf 1130511268542185492))) (node (node (node (lf 1089541) (lf 1130522264866586662) (lf 1089541) (lf 1089541)) (lf 59926672416805) (lf 7315726437) (lf 1008911879311458320)) (node (node (lf 1006739467) (lf 1130533262130511942) (lf 1006739467) (lf 1006739467)) (lf 35737953542169) (lf 16577880275) (lf 15033958464)) (node (node (lf 46732801187861) (lf 17181032462) (lf 46732801187861) (lf 46732801187861)) (lf 1153027620231151800) (lf 3490077) (lf 972862741059141644)) (node (lf 319523) (lf 14430134419) (lf 3219847) (lf 747682760361295894))) (node (node (node (lf 11074117765) (lf 114359611818032) (lf 11074117765) (lf 11074117765)) (lf 61026184060971) (lf 1892455) (lf 1008918477186629660)) (node (node (lf 95118293082253) (lf 1130533263338471512) (lf 95118293082253) (lf 95118293082253)) (lf 417835) (lf 16577896665) (lf 1130484879457419272)) (node (node (lf 7822230220957683957892) (lf 11006246948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1468229558381068294) (lf 3244337) (lf 16845488142)) (node (lf 6641602578041397330052) (lf 119311441649815) (lf 783715955024183312) (lf 1098963531296833558))) (node (node (node (lf 9597689991) (lf 936849887965347896) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 1621353597059760168) (lf 1008901985317273640)) (node (node (lf 783705509597364358) (lf 140754334613612) (lf 783705509597364358) (lf 783705509597364358)) (lf 9224227824150015983770) (lf 25502318652) (lf 1130522262853320712)) (node (node (lf 48929945346057) (lf 15972810800) (lf 48929945346057) (lf 48929945346057)) (lf 972891882010476680) (lf 3342661) (lf 137998239596558)) (node (lf 1384489) (lf 1843417) (lf 783718705078321192) (lf 14496784472)))) (node (node (node (node (lf 1204357) (lf 1098968479434702884) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 106994141370981130044981282) (lf 6346382602065745772560)) (node (node (lf 92919001325703) (lf 1098986071620747332) (lf 92919001325703) (lf 92919001325703)) (lf 101716973740197) (lf 17114718383) (lf 139653010522156)) (node (node (lf 936828446616682632) (lf 9395634188) (lf 936828446616682632) (lf 936828446616682632)) (lf 12953575599) (lf 3227913) (lf 747682759690207244)) (node (node (lf 1279055281468375052) (lf 8781478931584518651940) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 7449747527) (lf 3244397) (lf 1130517865612050452))) (node (node (node (lf 4630585349) (lf 1130533259983028262) (lf 4630585349) (lf 4630585349)) (lf 90673421184014633310388236) (lf 7852630117) (lf 7527046284777389129752)) (node (node (lf 1155085) (lf 1130537660177088582) (lf 1155085) (lf 1155085)) (lf 12953526453) (lf 13724904574675183108148) (lf 1835222)) (node (node (lf 99516339626131) (lf 90169885884436) (lf 99516339626131) (lf 99516339626131)) (lf 565315) (lf 3227941) (lf 1062934733606715404)) (node (lf 1466531) (lf 64327403610133) (lf 3441021) (lf 1130504671606538262))) (node (node (node (lf 13221798021) (lf 10402725936) (lf 13221798021) (lf 13221798021)) (lf 61026049777679) (lf 7047274535) (lf 918828892587393068)) (node (node (lf 7526974222789667537028) (lf 1130538760896692312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1548443) (lf 16577667257) (lf 738675560167014408)) (node (node (lf 118207768879251) (lf 17181212708) (lf 118207768879251) (lf 118207768879251)) (lf 1035945575395639430) (lf 3277113) (lf 85221681004558)) (node (lf 8412526040113556504708) (lf 1108004270019068054) (lf 774708756306296856) (lf 11141341222))) (node (node (node (lf 10134610055) (lf 1130533261190987832) (lf 10134610055) (lf 10134610055)) (lf 11215841098488869093392) (lf 197919140249640) (lf 112161460944936)) (node (node (lf 1187857) (lf 76974940848136) (lf 1187857) (lf 1187857)) (lf 4362575901) (lf 1153061709118619838) (lf 1130533257969762312)) (node (node (lf 48932092846089) (lf 17181474884) (lf 48932092846089) (lf 48932092846089)) (lf 118761216049288) (lf 3293511) (lf 1130534357884059662)) (node (lf 31339370061863) (lf 1810635) (lf 918841537642201128) (lf 15838961772)))) (node (node (node (node (lf 1204359) (lf 1130504672680280102) (lf 1204359) (lf 1204359)) (lf 92919873962120) (lf 1876131) (lf 92368640737296)) (node (node (lf 92918464454789) (lf 140754334285892) (lf 92918464454789) (lf 92918464454789)) (lf 134702591025301) (lf 17248936145) (lf 1008911881324724270)) (node (node (lf 1543675923) (lf 738667307924226060) (lf 1543675923) (lf 1543675923)) (lf 17114325151) (lf 3408145) (lf 828747552983023628)) (node (node (lf 990878240020267148) (lf 1071946878650482724) (lf 990878240020267148) (lf 990878240020267148)) (lf 1712209) (lf 3482023) (lf 1130533258775068692))) (node (node (node (lf 2483200005) (lf 1130537658029604902) (lf 2483200005) (lf 2483200005)) (lf 846771849111306380) (lf 7852564517) (lf 1008922874964770840)) (node (node (lf 42334217707533) (lf 138002668781648) (lf 42334217707533) (lf 42334217707533)) (lf 12953526441) (lf 205616661282918) (lf 1008922877649125440)) (node (node (lf 117108525703317) (lf 135249863294996) (lf 117108525703317) (lf 117108525703317)) (lf 1613893) (lf 3211559) (lf 1098963530625744908)) (node (lf 88255274414891845003001860) (lf 134704470204565) (lf 3383707) (lf 1130512368188047382))) (node (node (node (lf 1543577607) (lf 130852286480432) (lf 1543577607) (lf 1543577607)) (lf 1071952929991475342) (lf 6912794663) (lf 1835166)) (node (node (lf 7527046286980976582788) (lf 130852286480488) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 1564827) (lf 17248755897) (lf 137997836484616)) (node (node (lf 118208171532435) (lf 17181229094) (lf 118208171532435) (lf 118208171532435)) (lf 14564335815) (lf 3473729) (lf 1130511268139532302)) (node (lf 88859811084653856798556166) (lf 189121973354520) (lf 783715955829489692) (lf 12349300792))) (node (node (node (lf 13355901063) (lf 1130538758749208632) (lf 13355901063) (lf 13355901063)) (lf 16308920467) (lf 7315742797) (lf 1008918477991936040)) (node (node (lf 44531361898505) (lf 9127198728) (lf 44531361898505) (lf 44531361898505)) (lf 499765) (lf 2105569) (lf 1130537656016338952)) (node (node (lf 101715094446217) (lf 6789149506826970382372) (lf 101715094446217) (lf 101715094446217)) (lf 59928820162573) (lf 3211609) (lf 10403086356)) (node (lf 57728185999399) (lf 2056403) (lf 918828892922937388) (lf 16846323828))))) (node (node (node (node (node (lf 286725) (lf 882795697320525860) (lf 286725) (lf 286725)) (lf 57728185999397) (lf 15101304989) (lf 139649655005230)) (node (node (lf 22541666230281) (lf 1130522266879852612) (lf 22541666230281) (lf 22541666230281)) (lf 31339638464533) (lf 15906480301) (lf 1008901985585709100)) (node (node (lf 44533509398537) (lf 972852292208689160) (lf 44533509398537) (lf 44533509398537)) (lf 12953559213) (lf 3285391) (lf 1130481581190922252)) (node (node (lf 972878684850667668) (lf 828752495148138532) (lf 972878684850667668) (lf 972878684850667668)) (lf 114912724033677) (lf 3178857) (lf 137998641790996))) (node (node (node (lf 1597579) (lf 936839992360697894) (lf 1597579) (lf 1597579)) (lf 11611234443) (lf 1990819) (lf 95667175669776)) (node (node (lf 11342585993) (lf 108862053875782) (lf 11342585993) (lf 11342585993)) (lf 9002857884217955877012) (lf 17181802704) (lf 1008911881727377460)) (node (node (lf 29139004497941) (lf 9529851918) (lf 29139004497941) (lf 29139004497941)) (lf 1441187619047702576) (lf 3391773) (lf 1130512367516958732)) (node (node (lf 104464276209814) (lf 140749836845104) (lf 104464276209814) (lf 104464276209814)) (lf 1712273) (lf 3277175) (lf 10403102742))) (node (node (node (lf 11074084997) (lf 138001863180336) (lf 11074084997) (lf 11074084997)) (lf 1062952877763625100) (lf 16443547845) (lf 1008905283046899740)) (node (node (lf 95118293049483) (lf 140754334384208) (lf 95118293049483) (lf 95118293049483)) (lf 499755) (lf 16577781975) (lf 698136016694919176)) (node (node (lf 7822122132367603810436) (lf 738672805482364950) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 14295867589) (lf 3457325) (lf 698140415144149006)) (node (lf 125906229469349) (lf 9003002017000365523092) (lf 774708755769425936) (lf 137998776467478))) (node (node (node (lf 2617434119) (lf 1130511270958104632) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 16577781927) (lf 7527046293573482151976)) (node (node (lf 96217938911367) (lf 17181925480) (lf 96217938911367) (lf 96217938911367)) (lf 1400987) (lf 2089211) (lf 891797947497889800)) (node (node (lf 13745439023113) (lf 14496235568) (lf 13745439023113) (lf 13745439023113)) (lf 14564237449) (lf 3195205) (lf 972862741193359374)) (node (lf 8486285992611741450374) (lf 1777877) (lf 107213927727148) (lf 16845946950)))) (node (node (node (node (lf 77978150488493595035746308) (lf 90170356203556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 57727649128457) (lf 140752589619408) (lf 123158390112320)) (node (node (lf 9740061028098951421958) (lf 1130533261996294212) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 93089501971846011145191444) (lf 16040943791) (lf 7822338316140471222316)) (node (node (lf 114908697059469) (lf 78074720927756) (lf 114908697059469) (lf 114908697059469)) (lf 12684992669) (lf 3547567) (lf 1130485979237498892)) (node (node (lf 1302683) (lf 90166933192740) (lf 1302683) (lf 1302683)) (lf 8117504253868195217548) (lf 3309929) (lf 891797948303196180))) (node (node (node (lf 872488965) (lf 91269867831334) (lf 872488965) (lf 872488965)) (lf 59926672416781) (lf 7852597349) (lf 1008918476381323280)) (node (node (lf 9597722763) (lf 1071965573368102982) (lf 9597722763) (lf 9597722763)) (lf 31339638497305) (lf 16577880243) (lf 17047224384)) (node (node (lf 83418980732527781374738436) (lf 828740400520232974) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 140750441922748) (lf 3522845) (lf 1130522263121756172)) (node (lf 1351843) (lf 1744981) (lf 3375485) (lf 1130494776001740822))) (node (node (node (lf 13221601413) (lf 138002668585008) (lf 13221601413) (lf 13221601413)) (lf 26941189316623) (lf 7449944167) (lf 1008922875233206300)) (node (node (lf 112710479126669) (lf 1071975468972752984) (lf 112710479126669) (lf 112710479126669)) (lf 1414164371881738282) (lf 16577896633) (lf 1130485978969063432)) (node (node (lf 7822230220957885309060) (lf 108862657576996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 15503909063) (lf 3309873) (lf 738675560569667598)) (node (lf 8412526040113757855906) (lf 135804250415255) (lf 810737552788455440) (lf 1130537656955863062))) (node (node (node (lf 10134560903) (lf 1130517868027969592) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 1621353597059760168) (lf 7527082322370501181480)) (node (node (lf 783713206245908618) (lf 1130537662861443182) (lf 783713206245908618) (lf 783713206245908618)) (lf 1548349) (lf 25502253116) (lf 85221278810120)) (node (node (lf 31337759285257) (lf 16375513136) (lf 31337759285257) (lf 31337759285257)) (lf 114362498449544) (lf 3162439) (lf 1062934733740933134)) (node (lf 26940786663461) (lf 15101272217) (lf 878297596123529256) (lf 16846094424)))) (node (node (node (node (lf 1335429) (lf 1107975678689460260) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 1892581) (lf 1008892088101863440)) (node (node (lf 10268778631) (lf 1130537660042870852) (lf 10268778631) (lf 10268778631)) (lf 103916265447589) (lf 1144045712696983726) (lf 1008905284254859310)) (node (node (lf 114358941237388) (lf 114358605185036) (lf 114358941237388) (lf 114358941237388)) (lf 12953575583) (lf 3293449) (lf 1130494775330652172)) (node (node (lf 156134677913620) (lf 8781532974780047196196) (lf 156134677913620) (lf 156134677913620)) (lf 5436399631) (lf 3309933) (lf 1130522263658627092))) (node (node (node (lf 1409392645) (lf 1071947981182058534) (lf 1409392645) (lf 1409392645)) (lf 90673421238059478307651596) (lf 7315693637) (lf 1008905282778464280)) (node (node (lf 42333143932939) (lf 140754334302278) (lf 42333143932939) (lf 42333143932939)) (lf 101716973658265) (lf 16443416757) (lf 2080992)) (node (node (lf 117108525670547) (lf 9932505108) (lf 117108525670547) (lf 117108525670547)) (lf 581699) (lf 3309861) (lf 1130533258238197772)) (node (lf 1351717) (lf 64327135043605) (lf 3473789) (lf 882790749182656534))) (node (node (node (lf 7231862348606289805445) (lf 16845176880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 131403384938639) (lf 7449927719) (lf 123156846329900)) (node (node (lf 7527046280383705464964) (lf 140754334449752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 2056381) (lf 17248985305) (lf 747682759421771784)) (node (node (lf 87421443301511) (lf 11140464678) (lf 87421443301511) (lf 87421443301511)) (lf 14027382981) (lf 3359035) (lf 137998239137806)) (node (lf 1368103) (lf 1108004270018969750) (lf 756694358065217564) (lf 16845684774))) (node (node (node (lf 11208351879) (lf 1071957876786708536) (lf 11208351879) (lf 11208351879)) (lf 11215908654132547092496) (lf 7449976939) (lf 15033761832)) (node (node (lf 9346855575561) (lf 78074452492296) (lf 9346855575561) (lf 9346855575561)) (lf 532541) (lf 1153061709118554302) (lf 1071941932593037320)) (node (node (lf 84122774184073) (lf 2097256) (lf 84122774184073) (lf 84122774184073)) (lf 1679437) (lf 3391821) (lf 1130538755930636302)) (node (lf 26940786663433) (lf 2056413) (lf 123156577935400) (lf 16846258284)))) (node (node (node (node (lf 1335431) (lf 882796796832153638) (lf 1335431) (lf 1335431)) (lf 101166412513416) (lf 1892547) (lf 7527028265980833103888)) (node (node (lf 9731907717) (lf 936857584546742342) (lf 9731907717) (lf 9731907717)) (lf 134702322458773) (lf 17248919761) (lf 963882482120884270)) (node (node (lf 10134659219) (lf 7969732107153134878732) (lf 10134659219) (lf 10134659219)) (lf 1581121) (lf 3457297) (lf 1130504670935449612)) (node (node (lf 990895282651873428) (lf 9076870031144286797860) (lf 990895282651873428) (lf 990895282651873428)) (lf 5436448785) (lf 3195253) (lf 1071941933398343700))) (node (node (node (lf 4630683653) (lf 1107976778201088038) (lf 4630683653) (lf 4630683653)) (lf 1062952877763674276) (lf 6778560549) (lf 1008898685977034780)) (node (node (lf 42334217805837) (lf 1071971070926241872) (lf 42334217805837) (lf 42334217805837)) (lf 12953526425) (lf 17114783987) (lf 139653010686016)) (node (node (lf 117110136316053) (lf 17181081620) (lf 117110136316053) (lf 117110136316053)) (lf 11953940565911115702338) (lf 3309863) (lf 1130537656284774412)) (node (lf 88255274414894044026257412) (lf 9003002018649834406084) (lf 734170311808974864) (lf 936833944711200790))) (node (node (node (lf 2617319431) (lf 138004682096688) (lf 2617319431) (lf 2617319431)) (lf 1071961176664260750) (lf 16577847527) (lf 123158188507200)) (node (node (lf 1171471) (lf 138004682096744) (lf 1171471) (lf 1171471)) (lf 2056383) (lf 140753999134936) (lf 828747552714588168)) (node (node (lf 711652314142883974) (lf 12348489776) (lf 711652314142883974) (lf 711652314142883974)) (lf 14027382921) (lf 3506497) (lf 891797947900542990)) (node (lf 10847144904496058220550) (lf 15101272279) (lf 10940022812) (lf 16845832248))) (node (node (node (lf 13356032135) (lf 891820488761327684) (lf 13356032135) (lf 13356032135)) (lf 1089970077883973778) (lf 7315497005) (lf 1008922876038512680)) (node (node (lf 44533509398543) (lf 114358336749576) (lf 44533509398543) (lf 44533509398543)) (lf 4094009373) (lf 2105537) (lf 1107970729612066824)) (node (node (lf 119307280490633) (lf 7305658340891777351716) (lf 119307280490633) (lf 119307280490633)) (lf 59928551661581) (lf 3277145) (lf 738675560972320788)) (node (lf 57727112241161) (lf 1728667) (lf 918841537910636588) (lf 16846340214))))) (node (node (node (node (node (lf 155655) (lf 891802896575283236) (lf 155655) (lf 155655)) (lf 57727112224777) (lf 14832803997) (lf 12080930868)) (node (node (lf 79790579942186610048679940) (lf 107762542248004) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 64325255864357) (lf 1067481769849749676) (lf 7527082324569524437036)) (node (node (lf 10035389090457605750796) (lf 74773770403848) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12953559197) (lf 3318163) (lf 698139315498287116)) (node (node (lf 972878684850667656) (lf 882795691481890852) (lf 972878684850667656) (lf 972878684850667656)) (lf 130306155323533) (lf 3211625) (lf 1130504671472320532))) (node (node (node (lf 1335443) (lf 1130517866820010022) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 8929278100447367282850) (lf 1008901983706660880)) (node (node (lf 11342651529) (lf 138001997692998) (lf 11342651529) (lf 11342651529)) (lf 1515577) (lf 7986913395) (lf 1008918478797242420)) (node (node (lf 46731190542357) (lf 114358739402766) (lf 46731190542357) (lf 46731190542357)) (lf 1441187619047669808) (lf 3440925) (lf 936833944040112140)) (node (lf 104464276209806) (lf 14295916691) (lf 3449251) (lf 16845553686))) (node (node (node (lf 13221568645) (lf 108862053597232) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 16443547813) (lf 15033663516)) (node (node (lf 95117487743109) (lf 118757658525784) (lf 95117487743109) (lf 95117487743109)) (lf 516147) (lf 1144050111280365782) (lf 1130481580922486792)) (node (node (lf 7822230220957885309074) (lf 972859988790083606) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8412670172895966150788) (lf 3178801) (lf 1130485979371716622)) (node (lf 125905424130181) (lf 9003002018649834291348) (lf 774698305241579536) (lf 1130533258909286422))) (node (node (node (lf 4764917767) (lf 891813891691561016) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 15503777959) (lf 95668786282536)) (node (node (lf 6420178585566483398790) (lf 1130534364192292972) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 2056363) (lf 2056435) (lf 1130512367248523272)) (node (node (lf 48929945346069) (lf 852016) (lf 48929945346069) (lf 48929945346069)) (lf 14564335753) (lf 3227973) (lf 1130522263255973902)) (node (lf 1035920284480454790) (lf 14564368537) (lf 774711505823563816) (lf 13959913552)))) (node (node (node (node (lf 1106053) (lf 1062939682415673380) (lf 1106053) (lf 1106053)) (lf 57728185999369) (lf 843877) (lf 17047486627)) (node (node (lf 9740061028098951421956) (lf 1071964473856475204) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 93091568025198314593337380) (lf 17114718439) (lf 1008918478260371500)) (node (node (lf 114908697059465) (lf 81373255860236) (lf 114908697059465) (lf 114908697059465)) (lf 1564735) (lf 3178761) (lf 10403020812)) (node (node (lf 1269907) (lf 1071946878650023972) (lf 1269907) (lf 1269907)) (lf 8707854109071898132620) (lf 3342697) (lf 1130512368053829652))) (node (node (node (lf 1409359877) (lf 137999850209318) (lf 1409359877) (lf 1409359877)) (lf 59926403915789) (lf 7047258181) (lf 1008892088638734360)) (node (node (lf 11476787339) (lf 1130534361642156102) (lf 11476787339) (lf 11476787339)) (lf 35737953443865) (lf 2007157) (lf 15034056780)) (node (node (lf 86321931657363) (lf 140747018207246) (lf 86321931657363) (lf 86321931657363)) (lf 140750441922744) (lf 3178789) (lf 85221547245580)) (node (lf 1368227) (lf 64327403610181) (lf 3391869) (lf 85222217875478))) (node (node (node (lf 11074183301) (lf 118757658394672) (lf 11074183301) (lf 11074183301)) (lf 61026184060967) (lf 7986815079) (lf 139653010391068)) (node (node (lf 95118293049477) (lf 1130534362850115672) (lf 95118293049477) (lf 95118293049477)) (lf 1564861) (lf 17249001689) (lf 10402988040)) (node (node (lf 1237015) (lf 114360215797796) (lf 1237015) (lf 1237015)) (lf 14430036103) (lf 3424565) (lf 747682759824424974)) (node (lf 8412490009117514285188) (lf 135804116066455) (lf 10939924496) (lf 1130538756467507222))) (node (node (node (lf 11208302727) (lf 1130522266074546232) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 1621353597059760168) (lf 7822230227550390878248)) (node (node (lf 783713206245908614) (lf 1108016360619688046) (lf 783713206245908614) (lf 783713206245908614)) (lf 4362575925) (lf 208914994790460) (lf 137997836943368)) (node (node (lf 48929945329673) (lf 16509747248) (lf 48929945329673) (lf 48929945329673)) (lf 118760544960648) (lf 3211591) (lf 1130533258372415502)) (node (lf 22542605918217) (lf 1777817) (lf 11275624488) (lf 1269864)))) (node (node (node (node (lf 1597573) (lf 91269867372582) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 1990885) (lf 756691608480841744)) (node (node (lf 11342520455) (lf 1107993270875504708) (lf 11342520455) (lf 11342520455)) (lf 101716973625493) (lf 17248936173) (lf 15033810990)) (node (node (lf 114358941237384) (lf 129751768203276) (lf 114358941237384) (lf 114358941237384)) (lf 12819226783) (lf 3326217) (lf 85221546786828)) (node (node (lf 156134677913612) (lf 891802893152731172) (lf 156134677913612) (lf 156134677913612)) (lf 7449747471) (lf 3342701) (lf 85222084116500))) (node (node (node (lf 2483134469) (lf 1130534359494672422) (lf 2483134469) (lf 2483134469)) (lf 90673421238059478307602444) (lf 7315693605) (lf 15033630744)) (node (node (lf 24740957921293) (lf 1130522267685158992) (lf 24740957921293) (lf 24740957921293)) (lf 12416622761) (lf 1103514964915290292) (lf 7822338327135587500096)) (node (node (lf 86321931657349) (lf 9932963860) (lf 86321931657349) (lf 86321931657349)) (lf 1614019) (lf 3326245) (lf 1071941932861472780)) (node (lf 29140078370853) (lf 134704738771141) (lf 3506557) (lf 1130511268676403222))) (node (node (node (lf 1105927) (lf 129752774836272) (lf 1105927) (lf 1105927)) (lf 855780147877691534) (lf 7986798663) (lf 123156980547630)) (node (node (lf 7527046286980976582794) (lf 129752774836328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1564851) (lf 17248985273) (lf 1130494775062216712)) (node (node (lf 118208171548823) (lf 11140923430) (lf 118208171548823) (lf 118208171548823)) (lf 14564253893) (lf 3350935) (lf 1130504671069667342)) (node (lf 10846892702916925472774) (lf 1108003719927611542) (lf 774708756574732316) (lf 1269808))) (node (node (node (lf 13355835527) (lf 1130534360702631992) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 16040960235) (lf 1008911880922071080)) (node (node (lf 26939175854093) (lf 666607514862911496) (lf 26939175854093) (lf 26939175854093)) (lf 4094074925) (lf 1148555360443678910) (lf 1130534357481406472)) (node (node (lf 101715094462613) (lf 135255768875116) (lf 101715094462613) (lf 101715094462613)) (lf 59928820162629) (lf 3457357) (lf 698140415546802196)) (node (lf 57727649128487) (lf 1810587) (lf 810742501865848876) (lf 15973179502)))) (node (node (node (node (lf 1597575) (lf 1130511269750145062) (lf 1597575) (lf 1597575)) (lf 101166412497032) (lf 1892515) (lf 6641602564839673528336)) (node (node (lf 92919001325701) (lf 1130517868967493702) (lf 92919001325701) (lf 92919001325701)) (lf 6936804533563976614036) (lf 17181819116) (lf 1008918478394589230)) (node (node (lf 7748434236364146507923) (lf 7969876222341210996748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11806208975238779568176) (lf 3490065) (lf 882790748511567884)) (node (node (lf 990895282651873420) (lf 91266444820518) (lf 990895282651873420) (lf 990895282651873420)) (lf 1712333) (lf 3309941) (lf 1130534358286712852))) (node (node (node (lf 4630814725) (lf 1130538757541249062) (lf 4630814725) (lf 4630814725)) (lf 1062944631225090188) (lf 16443613413) (lf 6641602571436743295004)) (node (node (lf 80999653353768227677749252) (lf 1130534362313244752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12416524441) (lf 16577880279) (lf 139653010784332)) (node (node (lf 99516339626117) (lf 738671705970737172) (lf 99516339626117) (lf 99516339626117)) (lf 11953868503918561476612) (lf 3326247) (lf 1107970729880502284)) (node (lf 99517413531813) (lf 8117540287063797563540) (lf 734172510832263184) (lf 1130517865746268182))) (node (node (node (lf 4764803079) (lf 138005084799024) (lf 4764803079) (lf 4764803079)) (lf 1071961176664227982) (lf 16040911047) (lf 123158993813580)) (node (node (lf 3154255887) (lf 138005084799080) (lf 3154255887) (lf 3154255887)) (lf 1466539) (lf 135256306548920) (lf 1130504670667014152)) (node (node (lf 7895918115861830975622) (lf 13153894448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14564253833) (lf 3522881) (lf 1130512367651176462)) (node (lf 96218610196615) (lf 1777879) (lf 918841536836894748) (lf 13154607172))) (node (node (node (lf 1122313) (lf 1130512371275055172) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 13429720636300764741676) (lf 1144030864859627560)) (node (node (lf 26939175837705) (lf 738665108900970504) (lf 26939175837705) (lf 26939175837705)) (lf 499757) (lf 3162371) (lf 1130538755527983112)) (node (node (lf 119309428007061) (lf 747687705076613156) (lf 119309428007061) (lf 119309428007061)) (lf 1495239061920055308) (lf 3318163) (lf 747682760227078164)) (node (lf 31339370061861) (lf 2056395) (lf 11678277678) (lf 2097403))))) (node (node (node (node (node (lf 286727) (lf 1130512369127571492) (lf 286727) (lf 286727)) (lf 31339370061833) (lf 140752589652184) (lf 12886237248)) (node (node (lf 9740061023700435124228) (lf 138001863475268) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 64325255864341) (lf 1957999) (lf 15033794604)) (node (node (lf 10035389090457605734408) (lf 1107960283043069960) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685058221) (lf 3350935) (lf 1130484879725854732)) (node (node (lf 972878684850651272) (lf 891802890870849572) (lf 972878684850651272) (lf 972878684850651272)) (lf 130305886822541) (lf 3228009) (lf 882790749048438804))) (node (node (node (lf 7158066364012550996100) (lf 972868789379727398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 26941055082509) (lf 1876069) (lf 15033565200)) (node (node (lf 6198790635083801870468) (lf 1062958374113345606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737953542185) (lf 16577896691) (lf 1008922876843819060)) (node (node (lf 46732801155093) (lf 130851414065166) (lf 46732801155093) (lf 46732801155093)) (lf 1441187618913452080) (lf 3473693) (lf 1130517865075179532)) (node (lf 303139) (lf 16309215443) (lf 3187075) (lf 738675561106538518))) (node (node (node (lf 10000375941) (lf 138001997414448) (lf 10000375941) (lf 10000375941)) (lf 26941189349415) (lf 15369543845) (lf 1008911880116764700)) (node (node (lf 112709673787525) (lf 138003205652568) (lf 112709673787525) (lf 112709673787525)) (lf 516139) (lf 17249001717) (lf 698139315229851656)) (node (node (lf 7822230218758660702340) (lf 91270471270436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1630279) (lf 3211569) (lf 10403037198)) (node (lf 125906229502117) (lf 135804250415303) (lf 878296495001272336) (lf 1130534358420930582))) (node (node (node (lf 4765048839) (lf 1130512370469748792) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 197919140266084) (lf 7527055300772736909352)) (node (node (lf 711647915559436422) (lf 1130537662727225452) (lf 711647915559436422) (lf 711647915559436422)) (lf 2056347) (lf 2056427) (lf 1130517864806744072)) (node (node (lf 31337759301641) (lf 15838576688) (lf 31337759301641) (lf 31337759301641)) (lf 118761216065732) (lf 3293509) (lf 85221681463310)) (node (lf 1035923583015338118) (lf 14564368537) (lf 878296496611885096) (lf 16846028880)))) (node (node (node (node (lf 1138821) (lf 1071946881670430756) (lf 1138821) (lf 1138821)) (lf 101716168335525) (lf 876647) (lf 6198808649475800924176)) (node (node (lf 9731907719) (lf 1130534361507938372) (lf 9731907719) (lf 9731907719)) (lf 93091568025198314593337364) (lf 16040911023) (lf 1144026467081486380)) (node (node (lf 114908697043081) (lf 90169349013516) (lf 114908697043081) (lf 114908697043081)) (lf 4362592303) (lf 3211529) (lf 738675560435449868)) (node (node (lf 1269899) (lf 828752498369429540) (lf 1269899) (lf 1269899)) (lf 8707854107422429315212) (lf 3195245) (lf 936833944576983060))) (node (node (node (lf 2483101701) (lf 1062940781927301158) (lf 2483101701) (lf 2483101701)) (lf 90671650296583557193433100) (lf 7047258149) (lf 1144006674529714200)) (node (node (lf 7453250302387237781643) (lf 1098987171132375110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1405154423310975000) (lf 7852433461) (lf 15034122324)) (node (node (lf 99516071190675) (lf 675621311187435540) (lf 99516071190675) (lf 99516071190675)) (lf 140750441906360) (lf 3195173) (lf 137998105378828)) (node (lf 1400995) (lf 48933972254741) (lf 3416479) (lf 137998776008726))) (node (node (node (lf 13221666949) (lf 138003205521456) (lf 13221666949) (lf 13221666949)) (lf 61026184060943) (lf 7047274567) (lf 123156577894440)) (node (node (lf 6346382602072256233604) (lf 1130537661385048152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1548459) (lf 17249001657) (lf 16845438984)) (node (node (lf 87421443301523) (lf 11006705700) (lf 87421443301523) (lf 87421443301523)) (lf 127008023044231) (lf 3178809) (lf 1130494775464869902)) (node (lf 8412526037914533249156) (lf 972895731106496662) (lf 918841536031588368) (lf 11007123492))) (node (node (node (lf 13355786375) (lf 138001058168888) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 197919140266024) (lf 1008905283852206120)) (node (node (lf 783713206178758790) (lf 1130538762373087342) (lf 783713206178758790) (lf 783713206178758790)) (lf 4362575917) (lf 9445881521099734106302) (lf 1062934733338279944)) (node (node (lf 48932092846101) (lf 2097200) (lf 48932092846101) (lf 48932092846101)) (lf 118761216065672) (lf 3260743) (lf 1071941932995690510)) (node (lf 57727112241189) (lf 1810643) (lf 918826693899681832) (lf 2056296)))) (node (node (node (node (lf 1138823) (lf 137999849750566) (lf 1138823) (lf 1138823)) (lf 101166412513444) (lf 1876163) (lf 6346436645261274316816)) (node (node (lf 84122371432581) (lf 1130538759554515012) (lf 84122371432581) (lf 84122371432581)) (lf 134702591025317) (lf 16040960209) (lf 17047076910)) (node (node (lf 114358941221000) (lf 17181016076) (lf 114358941221000) (lf 114358941221000)) (lf 17114325167) (lf 3244301) (lf 137998104920076)) (node (node (lf 846763051944411276) (lf 972867686445547556) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449665551) (lf 3285391) (lf 137998642249748))) (node (node (node (lf 4630618117) (lf 1098969578946330662) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 7852564549) (lf 963886878691065880)) (node (node (lf 42333143965709) (lf 114359612014672) (lf 42333143965709) (lf 42333143965709)) (lf 12416622745) (lf 2023543) (lf 1008918479602548800)) (node (node (lf 99516339658901) (lf 134150351650836) (lf 99516339658901) (lf 99516339658901)) (lf 1630403) (lf 3162407) (lf 1130534357749841932)) (node (lf 88255274378863047984037892) (lf 119311307415701) (lf 3539325) (lf 891797948437413910))) (node (node (node (lf 1006706695) (lf 138004547862576) (lf 1006706695) (lf 1006706695)) (lf 1071961176664260774) (lf 7986798631) (lf 123157383200820)) (node (node (lf 7527046286980775231620) (lf 138004547862632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1564843) (lf 16443449529) (lf 85221278351368)) (node (node (lf 118207768879239) (lf 130853024677926) (lf 118207768879239) (lf 118207768879239)) (lf 13356277897) (lf 3408193) (lf 882790748645785614)) (node (lf 10847144907794660253730) (lf 1777753) (lf 878296495806578716) (lf 2056240))) (node (node (node (lf 11208417415) (lf 1130537659237564472) (lf 11208417415) (lf 11208417415)) (lf 16308936883) (lf 1941613) (lf 7822338313941447966760)) (node (node (lf 26939175854089) (lf 675614714117668872) (lf 26939175854089) (lf 26939175854089)) (lf 4094074909) (lf 2105599) (lf 1098963530357309448)) (node (node (lf 101715094462601) (lf 747687701318516772) (lf 101715094462601) (lf 101715094462601)) (lf 44535388872717) (lf 3490125) (lf 1130485979774369812)) (node (lf 31338833174537) (lf 1728715) (lf 11544059948) (lf 16846274670)))) (node (node (node (node (lf 1204363) (lf 891803996086911014) (lf 1204363) (lf 1204363)) (lf 3154485291) (lf 1925315) (lf 7527046280379342618640)) (node (node (lf 10268778629) (lf 972886381565771846) (lf 10268778629) (lf 10268778629)) (lf 9002857885867424759972) (lf 15973843152) (lf 139653010538542)) (node (node (lf 1220629) (lf 90169483231246) (lf 1220629) (lf 1220629)) (lf 11806208975238779568176) (lf 3195157) (lf 1130511268005314572)) (node (node (lf 855771350710796430) (lf 891813885987192880) (lf 855771350710796430) (lf 855771350710796430)) (lf 14027432081) (lf 3162487) (lf 1130537656821645332))) (node (node (node (lf 9463472261) (lf 138001057775664) (lf 9463472261) (lf 9463472261)) (lf 1062952877763674252) (lf 15906676933) (lf 94568469331996)) (node (node (lf 81000834017446539126980612) (lf 1130537660848177232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 864792845361676440) (lf 17114783975) (lf 698134917183275016)) (node (node (lf 117108525670533) (lf 972858889278455828) (lf 117108525670533) (lf 117108525670533)) (lf 11953940561512599404548) (lf 3391789) (lf 140754333827084)) (node (lf 95119098552453) (lf 9003002018649834406036) (lf 878287698908119056) (lf 1130522263792844822))) (node (node (node (lf 1543626759) (lf 138005219033136) (lf 1543626759) (lf 1543626759)) (lf 35737416622125) (lf 16040911015) (lf 17047486622)) (node (node (lf 87420906365067) (lf 135250333057128) (lf 87420906365067) (lf 87420906365067)) (lf 1466523) (lf 140753998905528) (lf 882790748243132424)) (node (node (lf 963853893275631750) (lf 13288128560) (lf 963853893275631750) (lf 963853893275631750)) (lf 14564335813) (lf 3547567) (lf 936833944174329870)) (node (lf 127005338443943) (lf 14564384921) (lf 107213659291688) (lf 16845930564))) (node (node (node (lf 13745036271623) (lf 936856485035114564) (lf 13745036271623) (lf 13745036271623)) (lf 31339638579221) (lf 15906726061) (lf 139653010489384)) (node (node (lf 44531361882121) (lf 747672308155727880) (lf 44531361882121) (lf 44531361882121)) (lf 499741) (lf 3195139) (lf 140754333794312)) (node (node (lf 119309428007049) (lf 8781397866791225835556) (lf 119309428007049) (lf 119309428007049)) (lf 1495254455284244492) (lf 3514795) (lf 1130494775867523092)) (node (lf 26940786647049) (lf 1663131) (lf 918829992434565166) (lf 747687708499165220))))))
set_option maxRecDepth 524288 in
private def p17994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c62be85708aeb16642ba451b8b32146a2a6c5a50a9915ce2d7857289fb165c2d1400b8b4e13f400541998312066250cc067147d080e0d58a18836f10d40db4039840600e208ec18d023913c627184f089e7138c27941e3835a078a0cbc189032d07460d581d0839f06ac0e741cb8356072a0e6c1ab039907860d681e0868b0cd41a2427b836209ea0e4c1ab039106860c581a0833f062c0cf4a6985fe13a2533c07713b1036627180d8939b01ec4e64a65829e009a06fc0df004d0b3e25384c483b711440d4853d03b5090e216856714c508f611e82cf0485298e01d8a2c93df07d44f741e5835a117c0f24a6180da084c4ec4a33841211aa4f6c1f5035215ec12689ec93df06a412689ee8acf28cc2b34a5f82be007c0744a5d8076153c4db8a2c94b707e429e845694b3029c00780e8810302042b649d9835a2762516c331085a28b252bc52306390d261998348945311445144a5580f6273a1a0c3310681294e0d481da94a303cc0434a4f80ee079a526c02d02da0222518c1a9146116062288580949710b4524c44b08d528f607e8086942710ac50d458d8b1a14522d4ca130a29163e2d4858e938b10dc1d984b08a0307dc28084568b7308ac219837b148d154e29b8270859716e42a982ca8b0306a40f98a3c878b06b44e243c187820fbc1e2454580ce16020ccc405033114de2a28536948f11cc23e4a458532051251bc0ab01e203a220dc41b083a009a515c24501d116061998a2b147e28dc2b845638b52158c51744bb89761092208c5a90b0210422cfc1ad03c914162828566811b169c2cf408b811600040464a43866200c41a049e982ea27a24f8c9f10ac529060188a2e88af06a422b81da947f06a422c81da93ef06a40b389f7011528f612581d8947709140774a39866628aa29ec58d0a7928de2be853a946b15c4519c4670afa162a518c24d03b128be1988437075a0d02516c3af068116362aa858d08d128ae22a83488a2715f42894039834e00e2512c1a9144928a60d481f903b627ac2374a27802200340ad4a2588a2018c0ed49c580f62712511c15507a128860d580490391287e08d8140942b0e841f48a14943b02e40d1847b046616ce2d985438b32150a50dc44f08d9286622381d0942f046c0ae4a1589f2102a509c5550b1906de0d38035045a06da508c11b028d147e23681a7045a00d428f4a0f857213ec1964a0d8156034a505c11b0156009a0f3c1ad08c6079a504c31113a9281e15c832c833b06240ce4a0581560342501c18f03120342500c56d0b3716a42cd49ff8156039a4fec1af0446009a4fdc33300ce0d224fcc1ad08be10924fbc1db13eb03b428649f3810e14be29789f18b52143a2d0c5870a9316842a449ef88d627b60ec89eb81da160a2a2c5a70a89274e00c801f01cd12a621284e5095210024e4c1a7138206ea18fc30f063d0cfe198833e8ad7169c2b549559392274c4aa81eb129d274e10081f5128d27264a4896503de254a4dec1a7036d26ee198842d067d00e6141842f007206e22a7c42d08d9140615785370b4e153a27fc4ff020203d449244ff921603ec48943518236050a06cc31909e5035606a800f01b10cf61ce84a283470bf423d84ea8297062c0d14145828a00440a5432f8356010c2228297042a073a196c32f059a0cb2040c00b0a0213fa03fc07900fd00260048001137901fe19b83cd08c20d42002c05d01fa00144af4007885e06da002c0fd00b2250400280fd00b6015c02a892312a625a412989cc800b03f407f896101fa020403f805b00ba01544a981ad06b225944b183530896257400389c9067a00144a4837b075a24cc4b3896b009a110414d81cf1376274a2bdc44b08dd0cf600480010679140e25984dc87b3140c2bd83d893d3046c0af44f589c613d22a8c5970aa126ee232833701fa020402b80551246094c1a8896912ca0d641e6896d13760dec00389671292083c24d84de93cf0cd40d58051004d27961d583d893c72784236459d844208e2282c5050b391dbe3b8876f080127862bc8584825715f42b34005875e0014000812a8af316a429745358236013414d8146800f112c21680070002272423680b90a3f16340db85078a0e14d2057c18f015d0cf6216846d136e0d02095c3d9067a15e42d480b70a3e04aa4dec3d9137a0d024efc5970af527764da875093b706fc01349bb889a26ea4ecc46303c9275e0d681e6827f046c0ad4133827e04cc01349d58442096a4e9c95f139a254a09cc4050271274619b8350939f0cdc2328350939b06b423281e69397159428bc5a10a2d272622589ba934b0fb44d245918b4216424e3c5a90ac5271623281e493870024000843308fa0cfc2c885a10ac914fe2d7853e9383159c2be8532937f0c0c4d5433d8012000419e83d9137b158c2d4857889df138c27749bb80120004216833f137311b44dbc5630b5216124dac18b031e039a4d9c54d0b4a16c24d8c22104ad26be19385b4935b06bc0d882e89357088411f455b8aba0c82291c5570a3b16bc29145098ab60414284851c935306f41838238934f0a44110830705d115762d6855681db169c29b40eb81d6005c076450b8a1615720d2c18b034916b62d785ac8a530c1c11d43278a1214a20cdc1050a4616bc28c4139831204e40cd43258312066a160c32705820c924d2c0a5030d) (ReplayFast.packedGroup 6 0x6242ea83ff07ea0ce41c785f9016e170c453c0a304311dae16882e3047e00d44178731031e062c19a83371112229c01b845900ce23544068227087607ac4de876b0a59235620b81cd161e23523b5c0ed12f2076451d876a961f07a44178337114e019c22c8335111210b4587857106912c3e22c8abc8ddf0434072403587fe06341fa818f035a009c19a8337082e0e3c01a87311112229c01b8b0f101a07340f482110dde235407e8b1380ba113c588c42d151d2c3e19a8889006e062411385fb0bae02dc46a85c7066e229c10080070bce14cc05185130dde2c3602e8086806b0fd41ff8335071e0cdc5868229086a17ec01a871d0e4200f4587872c806b0cd401a837b110a08a419b833510f610d4587c44f04022872586c417066e0cd40c48b0d045617ec2eb837b06f202dc43f83a30b8d2c360c681890e3a1c843878433039a07a410782110e321afc396803100ba113c23585850b16271c289834101120eac0b0816b02861c12585c0670b012c26114870e960f06b40c6818f160e07a410586bf0086009c20b81cc960f063c0c689e70e3a112c0d68b03004e0cdc20b8721039a0e5c108846b0e021afc2c5803100ba144c0438b0581e226d2581c18f031a279c38e80290086013435f870513da11ac1d9858b0e72144c2228b0102d61c6410781ca9603063c0c5808b159203c4073870095ff0e8c4da4081810228e20e5c29703952bf605d819495f708640d58027038a109257cc55b09d50fde0d781ad04a906860aa81a0858705540a5423587ee0f42118c235058608c257bc2fb016a065257ac4c109bd2bce18b825d898213c212cc25d05ae0962574c30915d12bc624884f295df055c0c244f3862e13ca2afc4f9080d087e10f82610abd2bb609683a902392bae03981e095d304dc0cb413f80ee04fa4d9c9b305192b9e23d84ec95cb111426e4ae3890211fc212431f854e0c7a570c2f9095e13a20dec1bd05392b7e09d83be851f0be414784e895bb124418b825700e6096a4cec1ed13392b6e11c8441039d2b661818ad2857713ec15d4ad780e6009a15dc2bb06592b560918192851f26cc14743db87b6101a569c311065515562aa85b495a311140e54acf81920672566c04d039129f621d8a7c959707f453e4ac980ae03dc0424a7b82d629ec297808a958f03b450c4ac580e62622561c02f01fa27cc5524ac181120014045499988a2266255fc0870a26162c50d4a4d805a29344f88a2c94670ecc5194abd8b1611aa2ccc0730b312aee228846c957311442a74ab788a2015c55ac50d156703b45294ab1805a29b2557c3c913a12ab608a80d4955701dc2cf4aa9809a111414d81ce954f00ac54f4aa5885e29f2551c44700a20d12550ca6b01152a7e5358086953b113c0178a9b885e2a3a54cc031011129ae2898a6a952f10bc22589e314f916362c68a518056015c5284a9582360a540a34a93841e0f12548c02b089603fc547c58d010d2a36289858b0af52a2e1138270951310e453e4a3188a628c2543c295039d28ae1d78a2a950b021c541c9f503b12a0623281e294ff01a408480ab132529f601a8227137929ee01d8283037129e60318a5294ef11140e74a7593c211ba2d0c2710b4211ba536c3af068126e601e842f13720d0251fc201145710ec4de89c1068128764f18006942f111c0e749f785ae08fa1ecc4470399046648f808187b215ba019c119015200cc040417780d605dc05340818666020448f49cf808607224e5c42f13c52666217846c928711444a1499788a207ec0ec4995803e057a4c9c45900ce03b451581d8931b120c24f498984a6261e22f89d681bf046c06f8a168b33094c2cc497b93ee16ba4a7c585138e0e6c4dd494b885a264a48fc0650691017e48f8a3f00bd24f61dc834480bf252c02f806d139d168e189832a80bf247c51f805e817f10cc0548037045602fc4e5833e80bf253402f897b00de29b22bbc3bb028d017e02f898906ba265202fc577129a265403783570b460f5c4a7805f1279168e1ca899913a207d422e898c8aef168c4a6898700de0d5c2bb4995943a261a4c4c989132e11c60fa8470930f261c238899493df0dd44dd49e9885228d24cdc42908cd264e2b385ae93230a641dd432986220ca24c2c45d13a115de030839513322744230845d1336264c2bb899080bf017c2388985085a076a4a1c9ef12f924f62388989127a2612238c47112f924f6228854f14ba160c076897d128627a449e4a73938e29c62c2846e94df0c640d24a6d872a274422e897e94d7162c237447181da11c24ccc39513a211744cc4a5b885611b22d7c0370b5d28fe1c9894c946710dc1a0498f936e0cc24c1c42d0b0125e612581d88b47168c4c7897903ea260a2bbc42d0aed11c62c1846f88e210342374807900a201c2004a1d932a25ec0fa898693ef26dc2a749ef93d6153a4f6c54f085a00ec2c289c7068125f6030824b08a207622d7c3771375169e27084a709bd169621584708b47168c4c581f112f9168e0fc820912ed166622f81e28b2f10b450d41f783ee27da2c0c45113dd15fe2148a328afb11444f6457788a2296a280c05b0a01157e17e8a1c8677015c2c04007834e001a0ddc1a7037506e60d381b886630cc419d41d5835207520ecc1a903b1075e0d481d68a57157c29545558afe15da28ac5550a29)) (q (ReplayFast.packedGroup 6 0x187a059c1890c820b441fa82df07f60a8c1e1868502521a2a054c0290d7e011402180410e3a17e438787050e5a08040038533025627bc516872506ca1ca2005c70d037600d401482d105c608fc07e80b30222017400580a90ece1774129882b03e6116454240a980ba10a41058abe8017017419980fd045600a40548379017e2214028804f10161e540d381ff036e14b429885330016145c28980bd0242021205fc0fd017d0de6214820b089e1632088c029022203f411588a304160de429c854704e209142ee875b12fa261c40f437988520ffc0c683f507f6063c4e38579036e201c4f3887b06f60cfa088c0fd07fe0fd41a9838f02222bfc115875706f60e8c30f411181fa02fc442820b14d62942059c0fd045601f401a802905a20b8c11f83ff07ea0e342c78379111222dc028820b129a069c552852d0a6214cc2a4851304e209142ee81110ebe015c0598ac88b1f0ffc1fa838d01fa08ac03e82d105c608fc08b861e816700a40c4861f0c2217141bc88890166013c00581210f1d152e0c4864107ea0fec09481230d1618c41f283bc8a230cfc4f8808688e7063c0c5825301dd02fe1bd80be837711cc0dd820b0fd906ee23980350376144419c86610d1d14460dd86bf04560b44171823f07fe0fd40c5838f0dbe0dec32841bb806a026c0c7818b05c60b640dd80e704b511ce17182d90376096c122803505a208fc0c7818b08e61444014854b0b1e1afc02280430e3a17e4387843304e226f42dcc5790a8d163e11582710a8e163c2bc85b9036e1a3e3478051008a1b42347c6df0086200a2a5c3ff07ea1cd4379822b008a0e3c446837b0cc6026430f44738376091401a802908e617e42a58435137a14c42a4827105c60b64582825a88e70b8c16c81bb04ae096c01a82d1047e063c0c584730a2303c40734473809a091401484730a221a3a36bca270f6514460c7818d13ce021c288854904e208ac38e8433160e1cb2347c2450e6a08ac2d088d888e7063c0c689e708e6022c2878511138e152402e827104561c74382872108662ac419f872906b22222239c059031e06344f3818b02c21a3c0ad84730e121ecc115837b13851a3e02e879b115605ac54988728a9700a42fc870f101e03f413885470a96163c28985b91006013c3bd8ac10d0306340c5816102c6078e0ad87a68377078c0dd87ce8a6f16a404341bb837614dc0ff866184021baa29bc53703c61fd42fc81b70a6215242ca818f031603bc3a34537837600d40f187f50bf214dc35f45fb80b628c229bc70f086a00a40ff89bd0af21614524872c83771c341fa83ff006a01141c782d105c608fc0f187f508e617e40c7818b037614dc21a81b70a6216442a485b908fa22242ca86ef0ead165612780f504e114de022818f0316200c1bd86810cc6093c04c80e50e9506ee02281e90376200c1bd8681049a1a3c3ff41bb808a08040dd837b110906ee0f5843503d20104239802903121a04320847d04ca165430f8507012e1a3c0dd863102461df20f1c7f507ea0ffc0c7818d13ce0e3c01a804d00860b44171823f0a6e198438e86bf0e0a10cc2fd871103c61124396820b160517ee0f985fa8cc3063c0c5822b0cc20dec340868f01de1782347c2d903c6118c27a868e8cc308ac36f80fd0cc2206c0f1846510f6221402e842904162a4430b83a310fd198612681f30cc114de0268043031e06344f3802903d21b5c11587310dbe1e1c07e880d10360934229805b04e214dc0ec480d83d2063c0c689e7041e2184442816b089615fc2d48ac08e630dec21985938b72164c095833e8daf07a40268043031e06344f3871d0d7e1c1421985fb0e221cb42258b028bf7063c0c5824d08a6016c0ec8539138e2ac439480ef0e020e5c1ca872106b21c922fcc5f916121cc22fcc227045620322f0c5e1049e092c41945e187fe0fd41fd874d049a1dba2eec18f031603ba01ac2d105c608fc1ff818d07ea063c0c5803510aa1c542ee8801045a17e41c783350bc117e6400822d031a063c2fc837906f621244208335004e06b440a83610dae08640f685e48bbb1c5442a82d105c608fc1ff818d03120fd40c781ab13ce178c013838f108207a419b837b086600dc42285fb0bba02d42e7833f014615a436b85151619178e0c6818f11a9107638881f50e5900d620e82d105c608fc01a818d031e178c114822b0e1e06ac4f38027066e105c39081cd03d22c3c39283930e0226d4051836a961f08ac19b8721031e0634114870f13ce1c741fa83ff071e1c4417182d9161e0954380824b08f61802587c06708b21dac35f8031150b063c0c580ef136a09140788a8495f727d404348d5839a06ac20b80268bc70b44171823f0bc517e60c6818f0bf217ec013488991120de41ba871c91131c941bd887e8baf1dac2eb45e3831a063c0c585e30bc3178401345e38316178a2ebc18d0312063c46a80270bf6175c2f380a31112171a46ac1890baa17e42f280a30b8622261cd80b70e4920be417820103ea1ffa417c80b03d620aa3b5c10d1369107616882e3047e00d40c6818f0e6220bc3b580270356203411381eb0bca235444481ab0e620b44171823f07fe0fd420e85f9071a0d8410c441d83121754210841d084606340c780b70b86028c57d497986ae086246ac2d105c608fc41781ab101a07ac39882270bca) (ReplayFast.packedGroup 6 0xb8c28f82390fca014c3ea83ff07ea07ac21a838b083b20bc0808189083a14c6050809b0c1e186c05d8616883b20bc080818d031e107221ac82f020206340c78045083b009c3e78227086a028c2e14409844e1f3a0f5c7110e1e1cb40f5845900ce063c0c589990b0603b451d81d8802b0b4428f87e50faa002c16c83f5066a005438e87110e1e10740338459007a0e4439a84950e5a153c2c285830af203b400381d904be0cac204860a802b14c416882e30a3e08e41ff83f5066a0e2c00a87e500a61f540c7818b105e039c2eb8547044e200a2a3c377014617c2298c2e30a3e0ffc1fa833507161f943ea82d904aa14c42a3882f0b1a20ac40d858f889e25ea2c6c45904961d5c3b3854b83ea25ea2a3c60106ee14de1c987568a630e4c380451f8fca063c0c689e707fe0fd41c580530faa1c340c7818d0356010c01389e70fba04041bb85cf014617c428bc7d103ea1fb227fc3370fc110d60c6818f0bca179c01343c78e420e4439a438f911a1d5c2cc881a86f30e44446429b810e27d451841e39516200a029c0530fd903be02b83590ec5014e3ea86cd0416014c005818f03160a6c1bc838f0056078c1e38435089e01741c6894d07220e4c407874b150a03bc12987fe886b082c1ff83f507f6201c5618a9700b6015c455881f13121d6a20dc87b071a200a1e3c18d031e279c1b541e38d9a002c3ea805305360e3c0c6818f03c60f1c40489e706e10f1e1058ac3152e016c02b88cb104e11cc3b141e380161f5402986cd05360e3c1bc83c70f9e0a6c00587d50d9a014c1c7841b06f20f1c19b820b031a063c0d589e7004e01340f1888d0f0e15ec01585850b16271c2898ac1006a05840ae843483c70cdc015820b03c616142c589c70a2613fc2d78ac1006a05840ae87ba83c7292c2a78449089a078c476441b86f2082c535841a89ff06340c781ab13ce009c026878f0b5e1e1a21ac18d031e1e9c3dd89e70b5e1eca20dc02b15822944043816100b601640ae87a908e61d0a1e3c02b0416089c5528ac30a6214cc02b80590a92144c1388ac1048a05840ae85dd0e850e3e1bc820b0e520e3c1e3870f005e106c289858b041611ba20dcb01010e058402c841a878f082c1c78337031a063c0d5844113ce009c38e8029009a1c141e38b01006a058420dc15d0e110f1e2878513138e162c5198a4b0a9e1ce439a844d08a211d439e8711094e27e21c7c18d031e1c841c7844f00ba279c38e803116210de608180fd0e490a6e36687d505360de407e870c86f3002c24b87d504160ffc1fa83fb06f20e3c1e38807152e22aa1e3c02b041601741c68087151a203a1c7c70f0e420e3602e8a9c86f3002c24b87d5041606340c789e706f21c7439a87210062292c02e853686f3063c0c689e704160e3444688ab089e0de21c6c18f031a279c105844b0fba0de6015854f0b16144c151c08700ba1f8214dc05306b21fa20f1c3c713a106ee1008aa480a71f540c6818f00a606ec35f86df13ce1b441008aa50af216140c7818d13ce1b44100846e83771f5410581bb0e3a11bc07e802b041616142c585790a262a945608087100605c402e805b10c221ec549881a83771f54105818d0312063c4f381bb0e1e10bc017846f0b0a162c2bc851303722c0413e816102d205b43848705009e287a0ddc1bb031e06344f3820b14d600ac0c6818b158205840b481e28533278408841bb841629d4552405380a61f5209fc05d0691014e14d820b14d60a6c10581bb14e6082c018842d0672298c1a08a2f07561f6414c80fd1582021c0b0805300b6062441b8a450ef9014e14c80fd010e0174560816902c206340c781ad06f2083c09f878b00a60a8a09fc189031604fa14cc1890e0a1ce414c814502c205d404480590e110de60c4818b01fa2b04043816102d201741bc813f827e051414c87c886f30f143c5429b837610b435f86db006e0a6c0f4820103ea1b44369837914c628bc3638aa90ded0de64ec86fb089a159a14dc29b0892112c22684510de61bec36989d913ae2b1410782450d861b4407a82270b410a6e01b842d031a06242368a5d0b0a1b1c4e38579068228bc53e83ab0dee1b4414c804d029106ee216818d031208241bc846d14ba16142c589c70af2144c0dd86bf0d8e00dc53e8341145e1b441d586f7009a0a6c0a44379841229c4228844f041206340c789c70af2298c237858b0a2606ec35f86e30da61b1c53e81ad0da20134151c337004d06ee018817115822c020dbc1ef1001069e0c6818907ea0fec0a18991028105760c6818b07920572090c42d085e210402888008223113423640bf831a063c20d40a98152211205ec84507222122054c84907261d42005c00b0fa9025e19c854b13920cfa042c10106ee187a005c00b0fe100d602c81630109002e01a82d105c608fc1ff83f507f6002c054822b012e02f40228041071e0ef404d81110d1e02fc43f88890202187a05fc35b110a02fc43d411184560dec345861f022203d408087410ed61e3a088c3af0fd102fe21a8201089e147a05ec00b0d99025e16882e3047e00d40dd800b0d9a02a402287dd07ea0ffc022838f008208ac1bd809706ca1e3c080809b0c3d025e1b280970167026430f81010fc9025e0228043008202cc0c486410cc620bc2cc80970c62048c092868509661a2a04bc09709fe))) (q (q (ReplayFast.packedGroup 6 0x1fc20dbc82b1066292c40d4079802a01040db807500f6015400580790e5a1d9c415858d078d01e603a807900f6015400581ff0e9a1d0c38080bf805602fc04341ff80f6002c0ff850d01da25f43e841ff94a21c320dbc01500ea01ec03c800b102a1d4442887150f5a294405fc50d01da289204cc82304961d7a005c7f103d2002c04c80bf0072005403d81e9001602fc01c8015013201cc0db820b0ece228c0fec3970726236424b88b6836f002c04c81e9017e00e400a8073108a1d441cb839310b2069e24b8848817f02fc4288205100102fe10581ff1015002e00586cc8073012401c4077887e0cd440481ad07fe06341fa83fb031e013c1c78027100e01dc22787a702d2247c2b789df13ca0d141c0836e814314144e24039888208dc0e6400b81421f44036800b03d21f5400a803903f9028600587d903e21f52005c1e90016069c050809f017e167a0d4c385140505360848014815306240c780151406120c067400b801602a4036806b0f521eb40fa87c08153002c0c6818b02b61e8a01cc2370bc5002e0058033801a00fc00a400b835210240d4803303d2029c0058109036e05340f4818d07f6063c0d689d9004e0cdc1ea805f0152080401c440980da06de4178851036e20520d4c1e90882073411b81a8806700cc08781a9802a069e03680a080670d840a681e907ea0fec053836506b60154034806d079e069c1de841d083e11040e68237006622143ca8409118900ce0d4845103ea1d4438a884500661e0220fc3fb07ea0ef40a683cf083e13fc204880903de231227fc80303de221220fc79503de1dea20ec3fb07ea0ef40a683cf104e206c3be8409875e059431b43c794a227d40ea439f80960e0c50142d185c60b440c4818f01a20354024823a871f06340c781ad00f6009a16fc43b007a27cc4de4213841a059c04541ed87c60dba0f1c1ed08a22a6a0e9c0750bb906ee21481fb08d504ae588887e822f0bfc2754113822e03aa059c07b150100e63b38039116d028628b87d48133026440a820b105502660f981fb10a1025e0c5861480a709342a98a30808b07c43324041802a1f5438680f501fa1d1c03486cc802b0054029800b0faa1c3407a8040802b014c0058361002a028c05087d505c60634168818f008a009c0d582390812170a022c00b00a60d6c1b08015014607a43ea82e305a206242df870d0fba1fb43f0842d012e08e402280bb0b8d025e0f482110fa2021603381da808b1f3c08987dc80831dac3a340158016014c3ea82e305a200540d581ad047220bc2f28041044e1dac0d6871105b20fdc380824b0bd101060c485d303561c3c05d80b50bde0e7c2e0401580a6005402080290fda002c3ea80450e1a1f743bc81bb0a6604ac51683650fd1011602187ce802b1fb43ea818f031a009c00a81f5017e167c3e840158316177a005c085116e0054005845f0b3e014c00a81ad008a021443f842d0e4a0ffc1fa838b0faa0b8c0c682d1031e07a4109821110d208e427f894d159615e42c28097004e0cdc2cb889a812f253443482d103120b7c02080990f1e0a7405982830c7a02dc30e408580a600540d680450faa06340c7870d010a07a4108841d012e22144058377022700dc113843b013726f44e0833e812f0ffc1fa83fb012e16bc4bd8569089e141c0dd8806812f21ec401844f139606ea042c09b002a002c2438053035a01140e9808510f60e4c1c74085831e063400a81ad010a009c3ea800b0b321c3408083ff07ea014c022838b06ee044c2e7408581361f54042801507fe0fd402981ad008a0e2c00585990e1a040417182d1008608e404b85af0ad2141c0dd874b0726201204dc7d5010a00541ff83f500a606b4022838b0e1a0404171818d05a2063c19b8027008608e404b85af0ad2141c0dd87ce812f010c0c483c70a61021600a83ff07ea014c0d680450716002c2cc87d50e1a0b8c0c682d1031e22141bb8037010a0cdc0138043008208e44058795044e10ec04b40858ece00e61c988a28017014c00a81ad008a06340c4808503d2084c108800b0e1e1cb439a871d0e3200f42178a4b0b0a271c2bc8341037200e41d5827d0e0a01040a4400b8faa014c00a81ad008a02140f4821103c616e4005851f0b89002e1ff87d500a600541fa81ad008a0e2c04282d105c6084411c81e903c616e4005809b083d16e60d6818d031e107619b80a1004d078e392887f117622dc4a68a7d089610b44f140858fca014c00a81ad031a063c0428043004e0cdc20e40858faa014c00a85d707fe0fd40d680450716002c17182d10472107c02085f9150209142f38101010a221440183c703c616e40dd45e78bce1c722fcc3ff07ea0e2c04d43c7910a0804401409b878e0de4042c09b01090de61bc887a883f06340c78027082e107c24245d7844a178c2eb84fe8bc7010c2f145d78bae0f142e245e78e1e1cb439a87050402112c4f683af06ba1ca22ebc347078e147e1138391101d13fe3928227129910763f287e107221fd20fec7cf03fa1f62204c4090e19005600a8053083a0d5c3f0441d8faa014c3f2851f05a20b8c11c801507fe0fd41c584ff083a1c322e2c3ff07ea0fec3908227100d16363b3824b1055151e3ff824b0e9510d63ff882f12fa202a022c18d031e0cd40228026802b00543f281eb87261d1a00ac01505a2) (ReplayFast.packedGroup 6 0x2c06380870116016c02c81610efa1ea40ae816d104d031e00e80bd0092011c0258013018a01dc00585130b16031c089805b03c5044e289858b0a1e271c19b800b0fe2206c0db877d08ea1174519854f106e113421e883b094e1092063c80315721ffa05ec0c500ee0cdc00e800b0fe206340c7838f017a0dcc1c38121018e044c043850f0a1a271c076839f1376200c40d81ab0676009c03a8200822706340c7805500b6009c0d587fe818f007406280bd024201dc19b838f0016044c06341218fe206240c780f10206033c1bc89c1073d044e3f8838706e6002c2878513138e162c4dd8999103502f603b8337071e031400e800b0312063c06b8a03044a03c405e80070a66144c063c08700b61f4205eca0301e21fc40c7818901ae08dc19b838f001620043ff805b08a2021c286851301da162c19d89970a9e02f2062c077066e007403e800b0fe206240c78029006200bc01681fd071e040c03c838701ae089411b87ff08e2168405ec201048a074a03cc8030f0e110401c823703a20a5410d4077803a01f43f88079017a03140148031005e00b408980770732031c1c387dc818f06240c780d7046e200c3bd843f068a0edc1b7407780fa002c3f88189031e0e041ea80d7046e2534401877b087e0d141af83b900ee204421a89eb1425031600587f10312063c06280c7024203c406881a9019e0a8c11282370ad20a6c4a64121818e031400587f102420174043850f138e094c151c37313760e02129c00b00ba021c28785790fe206240c780d7044a08dc00384971299048600587f10312063c44d83850352042c06b875b044a08dc02b8805010e14bc00340c7818a002c08180c70a1e0a8a063c10300161fc41ff818907ea0fec0c789c70af2031c3ee89bb06e6035c1128237000e048440340c782060e6403e800b0fe20ffc0c483f507f6063c21f8387068a035c1b783b5044a08dc003880710220174227842b151d03163f8800b001a012c02480c508120dcc0638253138e26ec43d83811006040c1c640c5809200340058225018a094c2bc80070f9d094e129856d0fc2113c1a44253831e062c02e805b00ae207c3ad825301c9102602480470096002c0c4818b01aa03c4204850f010e022c02e805902c2289c3db44098016106c4e3800b085a04843c5880514f628cc5318865115e135c44f412180162c4a05ec00b0fe206240c7884500ba02f40fe80870a1e144c4e385790b160de41cf80d70242286a1cfc373070e26ec420437980161fc41128237000e20020fec189031e07f205ec05d0fe206240c780f1017a00a401880d1070e210205ec0f100161fc40c4818f017a03440678373070e089411b8841137620042b4829b8a0e001a05ec0f1089e002c0c4804910020de40258841089e002c3f883851092253c2a74079803a1fc403c80f10536211442c805d017a00a41cf40bd90b206a405e439f889e002c3f88189009220041c88849070a0de606a8225000e0de4296429b81e21fc41ff83f507f603dc081829b073e1dbc45d81a9001a26d21cfc44f00161fc40c4839f0702280c06a8029009601241128803085e28721cfc44f00ba002c525858306f315ac1a4429b80161fc40c488ab11360e140d4839f01aa00a4024887b044a201452589e1000d01e600e800b031a062c03c81ad06f20a6c455844b0812292c2c58513010e022c02a805902c2056c3db440980161fc40c6818f10f60cd402580270226015454d429b80161fc40c4818f00ba021c28785130af2162c204841d0b2e223414d8387000e089406b441d889e002c025854f1119102600587f1072e0e44525838d07aa012c024841a87ab0e040c4818f0402034406b810b078f08dc4a64381870a0e1c43f4379835a002c3f8818d0312063c0148031005e0a6c0898397040201cc0138335083608dc06b8385072221fa089c3ff03120fd41fd818f100e044c43d429b8312063c4468113101d08060c4818f0eae044c3a541fd805207f205fc10b136901e600e82e305b2095c03c884510b20e5c05f875083fb00c401788411002044e1c3823701ad02fe0c580bd021603aa03cc079003a1fd402d800b0fe206240c78a310b02014c29d842d044a144c043802901ae0e141c3837910fd01e600e800b0fe206240c7881f10660e343ff82370092035c1c283911045007600580150082015403c81fd00e601c400e80bf02261c4440f87a90056113c043850d03ef15ac48f4113801600540fe8073003a01e405f807100aa0104228811300561c54390870907021cd458581f708561c6426587388227005402a800b08a2010455a8086817f005402a804110a21cb441588d900560a6a00ec7f108ea00540fe807100e601e402a8041092e02fc00e8113048a002c020801500aa01e40fe807304020f1c39687110702113c4cb84a701da1ce42c18a5a878f005402a8041001600ac043850d01da00540fe807300aa1fb44cb87d0803b005403c801b003a01f43f88425087e0daa05fc00b08b60f1c4518721103e02fc3db43c780160e040158a9f1056151446f43818e22151439e411383fa1fc424b807d0316044a100c8a3154e1c820fec07903fa228c3ad800b0e422944289858b001611ba0fec1fd0fe208040158701072e0e4c39a84970e49080600a80550082002c54f41fd8ece07f43f841ff892e)) (q (ReplayFast.packedGroup 6 0x124424d84f284ef095c13b825a84a71acc3508253056a0d121c0c26704da1a0a1a2c4f707090ade15b838084a7094c359427780e6167a101c523058101de101807709ee09dc06c865a84ef196c246849108ee001c240847f060e008a03bc20300ee1a6406e827701d6248c13282b50ce909de03b8344840709dc101438789ee1282171c0ff122109de1c38477056a0adc27b80d904ee0b8c16fc31713a909de27180eb062e088416f8add13fd008e2718319034a0cec4d68023015a109413b82e8870f124424a82b5070b0adc171c2e307030bbc1bfc0eb12460de606e8654868b0c1c18c81a5067602b4055823e8677052c0d2807101d101de1838317092208844d88add047601dc27a4203856a13dc10182e309ee25ba177c319017a052c0d284c100e2297a171c26f04ce19a20f0c06d03c10b7e1108307000e269c11c42d987ca0f02148c29105d10a8e05c829b87360dfa100c47b0401094e27b82028467142c190420389221272100c0b9046507fe110823a83fb122c2478424837711440dd41eb85e62be20f3c03d147d0446215811083c70bdc56a41d380562b020e8c03b14d9072e17f8194836f11140e541a9807628ca0d3c2fd15cd063e1858ace82bb07d44be414d80ca28e2017c443005d04fe02883d882570144101412194ae2bf208ac2ff0325044e177826d063903be0ef848f1361035e24880c589ee036205fc72b0e52100205ec31909e102a62598ade8137095c12d80ab15ad026603981e6812f02dc0ca4095862e1244277407986320364278848d097501de10789d880bf113c21680559436013e2c1856b027d00d602d8996806710b42b38a40805f013c49e401580d6046c0b9815e801714f40ec4007800e1b34017800b00d20532005c02f0066002c3f8808f002a01e4019818d031e028c01a8027066e02fa01ac2d9035a0fdc2f487d10e8e092c3ea402f8fe200cc054803300aa002c3f883fb00de0254034806b079e025c0208035140602641c3805f031e0624067822514060dcc005802f087601da02ac0bd06ba015204cc189031e08dc067402f805e21ea03bc03d0135015600386cd018a002c3f8836306ca026401f807700aa228c422881f10f604244a1875a8133002c00a8041011e025404b407780161fc417182d9007e01540518109011e095403b81eb01322122062c7f1017a01b41b28015007e01540a680bf8fca07ac3f040bd800e1b3203cc10f035101de0c6818f0bd217ac01340558312063c067848301a100d607881a9008100be29b887e803b15a428a808a800f1fb400e807d0fe206240c78077066e02f40038029006200bc016838f070201e406b8353078d001e05e8077003a1fc40038055006a044c3f88337071e012c24b887e806b007403b80bd000e015419b800b017e0e3c02580470092210401a80f101ee26d43ab40bf803a01dc05e800700aa002c0c6818f017e279c1a9894d11762124411842f018d02fe40d80c500b621043ab80f7010e21042f080ee80ab1fc41c0800b001a015403d8075140604540788353010e206c55b8756800f02f403b801d00161fc40c4818f0672001c05f800d00aa01d408a8385092e06a406b80f1044a08dc04382df1002151c07741159092045441140bf800e02f43f880bf0227125c411805b0226002c22881ff150a04563af80f715f60cea089c1a70fe102fe003842d067202f403b8337003a002c05f88151092016c08980470f0229341ac884c82271fc41c2800b031a06240c781a9004e035c07881ab044a0b7c40040bf818a178405f805701de03dc04340ef8a1a144c076858b132e06da05fc74d017e031e02d8580818b036c4da80bf01e2042c225882300b604aa003c0bd00ee0cdc00e807b071e011c00380f10faa03dc06289b50e81031607780f1066e0e3c024807b085a002c07b80bf018e112c2c2858b13da15e428983af024202244da80c481df0cdc1c78049008e01ec23980ef0226212407b875e822703c400587f103120e141ac80d5044a044c02b80f7149a2132089c74b14561d8a077c78101ee1d02003c01d00ee0cdc1c78049008e10b405e800b0fe20574003878f1496125c3cd4007801601dc19b838f003a011c024842d02ba01ec05e807d0fe20624077850f138e15e4151811308e607fc4a68007044a2ab2089c07b05c60b64089825b1399044e06d80c681df0cdc1c78047009210b40ae807b010e022c02b816d018a11cc063ca4b017d031602b80ef0ebd02fe1ff83f507f61dbc05f88ba817b01dc00e800b018a02f4006804b008e01240638113022a11cc01a842d08de0576006818b0b0a162c4e385790a260d04043808b00b205840908a270ee904860e88680806b062c4018787085e2234225846b0b16144c045803502c21b5a08ac00d0096044c0248047066e002c3f8811510061e1c3ab842f00ae021c28785130af2162c0dc846b051211342258891112a04844464115801a044c024804707320cdc03e800b0fe206240e989bb06e6045406a822503c6143c28985790b16001c525854f0ef61134519815c83c7021c02b874683a7062c2b48515010e022c02b805902c2289c3a141d1824e06e20aec80f10262044090c475094e10f44fc4113831603c408180f913fe1d42063c0bd001a031c078810301f22772063c01d017a011c00680c500ee) (ReplayFast.packedGroup 6 0x214c17282db04ae236c51883970a761da428980710952021c51b872e83af0894282805b10a6117446d83531172040c02941d582c228420aec17102d61e4a08dc02b005a1c1a051cac70b05023646389c71481018e40c8875042a28c200ac015011a018c452408d802a1424108882d00ff15ac1bd40638422005442981e90a1203b441680630f8601fc46d8453049a075a03fc07f0145018e27384e300c629e4518844903aa13fc46d40158a1203b40f487d708de16144e38015023611440ae808d144a139427183f90e8a1efc03481d90f9a0d243dc83cf00ce1314518845b0f8d0d2627383fd05ce0fcc0d5833708c211cc2828441088a1ed43e287cb08620d6c3de41d987f212dc2a283d103ae1ee412689850f8d02365128a1906ba1ee200ac1e9042211bc2c289c7011a1124228801509d9023628487d709ca138c046811b08ae076423083cd098907662b581e901da28c40ec824509ce138c1a4850688af07a428480ed08ae1fea08dc2110fa5005610883370086139c27283f307f206ac2828425103a11140e1883903521dfc00a817302360f242bb408d811a01fc25c45078a0e22b225cc21109190236108808d091b1f8c03387d2842b219c033881881f72094033889c814708541ae833709ce13940d5845d15ca1092046c2db042214243eb80ed09ce0b94271808d04aa028c07d815d049a03a43b840fb89ce138c3a7824f01d220d2051c1e903ae1d3c1ad80a3104a03ec311408d842207a428480ed011a075c3e9408d84221f5c27384e3048a023441e824d11de03a622e8492811b08443e985090fae0934122806b011a0294051833709ce139427181ab01d212341a584b9084a124c252844511d514360b98a108a1307a42c1846f0fdd141e22d84928a0b139c27281ab066a111c212443188620eb41ba833089ff091424944f389e6206455c886289e70cdc27384e5035613cc212844908ba153c2bd888e89eb2394525888a89e7110422284ef08a2169441c44ef8afe296c47344ed889e114441044cb81da057441a83971041130e3e987d702ba1d2225fc42d0856224a030c06103ea092c00544bd946a247a25dc4550971002e228800a871b0a5c1c644a9805607cc51e445980b607cc043437b88b227ea17dc37b006e164a13cc4511371026e158809a81bf01c406f412185f60482097c2f1025d06360c6827887b30c3c34b43c7949e1372097c3c7032903d6232842481e703cc07a88f301fa242a07cc0f9025e23cc08189248613016c514429183560c220f7c1ef0522214c36c820d83f6205a103c20d07b2081c105886e861306bc11d42e388821212129c4a905c504c6184825305420a7c0d58130884311dc24f429388321084242412f81f203dc07d88fa808f011c09740f581ee03d447840f9924603e44b0429185260a42254c4a9122603f447d44a98202040c47842e392c20b8c47c43e5849e092c4ab439f85e60f941cf44a7855a18620b1c9451206058c49f448d802e265221ec2ff0a3a16b40e584eb016210f220eca21159a065a0dfc41d0ce5064e0df819284f7033409a819681e7244447c80f31245003e007800d01cd00660e78019082a09ea245c043014d12264e9827a88ff06d433a443b824610ea23ac4bd09862b8a239c461095111c618285a288870be4276443f838208f2072c2bd0435006e010801b01c910f623b823c859f011c0a0428f89be0b3c270427989ca09e4174401f803e00440684127895e049c147443b824e192a10ec2a9078e078a04ec1bf013a087210bc1ab035a085a21ac303065510be28482c0883f014450b441d8d420a9c354441b802200640534409847e08ec1c6c04914ed03e607c88f880e7096c12b807313fd008e1c6802287ff035c35940d981b21aa21fdc26b0ce90ac60d781ad04ad077e0ef825883cb0e6424f407784b6079412a40238562008c13e807687ef0c6409e407781e201da1c0c0830ce50ac615880238d6613dc011432d853a1114150402380460cb44b782618702098434c4231817211ec118426184ce0984344415b80e2056a1f2c55d0645069e17e81a70b6608021dec3f907e60ef2102c39b04090f1e2918320840b0374082403f87ca00fc1e341ef83de262c4ce890483df07bc0fd820512ed07be47e81ef11fd0fd61f083d284a3254c491825112d10f9601f80a687b3083436e82090dd9083636c883f041a214a1eac06914b10f1e00b80d0876f09bc3394193819a08e206cc635055a19ca011c19301e21acc27b80d909ee008a1cfc2f309d1036607880eb06f224a203cc0d9091201e21c7c2f1012d0d160ab834d07a50cee136868684a706c4129427789220362120c9af0395064e35980f104ed054e0a98a6483170bfc0c58192838f038c1a241a383461554151418b935e29a2056c39d1319008e06c8319015a008a050c4a5014104f60d280ab0675008e2468489060e0c640c581a50676008c05583070902071c12040ad834a02b419d4131826204f4013438d85be1aca151c47b05450e1e1d989ec85bf13dc578427789ee025425f849101ae0c5c11082df04ee2b744ff89a8868b0384013412f825e009a050c0a103510ade1f684dc84a709d401340778d521acc350807704a60d141c0838d070e0d141c08495056d0e3624d849701b20dfa1c2c1dd01c609621a2c491070e)))) (q (q (q (ReplayFast.packedGroup 6 0x12d202ac6f10416215a004c01500122aa419787ef00aa07443c282090f050156004832f00aa1fba0e8c0030fde113c121400980121fba08cc06b0086005416983f302e6122c1a8810f0339002600183d707f20fcc1dd8043002a0b9416d844f097e00244498119123e1f2c0e881e1107207d442e41d18012075208cc56d138e07443cf811903ab0cc443b4119802a0d2414a804f088207545664009897e113c25e8009023205e60bc88190412205a0bcc1f903ea20fa08cc1190f5607d43d74119808600541d1817680db20740fa88428013000c25f844f00da05e4004891f0ade13f408c83ad112e129425d4119808600541b281188013000c25f817900da010c00a82e505b60ccc0f087cd0f6a0eb4004836582c20e8c0534009801202020f0c06d02ee043403b81e08667000c1eb84bf09ba05e6227801514c2299c0bc891f0f6208243d74179889e28d202ac38b10c5000e3f5836502f2081c1bd87ef0856015400183650dfd0156227805480070d943f781790006133444b833300be1bf2199c33310f10dee001837b0ff2000c26487fa86f7234446784c711a50cce10487d68663082442e417980061fec2688347118e113c44188c7085a00541f983f907460db419783bb119e013c1988792809f010c14a81790836051a001c347081a000c463838906d9000e20684550666005426b836506f6013c37686f9085a119c2c28583138e15ac0d4814d0d921b2c1a4817d079e0eac001404f881a0dec02784d911c5013e22a842d009e119a1bdc4d911310cc62b381a8800710b400a841308822aac00186f911ce20e452189b70375000e21684a508ce16144e3837b06820cc400186f0882328d40a6440d8fd60ed41b28206876b005427183a10cfd0e2e10488428713010c441842d08aa0fcc1fc832f0776233c23385850b06271c2b581a9029a1e4c3df82950a190d260268a86846f23ac554879c83ab0b9416981d483af00541fe83f3071600e41c441d5821e08fa0e2c3910ee10116416804510dd070e00a82e505a607240e78441047d059e0d5844701ea20b400a813f10a607cc0eb410b81ea205a07bc3c51039022e5598582803b1bd436a82e505b6095c36c81f5049a199200ac4b7046e07540458479021607a40d580f5088211140e081c5003a005202cc05902ce2a6200ec7ef01e200c41fe83f3003a03f407b81c307121c9c506876083870d643fc803108de16144e389bb14820dcc3958a0d0ec9007642e884b06b211bc42785630b0900560d5810b01ea070c0e28445046e07540458479041e07a41f983f9002a214c41f884b076a0d641dd8348802b06ac08580f5038607140e0844500f6119411b81d508f2083c00a81e9003a1fbc1da87b100b2115c23743b588de162c28982130f49007600e84c482bb26dc0d4401d87e60fe41ac83bb069200c443788dd118e057400e8a2e869300c41a4887710da29cc5174349954205760b08a1102b908de3ef81d58822042c0d58348811711e4208810b041e07a40d581d5088a03d443388a5108e040c11b887d011611ba11bc1ab0216075422280f508220ed445488a508f207a4273840d06e60ddc24282370e451036216803114e60cfa1dac10b0356075422280f5073200541b58479021610440d581d5088a03d44238103114a083c43381e90a0a11242bf808b8b16144c109808b0f7205840b8816b11421e341da853483ab11e4085820f002a07a40d5840d03aa12dc23280f50a0a109c27684ef08d616142c589c70a26114c43188430f6a040c10944ef90a6221c3e1810300620dd402c851089db01ec2328aaf07320dc2262caaf06e112de20887e288a700c44f741d58822042c0d581d50693111c07a87e283ab114c20684790216083c0f48349088207140e188711116215c47384ef020616142c589c70a260dec0d4821301160eac3cc81d50f890d26229840d08f2104408581e909ce06ac07a88b110fa296c018897b0b0a1c8c4e389bb06e60d2445440f589ce139419b80f488a7104408584e709ca06ac45288d7066e119425b440d88f21044085820f09ce13940d584490a0a103422988a511ae0cdc25bc4410849114e0f4810b041e104423c84490a0a00540d5840d08a60e6427384e5089a12dc08184b90882109419b836a897321c44ba88e708de16142c589c70a26290410988c907961f1225bc41109ce0ff417383f30356211c42f8857066e1104239440d83d21034229c863110e210c43e844d0206225c237858b0a26084c3da83cd08a51036224840d00620dd419f8569138e14542c2846f10de214c452810300f6022c0b88167118e2abc3e14479802a1b3a208c015096e1b3a1e5c3cb08a5000e23c8003082112de3f781e908de113c0274457806216142c589c70a2626ec043837301e203f407b871b141a1d52229c4e509c6118c26243cf809a2a52085c7d3002a1b3c08580ed0a110dee2168a42869308dc24240e989ce138c0744215885a139414b8445096a0eac1a089b71575076623585a908b1042e3f781e908a2016c52940718ad61dc439b8353021602ac4568993123e01c43e34049905a016c42988db146214ec28984a90e5e01242b8845303560cd41a988a5072e247c3b487c303b201c4015802d0e5e282c3cb421189ce0b9416d84e304aa1da4249839308ba22920ecc82d00b6) (ReplayFast.packedGroup 6 0x20b402d8a310a720d64046408b90a607cc035882c806f00cc3f3849911c500ce01987e7006e000c3f1835b0dea126437f403780661f9c01b8003115a1264459403780661f9c01b8429002a03dc1e2883508a207ec02d808b037500ee0fd803a81ef139c271845d0926091403580f70416083207bc7d30077016c005403380661f5a01ac01509ca1114554803a80671f9c050835b0fce028422580370852005401986e1041611ac2c180ed01ee093401a40338fce028422580370852005417d80fd00661b041c686f90ace00540a18a2f000216041e286d482870d64374403388520bec2258477002a082c5258585138e050c1c687f900660d643f54143802a0b94169823f036e1cec0d48707052a2b3207ec20701f902ce122824d01661b5207ec3b50fcd028600187e2806f000c01b88a9093622ca027c9f108b100de00a84e709ca06ac19b804f110e235c01c84410e5e03d42128853006e20b4224845d11b6093402a806d86b61bb202ac1f301fa016c5418458809f0cdc27384e50356013c22e842508821264474404f8356013c03680f508820d6c02a406d8fae07d43e9404f809e01b202cc0590f8901b60d5888b111e210c22080f5103a15f402d835b0dc1013e19b801509ce0ff417383f30356013c03684f5149600e4220873701ea11cc01b883509e623bc10a811111d501b62168a4910b5013e19b801509ce0ff417383f30356013c42b803908821c5c07a8473006e205c24d835909b6085426f404f8b0a271c00a804f11ca00e439b803706b223345318a2f046d013e2c180ed009e01ae00a83c4809f013c24d883106b6093401a86f0809f1f4c126803506b61bfa01dc4d703a1002627382e28007000c004803b009e22e403688bf00d60282098c209109501ae00a80390882212c105820903ea1b9c4358825008629841a481c3118201ac3c840a18006127c0278003001200ec45c842d089e0054425820b041207d4373886b104a298422f88c1155610443de406d9096082c10486e7065e21aa027c06d002a028402780390e5e0e4c0988702809f0284036800900060d1c00a814310a61cbc1c987690b3220b40f981f10dda013c437414380da028400481310726113c00a876d017e1d4c22f820b04121b143aa8a6115561dcc3a289e9029904c60048003068e00542cc81310286205c10582090daa013c40c41438012000c1a3801503f607d40fc86d9107e013e0348109009e122a098c71703ea1c4a050c03b026202844294131826200ec0368009000600542518393068e02843b48599105a0d9c0f884d910dd04c601d806d092a028447140bf8ed21d4c0fa874e80db00ec00a839100da239401c873711b60286227894a80db11dc001849e80d709f4050403b8076221a027c17f06cd00ee0018881001200541c88393111e1d642cc806c80131f7c004804f0076047c00181d7002a0fcc1fc806b088a0f0c05f844f02620e1c45f413193de26dc2cb40bf917223741ba83b30ced01ae004843308ee013c01d800300d6113c23589ed0b0a0ebc1d989c7094627bc45a84d3117d01ae004843308ee013c01d800303ae0d1c00a84e705ca139416988b906ea17c419f836b0ac215940218591039a089452388db13f208fc1088a7f105900260278003001222e422789ed075e0ecc45a88bf09a6230a02fc8c9007202fa004c05f0006002202fc00303ae017c03588d70233005401c872e80d70ddc035405f809e017c2c7859702ba030202fc4d311c6163c474801500721cfa027c01500be2aa41fc83f3009e0f8c1dd40c1802a239c01c873a809f013c00187e6809f017c0278118811f0e44472406587221cda027c37506ee013c00a8aa9009a000c1a3836706d605ec060808f06a2050c20d81450e761cbc385843700ca076c1c881310e26166439b4145802a00e408483930ed9023e1bb8375002a013404780a700d204c401c87f282630e4c381408f802a2aa402683f3011e105c0c781cc8183013400a83f3159a05140a3818f0835013e00a8003068e0d2414a8441159a1ccc1b3836b02fa013c0648144811f0b4c1f9808f026203040ce41198006075c035c0150ce1017e00181d7068e00543c8811900d6017c33b81770f260da41d6832f0f3d05de26c87a080d7000c3c883f307f20eac1e183bd09ae1e5c0358784823300541ba8377021b1e6401c870680d7113c035897b0e0d01ae216801500721e643c18375131e15fa02fc00303ae1e44035805f0f26005408684d30f2e163c3838039094504360018347002a0b4c17082a1039e010c1b5406b802a0b4c1f982e107f21104222832d0f321e7c1e183750cee12bc335405f80060f5c004c34706cd000e00a84e500060f5c00487ef089e04342228aa9077a12d413e82970fbe017c2a78a5d0b0616243c286c90ad61544021844f123e1ddc03583a3014e0584157410d8fde113c004800307ae0d1c1f983f9077612fc0fb889308da160c076856b123e1ed408683b10f1204641b6410d91260f5c1fc83f30776005416982e106da010c08c8789021a0754431410d85ca0b6c0f08177021a130a0fbc7ef0012000c02f83d707f20fcc1dd844f050e0eb41d786f90f3e04642a787cb03ee160a143c00307ae0fe41f983bb00120054271867c83ab0a84143866c8013000c1eb834700120db20e8c297077a)) (q (ReplayFast.packedGroup 6 0x5420f80310356111c07a803500d2000c02d8061153d00c600a80010016000c09f82250a0a111c0d586f10dca00e407a845d0d821b6437686d50dea04040fa80b30b41007600580010a0a111c00a81ab00621b9407a845d003a1bb2018c00b0002141401884650fc500c60058001006201160b388a4806301a40058003002a081c0188039008a219c1848820808b01a400085050892005409f822500a206ac22e8055008e014c41f8875008a2062029c3350612205c41a846f0b42161c2c5824f0a92144c3a7827303a6084c0b0816b094e05c43d5877f10520f2406f4031802a000409f82250a0a22a442b883108ba016c02988e480170d1c1cc836f006201a402e80010016139c19a84e5088e27e4001801500b2081c004839111ca00e4553873680b30e642738001066a1394223800b13f21364250403189ce000419a84e5088e017c005c00100160d1c0018399002a04fc46b84830061002e00580590002000c00a841f00ba00d45358069010e00ac0328039011d01a60018015020603fc42b80390e2d002e0018001002a107c005805d006a01a441888170072040c0238a9e80d30054000841f006a017400180610fae040c535845880c300042238015005a011c01c879914520d2443840478002111c00a802b02360d2402a400b8002141422d8015083e1b6436a86fd03ea019c51486dd052e1be4088807f0b05000e1cc80010a0a11dc005804700061b9400085050016011c37684290db2112403086d503ea028c23540618016011c0008447066a139c272805f93f20162023c015000204fc23b82e505a608fc282806b00be117c02380690eba2294423882108520182034c05f002a000409f847705ca0b4c11f80470a0a116c22f844907261d3c3b98769017e019c214846b0b0615ac51c405f802a000409f847705ca0b4c11f806900be011e00a8001083e014419a82e107f206ac023406980d601a4456406b86ae0002034c477002a000409f82e505a608fc0008357002a107c028833505c20fe40d583950eba011e0348109015627fc05389e702a6011c08e405f8726071202cc3910de9015e00a8503083d013e0fc8544801711dc005804e80ab1cbc38983090e35013e1cc80010a0a000c03e839906dd00ee0b88500806f0d241df403580fa0b9417382db040e082c0f7400b80021414005845f06aa11dc1f18aa3067a13643ed848d0fa628a43f7403183da2a8a005c399084100261c888da8007117424f400180060e64000807d01420024232807b13a20f741b84009801202840008003001610a40188843103a016c01d8581048a03a4447403180060024000800b08a6271c2c281bb0fa5002e4438853105a00c421983750206013c19f40098002000c004888b11ae00c4216800b1062215c019c1fb08a2040c0ec400b801206ac27284e701420cdc01988e508ba109422288e70002222c01888d7000600542cc800b10ae1db40818057010e143c28989c70b16290408888c912ea134425c40338066002601a80a1066e0004001839903ae005427281ab007211040048ae301ea117401b83770e5e1cdc38b8713085a031a01bc1ab0142110407a8001110e00dc421881d00b615f201ac0a100060e640eb801505ca0b6c0d58035111600dc220848701ea210c0058257103a0934333403581420cdc00080030732075c27281ab006200d446b844100122b8c08c80f510a6112422e882d11b601161268054806b0004018807d0142000c1cc8371085a26ec2b489c70a2a161400580351492011201ac42d001600d455d8830806b002c0508001035603d422288e7022225d426883cb00b221c2005c00b014200040d5885310ae07ec220810a8017028419b800100060e640eb84e50356082c0f988d7105a00242328ae28003028400180150356002c01a80010de21b8401c8441008a1b0407a86d90896152c36a4001800200dc3f98045866e000c00a84e709ca06ac01c844101ea1094224845d0e6e216c2a58834806f0cdc27384e50356222c447844108ba1092000c0030732075c00a81ab0002222c01c844100121c7c07a8843044a20740fa8101049a1682000c44b00060054216835d08ce16144e385af006e298c00080c11552043201bc01507fa0fcc1fc805e8003112c001842d08ce16144e385af00de010c19b839903ae00540d58a2f000200dc01c844101ea1c5c4c18712806f0b4c1f98733008a0e543b6403580160cdc001839903ae005427382e509ca0b6c0d588d7110e00e4220872f01ea10944298377105a117446d8257049a0d2c34d400b806a1fbc3ef8015078a000c1ba842908ee0cdc1cc81d7002a139c27283f307f206ac24f845d084a1114005881710720d7441483bb08620eb401b85650cee103c2c884a309f611f413486b48017114400581f510ba00dc1ae884e806f00dc218400b88a2117421484e709c611ac2c289c713de000427f800a806b00d400180150dda1bd4370842900d6266c2c289c713de00041e286d50db207d4005824501d101ae3768451089a1b5437e807b13b1011608480ab140a029c013812d064900de4e38585133500d623b8033890e0794001c0030fce00cc01a806d114900d60198003114a00cc01b8015006a0f1442988db05ca0b6c4168257049a011201ac7e70066022c429803711b6221c01a806b11ba) (ReplayFast.packedGroup 6 0xc3c09780b1035a06ac0e585210a5616dc5348281050a0b2c1238946802700942fb860700260b3418681af035608e40588477010e06bc0d58047002b00542ed4013806617f40d781ab008e004a019c477090600cc00e830b002500ce0d881af000e17fc03d809b05d20c2c2ec4013861e176c1788477035a06ac08b80330b5616d4152832700260454302827f05060b2c1238249130212544bf409b8b9202dc00a407b89c601ec043c09b0b920bcc13784eb010e17a204dc26704c6170417984eb010f085c2db82a50465007623b8007135a06b43e987fd049a125400e4025942a00943064085862e0ba2023c30b008d01fe493824d124100960d681af004901f617b809680f70c3c3014025862e01ea010c4f7017900760d781b10fea1fdc1744013860e06c40d5829f003a0a72001c08703d2004c01281ab0042000c04f8217019e0ad40a0807f0136133c042807d126e24d44988939121a10e414c8a8880fb01f413685bb0b96048c2de407f804a004c0a081ab12a225bc49d807f122d0216042896a8137135410b4085800600940098141126606ac4a482890c09000e00182b5042d000e0f481ad0356026c04f8217014225bc4a9896b1292133c21c896d12ca04442c2800312ba25e4042895e8143173413685f6813f06b40d588a680f301e448782291221014602882c5024d026e10b8419084612d41d580130356008426a809f0142034c04d40a1875607a41a181ad035625444ac897304f225c204fc1ad0356086404f810f01960a4c251409f8832108c25a83ab0356026e0cc83b912a2245c4b9896f12e2089c0f3408d811a023e0d581ad12a902360458a150be5022e15c8216810f0af410b4081861e17f2028cae10aba014203fc22700fb17d42e881230ba901ee248825680f308b4115894880e3003403b401784b60ac4031400d802e0034068406d875205641e8406b85da0872034c09f0126009a033c26d04062bda01dc03b02a5019601d847480c700ec0e34061807601e202fc03b0135017601d8ae280b700ec0fe4059807604ca01ec03b13f9009e01d8026800700f44e38579000612bc0dc4057807608fc11d80ab13b5015609b81bc80a70c544ea405185da0aa4190404981b60122027c311136101261f28250808f032411c404589f611c201dca150c11000600082e505a608ea01cc2d500ed00de18c82c2806b12d42704031862a0b0a016c30106550076256811f031500561208116801711341214009860a2b4a001c03d068100060d584e509ce00540008335027e111c20f850504fa000c004800b116a00c4435801d07562a8c42588b9005a0cd427383fd05ce0fcc412803506ae11cc373803b118100d64128209113a03ec2a2857d1182116c45e401d8016000c45c800b000600c44358009116a00042828015003a2aa43c8816f006a22f422e845f08b6227407d8081118100d60058015003a000420f813f090e12cc4c68aa2803b002c001803110d600042828449117e00740988a5a803b000c00580010a0a005420f827d117e10ac00e88bd0b0a166c25884a511821184231889d104a2c2c42540318012000c00588b5002a000420f827d0a0a111c09f83f307f20a5c1a488bf077e1e4455183b1117210ac4c6801d88ba117c22d889d01f60074460400b802a000420f800b096600c2005c01500020024005844706920fcc1fc83bf0061002e000800b00630e74551400b8002141400a841f04fa0eac1b0835300161b74437887710ce10ac02e801d10f2116c2318875103215f441f400b80021414005846308b60d84103803100921bb2018c00106c2081c282800b08c6116c1a98015083e0b4c17082a1027600c4237858301da00d441088ad0bf6211a01ac7d700021414224858300ba162c28980ed001200542658035106a12a4038403589c628c441481710c5d00c637286d90dea1b54033857c8017000400a841f0a06002600480030fcd00261af8000800700040058363001200042828031006a118c0bc80310012000c00a8001083e00d425984e107f20fcc054850508c6116c230846f0b0603b43eb806309f613e406c40358062000c02b800080670bfc2ad81168063000c0058001088e00541f983f9065e00da001c015000204fc223833509ce13945518003005b27e4056400380022a8c00a813f015a0004551800b06c6000c00a813f005a120c464402d8002111c00583630a0a116c5518003002a04fc016803100662aa41a484dc805b0004005835706c6141422d8aa30012000c2248015027e00b4197803909be00d427c867a806300040058357154600240018015027e0ec4018832f007200d424188a9106215144ba4039908e20fc40b804f10bd00d60fa8209103100ce2418798805b00b4018c48311cd00b621584670906160c454883112ea15ac0338a38803b129451c8a0109610026005800300020054223813f07e60fe41b188d700120cbc1a483bf09062a8a004c00b0002214c03588a50a0a111c19a84e709ca21bc00e882d13f2002200ec1f10a8a0e44470845b11b5002e000800b0062011401880150002111c00e8349083e0a5c00580030a0a112409f8225066a139c2728035115222c43c68039085600b43918069108e082c01984691042161c4fc8549115a09c42ca824515d61d7201ac1ab0002111c07a87d30002))) (q (q (ReplayFast.packedGroup 6 0xb60578a0f015e1264189802d065500ce01980a9011e149c2ba868704d60a8c33c402d873a0e8c1d086270062034c0578499062600b40118045092e0c0c06a80330152048c48a805d121a2b3403c40af87460e8431386a904ce1a5424886b2815b021c15f407181aa088403840a98c7e09ac31d403180621962050c0870d41012e0258383140900c650a82bb0062099c35440318d2a285401882bb00770edc35440318576035c1f68031062a0af401d80cb051e016c4ea8499014a03e201dc2bd07da0384054809d00760282054c2bb00b500e616b82cd007100961c78024803b03c400e40a787b21aaa00cc2d50031020613b808080432854010406f80de18d2010c0210cb1028e110830306220ba204fc0fd0d29025607880d3141a000c5024093816e0a6a048c01f059d023604682ad05561a8a046c675055219ba032c0650c5a18cc094863880cb10ec03286428047008c350402f87da00bc1e3818480732b6c01c40878046189a03ec07d0d460bc4321407d85da0bdc323407581b21a82033c0a501e500ce078803280c7037434c405b86761aa201ac0d5122200ce03180750d190096011807d0d45006e04380f1003a006c35180670c85006e02d80f1003a021c012801b0c7606d4136823101e200740438025003618ec0da82f50a8214fc019854d0aae192c01a828b058a044a01ac63b036a0dcc11280f101aa02e401a405b81e200740438025003618ec0da826d017900ce078801d010e009400d863b036a09b41b9822501aa02e41f38033123100d61d983b107da246c09f891c803709b41c781210a4e0b1c2a1801a804b0894078801d010e02e401a80250c8e016c09486b901ea03c400e80b9044a00d4012837301aa246202dc2f500b60642043c023037d01fe3348693054e1a6203ac0750c5602ec3094075817202d4324406f85521a82036c6bb061e1a7a032c1250d4d018e05b80ae80c318ec05b867880bb2854343405b8a4e14942a1854d01a1015635e81a30d21012606e8668807b120421f4039859a27da01bc2d704460192001c0f100060acc02a8137010e09d4574808d0186012404f80910301007604383e100c61acc27b80870d6600dc001825d15e60b3400e80ed057a037c03f40358d1211fc351401d84c20072012c68907f618a200ec6290c42097c3124003810e0f840318087003a0254110808d06160f8401a805b135608ec0618003057a00f401280e7007100f61a680930159000e04380a3000500d6043830b07c200d401e812d02ea02cc0ce80a9009100f6046830b064a065c05380b2806b021c00e808d04420c2c09c83e10146000c0618061032e02cc0b98627135602fc129849b00690076043801d09820174359401d810e01b40758087011a0f8403a809f01660074043806d0cbe021c1f0808d00ea027c11a830b01660c9401e83f5069e01bc0c282bd0312031c27b83a709e2136c02682d7081100f609a812d007903fe32981a30cb902f617c847b034e0b2405e40fd8d5a087c34340d981b21a1a060c221018103ee0cd808e804b027c576802481ef0bb4131831e80330b7400c40418616010207ac12b159a2b4416c40d181a208ba076c3e115e901ee03d839e81d30f744b140df8ca6037c32b401382c6004c497816911e9037e0da864e81b306d433940d3942a18d2060ca0900e6003c060408589ee035c177408181020212068c2c90515033e10781fe8197123c0ef40af817218fa01ec03d015d0146154805080ab0acc02a40c9857a2692003c0f1000d005e18a801680ef133c26c83d28033006403b404181de088410781dd0b3a07fc024818d0099001e003804108ee0b42063c4e3080100be0c3802f06d90306110830315b626fa01ac5a7006902fe11f8441047102be0128049015d01d61118074817b26cc221408589c6088404240b387de0f42056c41f06d902ae110830b0325029e061809f82ae029a024c0c3013d011e023804881530f7c1a240a782a20092051c151025a060a001c3df004a000c5774075818602bc1f8806080db0f8404681a102aa0fd40368a2300ea0fbc01280ab00c10286052818480ab0c2c02a409f819a009204ec2bd0139026e026849c812b0c54046809500b2069204ac14f0295023e17b8194811b0c2c13d408b816e066c0e54087942a1ac202ec40300b902061108317092202544d880730956118c02689aa80670724568803280ff10744a4407b895a0ada010c4c1004101a61cd837c80cb00ec0cf405d89f20172031c4030abd0186185819c80bb0fac2034003800601a202bc00300ad00ee001803a80b7000c03240598006018a00ac00300290136001805c8093000c02d402780060162012c0270007023c001401382ca05b447b4003809a17b401280130006085c18582a505221f5c23b8049061a07aa026c5ed0116181a009c08b0026181a012c08d0bb6181c2f6802505e206ac00983230aae10f40014013802608940014025811a009404086068093062418589ac808f07040ff4033827e01341e0401d89f20f6a00dc2fd0401005627b8060802717dc012801306060a440d781ab0472005406485fd035a0074189801b00661254024807e806725641258928802b06bc0d58303047202c414884770029004e01285f7035e06ac0098291047a14a4175830b0c0e181405885db0bfa) (ReplayFast.packedGroup 5 0xafc495400f87420e7435683a107460024001839d001e004400a8645010e189c152807d0406025a00ac0870c4e0e6433a86b70d46191c00b80b7002a03ec11080db0cb60c540298255091e2aac0cf40178d12006c35b4015810e189c00a86a300c603ea00ac08700fa189c00b851b020a036c1bc8019002a155c28e802501ba1a7200ac015063a081403f401994de01b200bc5270ab2009400ac6a501ee1a72008c3a10746021c0018009037e256a007c3a10746021c001800901a602344ad800307420e8c0564005806a189a001c00307460e84313839d000a03fc02a862704ee027a002c3a30742189c001839d09ee0152001ca0f07460e84043801506160e74001800507420e8c0078221062a005c02089b104aa1264008401787420024018895a801f003c00283a3074204f418c86b2802b003c1ce800301a600140f4800907460e84313809112de25944998499093601944b489670756112c214846d0b0a271c00a83f7004e008a00ac39d0746007c0048221062a014c02f804b00520d044ae400f800a00f400a83a10d65000e00182bd014a086c56283a1000a002406283ff0132029c03d86ba80070024001849912dd000e1d083a30c4e02940018005073a019c0d0801f057a039404e8a55006e005c017400583d200241d183a10c4e0e740168087000a003c0b08003014a03cc4b2846f003e16241f680c9013a277c4b189e50291003e0438221006225bc4ad84990936096c12c82cd019d00161d183a1010e00244e980190746003c0f480090742189c1ce8161014a025447c891112de259401580050932126c044896912ce144c2258429157900660ad803112de256c358807706b600ea008c22101c600cc00880ab013a015c24b80188077034c0ad88f912821ac40b480e88067088418a805901de063404d804d008d00c603786a8805b0dfc313402780da193403586ba80130e841d186270066099c34a83a30742189c019831b0076021c018806f005a00241ce80d3000e016c050830b044202ac02e81ff135606cc06180510d5e101403984ad0cb20f8c1c28017004e0e941df407385e613a42d885b70a9a142c14682c50641017624d80810d6500ce1d0802d0066011432c404f808a0c440608305008a0c44027822100e601044df849b065100ce1d086a8805b0e8c1d0839d0c4e00c4004801909ee1aca00cc62701a6127423b8019010a196200cc64d0046078c293857501261af2004c3a10746189c01680090032283c05740198caa09943274009815e12641d183a1073a00240194001937e0c140008221019a028c11d81cf0032105424440338c4e2b6450380330045)) (q (ReplayFast.packedGroup 3 0xc008839901a6021c3138023122200fc0068091003e002c04186790c76193c045831301b601c4024400b81a6241408388f50a320194091857307c61924034890300260ce4005815f06da0f3448340118576003e1d183a10012000c00786a90c4e021c00e80d3011a004400a830b12de0e6424c849b058226ac2ac80b10a3610bc08380db0106014c327401587460e841ce862700220b7c02a401180060e841d18087001e189c00e80d30702000c1d083a3010e003c313801d01a602340048011057e2402008c00307420e8c043800f0c4e0074069808d00120d6c1ea8011015a267c1cb89a10932268a008c087011a) (q (ReplayFast.packedGroup 2 0x61ce801101a60e841d180870c4e003c0038003001213ec0028045001600041c0800d00ea2522006c9cf1211002e313837901d624b2000c045009e125c0004005801e0e7400880d307420e8c00180090c4e001400580b100c2020c18184fb010e10d416b803911f2010c11c400b801e0e8c1d0839d0012) (ReplayFast.packedGroup 0 0x50002001c2058002800f0fa4001400589f2000e35980210d61))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17994 : (runProg 6 (evenMask 217) (s17994,get4 s17994 0) p17994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  intro h16 h27 h39 h46 h47 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u45 (R u39 Z2384 39) 45) 47)
  have u43 := (R u47 (R u45 (R u39 Z2393 39) 45) 47)
  have u63 := (R u47 (R u45 (R u39 Z2396 39) 45) 47)
  have u15 := (R u47 (R u45 (R u39 Z2397 39) 45) 47)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s17994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6354 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1002,(R (R u109 Z2328 109) u111 111),Z4388⟩,⟨⟨Z147,Z6540,Z147,Z147⟩,Z1311,(R u120 Z2773 120),Z5422⟩,⟨⟨Z369,(R Z6818 u88 88),Z369,Z369⟩,(R u93 Z1527 93),Z3320,Z6030⟩,⟨⟨(R Z612 u80 80),(R Z7500 u64 64),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1962,Z3767,(R Z6186 u88 88)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6416,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1070 93),(R u113 Z2517 113),(R Z4808 u48 48)⟩,⟨⟨(R u100 Z183 100),Z6576,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1356,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R (R Z5593 u27 27) u48 48) u91 91)⟩,⟨⟨Z460,(R (R Z7069 u16 16) u80 80),Z460,Z460⟩,(R (R Z1629 u16 16) u64 64),Z3451,Z6066⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7639 u88 88),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u120 (R u100 Z2073 100) 120),Z3854,(R Z6232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6454 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1146,(R u113 Z2555 113),Z5093⟩,⟨⟨Z275,Z6624,Z275,Z275⟩,(R u29 Z1468 29),(R u124 Z3031 124),Z5956⟩,⟨⟨Z506,(R (R (R Z7295 u16 16) u80 80) u88 88),Z506,Z506⟩,(R Z1736 u36 36),Z3530,Z6102⟩,⟨Z922,Z2186,Z3986,(R Z6270 u116 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6494,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1204,(R u113 Z2615 113),Z5313⟩,⟨⟨Z340,(R Z6668 u116 116),Z340,Z340⟩,(R u93 Z1495 93),(R u124 (R Z3104 u116 116) 124),Z5992⟩,⟨⟨Z565,(R (R (R Z7426 u16 16) u80 80) u88 88),Z565,Z565⟩,(R u100 Z1857 100),Z3632,Z6140⟩,⟨(R Z983 u91 91),(R u124 Z2278 124),(R Z4194 u15 15),(R (R Z6314 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6374,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1007,(R (R Z2485 u80 80) u111 111),(R (R (R Z4496 u27 27) u48 48) u91 91)⟩,⟨⟨(R Z165 u36 36),Z6550,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1327,(R u120 Z2815 120),(R Z5459 u48 48)⟩,⟨⟨Z380,(R (R Z6828 u64 64) u88 88),Z380,Z380⟩,(R u93 Z1532 93),Z3337,Z6038⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z7505 u88 88),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1971,Z3797,Z6196⟩⟩,⟨⟨⟨Z35,Z6424,Z35,Z35⟩,Z1108,(R u49 Z2523 49),(R Z4854 u48 48)⟩,⟨⟨(R u1 Z195 1),Z6584,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1425,(R u113 Z2933 113),(R (R (R Z5658 u27 27) u48 48) u91 91)⟩,⟨⟨Z478,(R (R (R Z7081 u16 16) u64 64) u80 80),Z478,Z478⟩,(R Z1655 u80 80),Z3456,Z6074⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2122 109),Z3868,Z6242⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6462 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1152,Z2575,(R Z5160 u48 48)⟩,⟨⟨Z287,Z6636,Z287,Z287⟩,(R u29 Z1477 29),(R u124 Z3081 124),Z5964⟩,⟨⟨Z510,(R (R (R Z7399 u16 16) u80 80) u88 88),Z510,Z510⟩,(R (R Z1789 u36 36) u43 43),Z3547,(R (R Z6112 u16 16) u80 80)⟩,⟨Z930,Z2224,Z3994,Z6282⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6502,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1212,(R (R Z2650 u56 56) u60 60),(R Z5335 u48 48)⟩,⟨⟨(R Z349 u103 103),(R Z6688 u64 64),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1499 93),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6004⟩,⟨⟨Z574,(R (R (R Z7430 u16 16) u80 80) u88 88),Z574,Z574⟩,(R u100 Z1866 100),Z3641,(R Z6148 u116 116)⟩,⟨Z989,(R u124 (R u100 Z2285 100) 124),Z4258,(R (R Z6322 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6390,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,(R u49 Z2505 49),Z4753⟩,⟨⟨Z175,Z6558,Z175,Z175⟩,Z1335,(R u120 Z2822 120),(R (R Z5502 u48 48) u63 63)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u93 Z1581 93),Z3353,Z6050⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z7518,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u39 Z1983 39),Z3813,Z6204⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6432,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1118,(R u49 Z2527 49),Z4957⟩,⟨⟨Z247,Z6592,Z247,Z247⟩,(R u124 Z1452 124),(R Z2970 u60 60),(R (R (R (R Z5693 u27 27) u43 43) u48 48) u91 91)⟩,⟨⟨Z491,(R (R Z7188 u16 16) u80 80),Z491,Z491⟩,(R u49 (R u1 Z1669 1) 49),Z3491,Z6082⟩,⟨(R u113 (R u65 Z876 65) 113),Z2152,Z3876,Z6252⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6470 u88 88) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1167,(R u49 Z2579 49),(R Z5213 u15 15)⟩,⟨⟨Z295,Z6648,Z295,Z295⟩,(R u93 Z1487 93),(R u124 Z3088 124),Z5974⟩,⟨⟨Z542,(R (R (R Z7410 u16 16) u64 64) u80 80),Z542,Z542⟩,(R Z1817 u103 103),Z3585,(R Z6122 u88 88)⟩,⟨Z934,(R Z2238 u111 111),Z4062,(R (R Z6298 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6516,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1224 u56 56),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z5354 u27 27) u91 91)⟩,⟨⟨Z353,(R (R Z6716 u16 16) u80 80),Z353,Z353⟩,(R u29 Z1503 29),(R Z3260 u111 111),Z6012⟩,⟨⟨Z585,(R (R (R Z7452 u16 16) u64 64) u80 80),Z585,Z585⟩,(R (R u100 Z1870 100) u116 116),Z3649,Z6156⟩,⟨Z994,(R u109 Z2315 109),Z4280,(R (R Z6330 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6408,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1038 u88 88) u116 116),(R u113 Z2510 113),(R (R Z4787 u27 27) u91 91)⟩,⟨⟨Z179,(R Z6568 u64 64),Z179,Z179⟩,Z1349,(R u120 Z2874 120),(R Z5537 u48 48)⟩,⟨⟨(R u1 Z408 1),(R Z6947 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1595 93),Z3393,Z6058⟩,⟨⟨(R Z719 u80 80),(R Z7553 u116 116),(R Z719 u80 80),(R Z719 u80 80)⟩,Z2030,Z3830,Z6216⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6440,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1142 u88 88),(R u49 Z2531 49),(R Z5037 u48 48)⟩,⟨⟨Z263,(R Z6608 u116 116),Z263,Z263⟩,(R u124 Z1457 124),(R (R (R Z3023 u27 27) u43 43) u60 60),(R Z5733 u48 48)⟩,⟨⟨Z498,(R (R Z7200 u16 16) u80 80),Z498,Z498⟩,Z1712,Z3500,Z6090⟩,⟨Z907,Z2182,Z3881,Z6260⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6478 u88 88),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1197 u88 88),(R u49 Z2591 49),(R (R (R (R Z5253 u15 15) u27 27) u48 48) u91 91)⟩,⟨⟨Z299,(R Z6658 u116 116),Z299,Z299⟩,(R u93 Z1491 93),(R u124 Z3097 124),(R Z5984 u88 88)⟩,⟨⟨Z551,(R (R (R Z7422 u16 16) u64 64) u80 80),Z551,Z551⟩,(R u100 Z1849 100),Z3617,Z6132⟩,⟨Z959,(R (R (R Z2266 u36 36) u43 43) u60 60),Z4134,(R (R Z6306 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6528,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1299 93),(R u62 Z2742 62),(R Z5385 u48 48)⟩,⟨⟨Z360,(R (R (R Z6781 u16 16) u80 80) u88 88),Z360,Z360⟩,(R u62 (R u29 Z1507 29) 62),(R u124 (R u120 Z3307 120) 124),Z6020⟩,⟨⟨Z605,Z7490,Z605,Z605⟩,Z1940,Z3726,(R (R Z6174 u16 16) u80 80)⟩,⟨Z998,(R u109 Z2323 109),Z4334,(R (R Z6340 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6362,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1004,(R u109 Z2359 109),(R Z4418 u63 63)⟩,⟨⟨Z158,Z6544,Z158,Z158⟩,Z1321,(R u120 Z2776 120),(R Z5426 u48 48)⟩,⟨⟨Z372,(R Z6822 u88 88),Z372,Z372⟩,(R u93 Z1528 93),Z3324,Z6032⟩,⟨⟨(R Z614 u80 80),(R Z7501 u88 88),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1963,Z3793,(R Z6188 u88 88)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6418,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1076 93),(R u113 Z2519 113),(R (R Z4814 u27 27) u91 91)⟩,⟨⟨(R u100 Z186 100),(R Z6578 u116 116),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1358,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z5603 u48 48)⟩,⟨⟨Z471,(R (R (R Z7070 u16 16) u80 80) u88 88),Z471,Z471⟩,(R (R Z1630 u16 16) u64 64),Z3452,Z6068⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7642 u64 64) u88 88),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u120 (R u100 Z2075 100) 120),Z3855,(R (R Z6234 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6456 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1147 u88 88),(R u113 Z2556 113),(R Z5122 u48 48)⟩,⟨⟨Z281,(R Z6628 u64 64),Z281,Z281⟩,(R u29 Z1470 29),(R u124 Z3033 124),Z5958⟩,⟨⟨Z507,(R Z7308 u88 88),Z507,Z507⟩,(R u100 Z1749 100),Z3531,Z6106⟩,⟨Z924,Z2187,Z3990,(R Z6272 u116 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6496,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1206,(R u113 Z2616 113),Z5318⟩,⟨⟨Z343,(R (R Z6672 u64 64) u116 116),Z343,Z343⟩,(R u93 Z1496 93),(R u109 (R u93 Z3147 93) 109),Z5994⟩,⟨⟨Z567,(R (R (R Z7427 u16 16) u80 80) u88 88),Z567,Z567⟩,(R u100 Z1859 100),Z3633,Z6142⟩,⟨Z985,(R u124 (R u100 Z2282 100) 124),(R Z4196 u15 15),(R (R Z6316 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6378 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1008,(R (R Z2486 u80 80) u111 111),(R Z4536 u48 48)⟩,⟨⟨(R Z166 u36 36),Z6552,(R Z166 u36 36),(R Z166 u36 36)⟩,Z1328,(R u120 Z2817 120),Z5474⟩,⟨⟨Z383,(R (R Z6886 u16 16) u80 80),Z383,Z383⟩,(R u93 Z1534 93),Z3339,Z6040⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7506 u88 88) u116 116),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1972,Z3799,Z6198⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6426 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1111,(R u49 Z2524 49),(R Z4871 u48 48)⟩,⟨⟨(R u65 Z221 65),Z6586,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1427,(R u113 Z2934 113),(R (R (R Z5662 u27 27) u63 63) u91 91)⟩,⟨⟨Z481,(R Z7107 u88 88),Z481,Z481⟩,(R (R Z1656 u80 80) u88 88),Z3458,Z6076⟩,⟨(R u113 (R u65 Z866 65) 113),Z2136,Z3873,Z6244⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6464 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1154,(R u49 Z2576 49),(R Z5173 u48 48)⟩,⟨⟨Z288,Z6638,Z288,Z288⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u124 Z3082 124),Z5968⟩,⟨⟨Z511,(R (R Z7402 u16 16) u80 80),Z511,Z511⟩,(R u100 Z1799 100),Z3550,Z6114⟩,⟨Z931,Z2225,Z3998,Z6284⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6504,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R (R Z2651 u36 36) u56 56),Z5343⟩,⟨⟨(R Z350 u103 103),Z6692,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1500,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z6006 u116 116)⟩,⟨⟨Z579,(R (R (R Z7431 u16 16) u80 80) u88 88),Z579,Z579⟩,(R (R u100 Z1867 100) u116 116),Z3642,Z6150⟩,⟨Z990,(R u124 Z2287 124),Z4260,(R (R Z6324 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6394,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,(R u113 Z2506 113),(R Z4763 u48 48)⟩,⟨⟨(R u100 Z176 100),Z6560,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1344,(R Z2839 u103 103),(R Z5516 u48 48)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z6938 u16 16) u80 80),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u93 Z1582 93),Z3357,Z6052⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z7527,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,(R u39 Z1984 39),Z3816,Z6208⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6434,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1119,(R u49 Z2528 49),(R Z4986 u48 48)⟩,⟨⟨Z256,(R Z6600 u64 64),Z256,Z256⟩,Z1453,(R u124 Z2988 124),(R (R (R (R Z5701 u27 27) u48 48) u63 63) u91 91)⟩,⟨⟨Z492,(R (R (R Z7190 u16 16) u80 80) u88 88),Z492,Z492⟩,(R u49 (R u1 Z1675 1) 49),Z3495,Z6084⟩,⟨Z883,Z2156,Z3877,Z6254⟩⟩,⟨⟨⟨Z87,(R (R Z6472 u88 88) u116 116),Z87,Z87⟩,Z1193,(R u49 Z2588 49),(R (R Z5217 u15 15) u48 48)⟩,⟨⟨Z296,(R Z6652 u64 64),Z296,Z296⟩,(R u93 Z1488 93),(R u124 Z3090 124),Z5978⟩,⟨⟨Z543,(R (R (R Z7411 u16 16) u80 80) u88 88),Z543,Z543⟩,(R u100 Z1845 100),Z3589,(R Z6124 u88 88)⟩,⟨Z936,(R Z2240 u111 111),Z4126,(R (R Z6300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6518,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1227 u56 56),(R u49 Z2682 49),(R (R (R Z5358 u27 27) u48 48) u91 91)⟩,⟨⟨Z354,(R (R Z6733 u16 16) u80 80),Z354,Z354⟩,(R u62 (R u29 Z1504 29) 62),(R Z3261 u111 111),Z6014⟩,⟨⟨Z593,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z593,Z593⟩,Z1924,Z3672,Z6164⟩,⟨Z995,(R u109 Z2316 109),(R Z4294 u48 48),(R (R Z6332 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6410,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1040 u88 88) u116 116),(R u113 Z2513 113),Z4790⟩,⟨⟨(R u100 Z180 100),Z6570,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1353,(R u120 Z2880 120),(R Z5553 u43 43)⟩,⟨⟨(R u65 Z434 65),Z6952,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1606,Z3395,Z6060⟩,⟨⟨(R Z720 u80 80),Z7562,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u39 Z2034 39),Z3843,Z6218⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6442,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1143 u88 88),(R u49 Z2532 49),(R Z5083 u48 48)⟩,⟨⟨Z267,Z6614,Z267,Z267⟩,(R u124 Z1458 124),(R u124 Z3026 124),(R (R Z5746 u48 48) u63 63)⟩,⟨⟨Z501,(R (R (R Z7201 u16 16) u64 64) u80 80),Z501,Z501⟩,(R Z1733 u36 36),Z3505,Z6092⟩,⟨Z908,Z2183,Z3974,Z6262⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6480 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1198 u88 88),(R u113 Z2612 113),(R (R Z5263 u15 15) u48 48)⟩,⟨⟨Z300,(R Z6660 u116 116),Z300,Z300⟩,(R u93 Z1492 93),(R u124 (R Z3099 u116 116) 124),Z5986⟩,⟨⟨(R Z559 u91 91),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u100 Z1851 100),Z3618,Z6134⟩,⟨(R Z960 u27 27),(R u124 Z2274 124),(R (R Z4142 u27 27) u91 91),(R (R Z6308 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6534,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1304 u91 91),(R u62 Z2754 62),(R Z5398 u48 48)⟩,⟨⟨Z363,(R (R Z6785 u16 16) u80 80),Z363,Z363⟩,(R u29 Z1508 29),(R u124 (R u120 Z3308 120) 124),Z6022⟩,⟨⟨Z606,Z7492,Z606,Z606⟩,Z1943,Z3729,Z6178⟩,⟨Z999,(R u109 Z2324 109),Z4336,(R (R Z6344 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6366,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1005,(R u109 Z2362 109),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨Z162,(R Z6546 u116 116),Z162,Z162⟩,Z1322,(R Z2785 u126 126),Z5434⟩,⟨⟨(R Z377 u16 16),(R (R Z6823 u88 88) u116 116),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1529 93),Z3326,Z6034⟩,⟨⟨(R Z616 u80 80),(R Z7502 u88 88),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1966,Z3794,Z6192⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6420,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1095,(R u113 Z2521 113),(R Z4821 u48 48)⟩,⟨⟨(R u100 Z187 100),(R Z6580 u116 116),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1413,(R u49 Z2895 49),(R Z5620 u48 48)⟩,⟨⟨Z472,(R (R Z7074 u16 16) u80 80),Z472,Z472⟩,(R (R Z1631 u16 16) u64 64),Z3454,Z6070⟩,⟨(R (R Z774 u80 80) u111 111),(R u109 Z2116 109),Z3861,(R (R Z6236 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6458 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1148,(R u113 Z2557 113),(R (R (R Z5133 u27 27) u48 48) u91 91)⟩,⟨⟨Z285,(R Z6630 u116 116),Z285,Z285⟩,(R u29 Z1473 29),(R Z3051 u91 91),Z5960⟩,⟨⟨Z508,(R Z7336 u88 88),Z508,Z508⟩,Z1763,Z3545,Z6108⟩,⟨Z925,Z2188,Z3991,Z6276⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6498,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1207,(R u113 Z2617 113),(R (R Z5328 u27 27) u91 91)⟩,⟨⟨Z347,Z6676,Z347,Z347⟩,(R u93 Z1497 93),(R u109 (R u93 Z3150 93) 109),Z5996⟩,⟨⟨Z569,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z569,Z569⟩,(R u100 Z1862 100),Z3635,Z6144⟩,⟨(R Z986 u91 91),(R u100 Z2283 100),Z4254,(R (R Z6318 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6382,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1009,(R u49 Z2490 49),(R (R Z4706 u48 48) u63 63)⟩,⟨⟨(R Z167 u36 36),Z6554,(R Z167 u36 36),(R Z167 u36 36)⟩,Z1329,(R u120 Z2818 120),(R Z5476 u48 48)⟩,⟨⟨Z386,(R (R Z6902 u16 16) u80 80),Z386,Z386⟩,Z1553,Z3351,(R (R Z6042 u16 16) u80 80)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7508 u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1974,Z3800,Z6200⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6428 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1114,(R u49 Z2525 49),(R Z4916 u48 48)⟩,⟨⟨(R u65 Z232 65),Z6588,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1430,Z2946,(R (R (R Z5675 u27 27) u48 48) u91 91)⟩,⟨⟨Z486,(R (R Z7117 u64 64) u88 88),Z486,Z486⟩,(R (R Z1657 u80 80) u88 88),Z3488,(R Z6078 u116 116)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2150,Z3874,(R Z6246 u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6466 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1155,(R u49 Z2577 49),(R (R Z5186 u48 48) u63 63)⟩,⟨⟨Z290,Z6640,Z290,Z290⟩,(R u93 Z1484 93),(R u124 Z3084 124),(R (R Z5970 u16 16) u80 80)⟩,⟨⟨Z512,(R (R Z7403 u16 16) u80 80),Z512,Z512⟩,(R u100 Z1800 100),Z3566,Z6118⟩,⟨Z932,Z2235,(R (R Z4002 u27 27) u91 91),Z6288⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6508,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,(R (R Z2652 u36 36) u60 60),Z5345⟩,⟨⟨(R Z351 u103 103),Z6694,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u29 Z1501 29),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6008 u116 116)⟩,⟨⟨Z580,(R (R (R Z7432 u16 16) u80 80) u88 88),Z580,Z580⟩,(R (R u100 Z1868 100) u116 116),Z3644,Z6152⟩,⟨Z992,(R u124 (R u100 Z2288 100) 124),(R (R Z4266 u27 27) u91 91),(R (R (R Z6326 u16 16) u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6402 u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,(R u113 Z2508 113),(R Z4768 u15 15)⟩,⟨⟨(R u100 Z177 100),Z6562,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1347,(R u120 Z2868 120),(R (R (R Z5527 u27 27) u48 48) u91 91)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z6941 u16 16) u80 80),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u93 Z1593 93),Z3359,(R Z6054 u88 88)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z7533 u116 116),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,(R u39 Z1987 39),Z3817,(R Z6210 u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6436,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1121,(R u49 Z2529 49),(R (R (R Z4997 u27 27) u48 48) u91 91)⟩,⟨⟨Z261,Z6604,Z261,Z261⟩,(R u124 Z1454 124),(R Z2997 u126 126),Z5718⟩,⟨⟨Z496,(R (R (R Z7196 u16 16) u80 80) u116 116),Z496,Z496⟩,(R u113 (R u65 Z1695 65) 113),Z3496,Z6086⟩,⟨Z894,Z2176,Z3878,Z6256⟩⟩,⟨⟨⟨Z88,(R Z6474 u88 88),Z88,Z88⟩,(R Z1195 u88 88),(R u49 Z2589 49),(R (R Z5230 u15 15) u48 48)⟩,⟨⟨Z297,(R Z6654 u116 116),Z297,Z297⟩,(R u93 Z1489 93),(R u124 Z3091 124),Z5980⟩,⟨⟨Z545,(R (R (R Z7417 u16 16) u80 80) u116 116),Z545,Z545⟩,(R u100 Z1846 100),Z3613,Z6128⟩,⟨(R Z957 u27 27),(R Z2241 u111 111),Z4130,(R (R (R Z6302 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6520,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1286 93),(R u113 Z2708 113),(R Z5368 u48 48)⟩,⟨⟨Z356,(R Z6752 u88 88),Z356,Z356⟩,(R u29 Z1505 29),(R Z3263 u111 111),Z6016⟩,⟨⟨Z594,(R (R Z7481 u16 16) u80 80),Z594,Z594⟩,Z1936,Z3675,Z6170⟩,⟨Z996,(R u109 Z2317 109),Z4318,(R (R Z6334 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6412,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1041 u88 88) u116 116),(R u113 Z2514 113),Z4800⟩,⟨⟨Z181,Z6572,Z181,Z181⟩,Z1354,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z5554 u48 48)⟩,⟨⟨Z455,Z6994,Z455,Z455⟩,(R Z1627 u16 16),Z3397,Z6062⟩,⟨⟨(R Z721 u80 80),(R (R Z7572 u88 88) u116 116),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u120 (R u100 Z2068 100) 120),Z3848,Z6220⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6444,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1144 u88 88),(R u113 Z2553 113),Z5089⟩,⟨⟨Z268,Z6616,Z268,Z268⟩,(R u124 Z1459 124),(R u124 Z3028 124),(R (R Z5810 u48 48) u63 63)⟩,⟨⟨Z502,(R Z7203 u88 88),Z502,Z502⟩,(R Z1734 u36 36),Z3506,Z6094⟩,⟨Z920,Z2184,Z3978,Z6264⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6484 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1199 u88 88),(R u113 Z2613 113),(R (R Z5280 u15 15) u48 48)⟩,⟨⟨(R u39 Z310 39),(R Z6664 u116 116),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u93 Z1493 93),(R u124 (R Z3102 u116 116) 124),Z5988⟩,⟨⟨Z560,(R (R (R Z7424 u16 16) u80 80) u88 88),Z560,Z560⟩,(R u100 Z1853 100),Z3619,Z6136⟩,⟨Z968,(R u124 (R u100 Z2276 100) 124),Z4156,(R (R Z6310 u16 16) u80 80)⟩⟩,⟨⟨⟨Z141,Z6536,Z141,Z141⟩,Z1307,(R Z2757 u56 56),(R Z5402 u63 63)⟩,⟨⟨Z365,(R Z6794 u88 88),Z365,Z365⟩,(R u62 (R u29 Z1509 29) 62),Z3317,Z6024⟩,⟨⟨Z607,(R Z7495 u116 116),Z607,Z607⟩,(R (R Z1946 u37 37) u46 46),Z3756,Z6182⟩,⟨Z1000,(R u109 Z2325 109),(R (R Z4374 u27 27) u91 91),(R (R (R Z6348 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6368,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1006,(R (R Z2484 u80 80) u111 111),(R (R Z4470 u27 27) u91 91)⟩,⟨⟨(R Z164 u36 36),(R Z6548 u116 116),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1323,Z2787,(R (R (R Z5449 u27 27) u48 48) u91 91)⟩,⟨⟨(R Z379 u16 16),(R Z6827 u88 88),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u93 Z1531 93),Z3328,Z6036⟩,⟨⟨(R Z617 u80 80),(R Z7503 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1969,Z3795,Z6194⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6422,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1107,Z2522,(R (R (R Z4844 u27 27) u48 48) u91 91)⟩,⟨⟨Z188,Z6582,Z188,Z188⟩,Z1424,(R u113 Z2921 113),(R Z5633 u48 48)⟩,⟨⟨Z475,(R (R Z7078 u16 16) u80 80),Z475,Z475⟩,(R (R Z1632 u16 16) u64 64),Z3455,Z6072⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2121 109),Z3866,Z6238⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6460 u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1149,(R u113 Z2558 113),(R Z5143 u48 48)⟩,⟨⟨Z286,(R Z6632 u116 116),Z286,Z286⟩,(R u29 Z1474 29),(R u124 Z3079 124),Z5962⟩,⟨⟨Z509,(R (R Z7398 u16 16) u80 80),Z509,Z509⟩,Z1765,Z3546,(R (R Z6110 u16 16) u80 80)⟩,⟨Z927,Z2223,Z3992,Z6280⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6500,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1209,(R (R (R Z2649 u36 36) u56 56) u60 60),Z5331⟩,⟨⟨(R Z348 u103 103),Z6680,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1498 93),(R u109 (R u93 Z3151 93) 109),Z6000⟩,⟨⟨Z573,(R (R (R Z7429 u16 16) u80 80) u88 88),Z573,Z573⟩,(R (R u100 Z1865 100) u116 116),Z3639,(R Z6146 u116 116)⟩,⟨(R Z988 u91 91),(R u124 Z2284 124),Z4256,(R (R Z6320 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6386,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1017,(R u49 Z2495 49),Z4752⟩,⟨⟨(R u100 Z174 100),Z6556,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1330,(R u120 Z2820 120),(R Z5480 u63 63)⟩,⟨⟨Z392,(R (R Z6932 u16 16) u80 80),Z392,Z392⟩,(R u29 Z1555 29),Z3352,Z6046⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7516 u116 116),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1975,Z3811,Z6202⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6430,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1116,(R u49 Z2526 49),(R Z4951 u63 63)⟩,⟨⟨Z244,Z6590,Z244,Z244⟩,(R (R Z1437 u27 27) u60 60),(R u62 Z2965 62),(R (R (R Z5688 u27 27) u48 48) u91 91)⟩,⟨⟨Z488,(R Z7176 u88 88),Z488,Z488⟩,(R (R Z1658 u80 80) u88 88),Z3489,(R Z6080 u116 116)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2151,Z3875,(R Z6248 u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6468 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1158,(R u49 Z2578 49),(R (R Z5203 u15 15) u48 48)⟩,⟨⟨Z294,Z6644,Z294,Z294⟩,(R u93 Z1486 93),(R u124 Z3085 124),(R (R Z5972 u16 16) u80 80)⟩,⟨⟨Z539,(R (R (R Z7405 u16 16) u80 80) u116 116),Z539,Z539⟩,Z1811,Z3581,Z6120⟩,⟨Z933,(R Z2237 u111 111),Z4016,(R (R Z6294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6512 u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,(R (R (R Z2653 u36 36) u56 56) u60 60),(R Z5347 u48 48)⟩,⟨⟨(R Z352 u103 103),Z6696,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u29 Z1502 29),Z3259,Z6010⟩,⟨⟨Z581,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z581,Z581⟩,(R (R u100 Z1869 100) u116 116),Z3647,Z6154⟩,⟨Z993,(R u109 Z2314 109),Z4278,(R (R (R Z6328 u16 16) u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6404 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1037 u88 88) u116 116),(R u113 Z2509 113),Z4784⟩,⟨⟨Z178,Z6564,Z178,Z178⟩,Z1348,(R u120 Z2869 120),(R (R (R Z5531 u27 27) u63 63) u91 91)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u93 Z1594 93),Z3375,(R Z6056 u88 88)⟩,⟨⟨(R Z718 u80 80),(R Z7546 u116 116),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u39 Z1996 39),Z3823,(R Z6212 u116 116)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6438,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1140,(R u49 Z2530 49),(R Z5036 u43 43)⟩,⟨⟨Z262,(R Z6606 u116 116),Z262,Z262⟩,(R u124 Z1455 124),Z2999,(R Z5720 u48 48)⟩,⟨⟨Z497,(R (R Z7199 u16 16) u80 80),Z497,Z497⟩,(R u113 (R u65 Z1701 65) 113),Z3498,Z6088⟩,⟨Z906,Z2177,Z3879,Z6258⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6476 u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1196 u88 88),(R u49 Z2590 49),(R (R Z5242 u15 15) u48 48)⟩,⟨⟨Z298,(R Z6656 u116 116),Z298,Z298⟩,(R u93 Z1490 93),(R u124 Z3094 124),(R Z5982 u88 88)⟩,⟨⟨Z547,(R (R Z7419 u16 16) u80 80),Z547,Z547⟩,(R u100 Z1848 100),Z3615,Z6130⟩,⟨(R Z958 u27 27),Z2242,Z4132,(R (R (R Z6304 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6524,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1287 93),Z2734,Z5383⟩,⟨⟨Z359,(R Z6767 u88 88),Z359,Z359⟩,(R u29 Z1506 29),(R u124 (R u120 Z3295 120) 124),Z6018⟩,⟨⟨Z599,(R Z7489 u88 88),Z599,Z599⟩,Z1937,Z3677,Z6172⟩,⟨Z997,(R u109 Z2322 109),(R (R Z4322 u27 27) u91 91),(R (R Z6336 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6414,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1044 29),(R u113 Z2516 113),Z4804⟩,⟨⟨(R u100 Z182 100),Z6574,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1355,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z5580 u48 48) u63 63)⟩,⟨⟨Z459,(R (R Z7068 u16 16) u80 80),Z459,Z459⟩,(R Z1628 u64 64),Z3413,Z6064⟩,⟨⟨(R Z771 u80 80),(R Z7634 u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u100 Z2069 100),Z3850,Z6224⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6452 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1145 u88 88),(R u113 Z2554 113),(R (R Z5090 u27 27) u91 91)⟩,⟨⟨Z270,Z6620,Z270,Z270⟩,(R Z1460 u91 91),(R u124 Z3030 124),Z5954⟩,⟨⟨Z503,(R Z7231 u88 88),Z503,Z503⟩,(R Z1735 u36 36),Z3528,(R Z6100 u64 64)⟩,⟨Z921,Z2185,Z3980,Z6268⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6488 u88 88),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1203,(R u113 Z2614 113),(R (R (R Z5306 u15 15) u48 48) u63 63)⟩,⟨⟨Z328,(R Z6666 u116 116),Z328,Z328⟩,(R u93 Z1494 93),(R u124 (R Z3103 u116 116) 124),Z5990⟩,⟨⟨(R Z562 u91 91),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z562 u91 91),(R Z562 u91 91)⟩,(R u100 Z1855 100),Z3620,Z6138⟩,⟨Z969,(R u100 Z2277 100),(R Z4192 u15 15),(R (R Z6312 u16 16) u80 80)⟩⟩,⟨⟨⟨Z146,Z6538,Z146,Z146⟩,Z1310,(R u120 Z2764 120),(R (R Z5411 u48 48) u63 63)⟩,⟨⟨Z366,(R Z6806 u88 88),Z366,Z366⟩,(R u62 (R u29 Z1510 29) 62),Z3319,(R Z6028 u64 64)⟩,⟨⟨Z611,Z7497,Z611,Z611⟩,(R (R Z1948 u37 37) u46 46),Z3763,Z6184⟩,⟨Z1001,(R u109 Z2326 109),Z4386,Z6350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17994 ok17994)
