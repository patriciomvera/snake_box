import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s27168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543273516) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 117661435084876) (lf 128104447402149) (lf 128104447402149)) (node (lf 127557309112516) (lf 1044925283906158628) (lf 127557309112516) (lf 127557309112516)) (lf 140203907735787)) (node (node (lf 109960357789828) (lf 900812295390167080) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 8855256902879259574312) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 138005219033158) (lf 135804116164759) (lf 135804116164759)) (lf 17114783987)) (node (node (lf 30238650327059) (lf 109964249694280) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974313) (lf 1080973869248577608) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967038111) (lf 1044909887320539144) (lf 14967038111) (lf 14967038111)) (lf 3211529)) (node (node (lf 1351843) (lf 11274977320) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 1130504671069667342) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 6789149506826970382372) (lf 15638257831) (lf 15638257831)) (lf 3227975))) (node (node (node (lf 1335443) (lf 1335380) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 139653010145376) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1130531060959739942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9372026984762366017710)) (node (node (lf 112710479093899) (lf 900827139401121836) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568007182266614972436) (lf 8855401018067335692328) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 778333) (lf 1099005862830047336) (lf 778333) (lf 778333)) (lf 16577896681)) (node (node (lf 7896026205551422750854) (lf 138549404860500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 1130494775062216712) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 90169349013516) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 125906229502117) (lf 138550008840236) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 1130485979774369812) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 130853024677926) (lf 16175145189) (lf 16175145189)) (lf 3260771))) (node (node (node (lf 13221568645) (lf 756694358065217564) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 7527172387765978988572) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783577230) (lf 1130531062167699512) (lf 130856783577230) (lf 130856783577230)) (lf 1085498367919587536)) (node (node (lf 96217938911371) (lf 918841538044854318) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (lf 2056427)) (node (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 10402988040) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 9002686729286012026900) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 100616656707719) (lf 112162266251316) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026930679425286276) (lf 1071941933398343700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930637) (lf 1044949469739221062) (lf 68727060930637) (lf 68727060930637)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 756694358199435294) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 9298059819944828796958) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353741) (lf 1130537660042870852) (lf 132506252353741) (lf 132506252353741)) (lf 13724936101522781667380)) (node (node (lf 3557007381) (lf 900827140072210486) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 1080963973643927606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 82472499068936) (lf 15101304989) (lf 15101304989)) (lf 115457101795695841518534718)) (node (node (lf 8191210140077751713934) (lf 105563719991326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 1044920335097200652) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 9076897043945958047764) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 2751782921) (lf 109964048269376) (lf 2751782921) (lf 2751782921)) (node (lf 4899528713) (lf 1044920335768289302) (lf 4899528713) (lf 4899528713)) (lf 139104127590573) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080930868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 139651667968076) (lf 101716168319113) (lf 101716168319113)) (node (lf 127557309112456) (lf 1107975678689460260) (lf 127557309112456) (lf 127557309112456)) (lf 16175194343)) (node (node (lf 109962438189188) (lf 918841537642201128) (lf 109962438189188) (lf 109962438189188)) (node (lf 16308920467) (lf 900812290088566824) (lf 16308920467) (lf 16308920467)) (node (lf 135254360342678) (lf 1130531063778312272) (lf 135254360342678) (lf 135254360342678)) (lf 17114783959)) (node (node (lf 100615985488019) (lf 1144024269602144328) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639145) (lf 1135019264605585484) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 137998239318030) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365787996326) (lf 11006427172) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 9371657643955939688476) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1130534359494672422) (lf 130305886822541) (lf 130305886822541)) (lf 7584211053)) (node (node (lf 112711552966797) (lf 94568939421740) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859493557) (lf 7527082324569524437036) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827037) (lf 15570526312) (lf 1827037) (lf 1827037)) (lf 16510779624)) (node (node (lf 188425) (lf 1135024764781297750) (lf 188425) (lf 188425)) (node (lf 1564827) (lf 85221278531592) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 9395814412) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 8412490009117514285188) (lf 105564793733166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (node (lf 16175145161) (lf 114361557975096) (lf 16175145161) (lf 16175145161)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 810737553593761820) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1144000075715477532) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 1130538758749208632) (lf 62127843418185) (lf 62127843418185)) (lf 132507124957392)) (node (node (lf 10671480967) (lf 1135002774548742190) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 7896107279136445759534) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 5460866824533992112136) (lf 6510321749) (lf 6510321749)) (lf 14020088513050138345532)) (node (node (lf 85837127663780156267462668) (lf 112160655638556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 698139315498287116) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 127005875364007) (lf 131953475846196) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 1130538756333289492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110016382146554406048989228) (lf 15972810822) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277173))) (node (node (node (lf 10134560903) (lf 819744752982736926) (lf 10134560903) (lf 10134560903)) (node (lf 4362461225) (lf 1134993975838146590) (lf 4362461225) (lf 4362461225)) (node (lf 14430134419) (lf 16845930564) (lf 14430134419) (lf 14430134419)) (lf 16443662517)) (node (node (lf 99516339626131) (lf 963870386754863158) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 7896107289032050409536) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (lf 1148555359906676926)) (node (node (lf 15101075613) (lf 117658348077086) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 1130534357749841932) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 6789149499130388987926) (lf 7449944167) (lf 7449944167)) (lf 3440961)) (node (node (lf 3825541157) (lf 123158187999296) (lf 3825541157) (lf 3825541157)) (node (lf 44535120437257) (lf 1071941933532561430) (lf 44535120437257) (lf 44535120437257)) (lf 9298240007368016167084) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 16912449620) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 1130504672680280102) (lf 13758980235) (lf 13758980235)) (lf 16175194287)) (node (node (lf 7453250302387237781643) (lf 1134999476013858856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 9371846801737359360040) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167561) (lf 1098992668690514000) (lf 5839167561) (lf 5839167561)) (lf 16577650871)) (node (node (lf 118208171532423) (lf 1008918479804039244) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526441) (lf 2056219) (lf 12953526441) (lf 12953526441)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575929) (lf 1062934733740933134) (lf 4362575929) (lf 4362575929)) (node (lf 108807456308923179341512744) (lf 134151425392676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (node (lf 3020201997) (lf 6641602571436743295004) (lf 3020201997) (lf 3020201997)) (node (lf 8707854107422429315212) (lf 11141341222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695761)) (node (node (lf 918828892453707914) (lf 1080971124496269356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915996881045) (lf 9371756731943835041836) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 1099008061853302892) (lf 1810587) (lf 1810587)) (lf 16510681272)) (node (node (lf 466965) (lf 1144037461594194016) (lf 466965) (lf 466965)) (node (lf 2056371) (lf 1044920334828765192) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 82472901722126) (lf 1892515) (lf 1892515)) (lf 3227941)) (node (node (lf 30239724216359) (lf 117659421818926) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1130511268542185492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8855486620552901755048) (lf 134152767569976) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244397))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 8855211861385427648542) (lf 7449468943) (lf 7449468943)) (node (lf 14027432137) (lf 138001863196740) (lf 14027432137) (lf 14027432137)) (lf 16577896691)) (node (node (lf 1543675923) (lf 900827139937992756) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 7379517383576880857140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820749) (lf 8707493781512778776584) (lf 6241820749) (lf 6241820749)) (lf 1139548161054703804)) (node (node (lf 8117414155484147122316) (lf 131951865233436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 747682759690207244) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 7231952420594004721684) (lf 6778560549) (lf 6778560549)) (lf 3506485)) (node (node (lf 8486322021408760414342) (lf 109963377180726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639725) (lf 135255768875116) (lf 139104127639725) (lf 139104127639725)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 963859941058854942) (lf 11208417415) (lf 11208417415)) (node (lf 7583670313) (lf 7527046293573482151976) (lf 7583670313) (lf 7583670313)) (node (lf 5704818709) (lf 138004279394374) (lf 5704818709) (lf 5704818709)) (lf 16443547829)) (node (node (lf 98966516703378) (lf 1144014369366499382) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953558569) (lf 9298077853035035983936) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 7231952413996934955016) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 123158188507292) (lf 139648580960286) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 1130538755796418572) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 8707691947592964833302) (lf 7986864231) (lf 7986864231)) (lf 3178821)) (node (node (lf 57728185999397) (lf 112163608428616) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047094345) (lf 1130538756467507222) (lf 7047094345) (lf 7047094345)) (lf 9298240007367613317292) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (node (lf 1044936279962452104) (lf 138552827412566) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 137999849930790) (lf 59928820162629) (lf 59928820162629)) (lf 17114718439)) (node (node (lf 42334217805837) (lf 810742501865848876) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 9371864816135868874792) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510256201) (lf 1062977065811017832) (lf 6510256201) (lf 6510256201)) (lf 140204310323415)) (node (node (lf 963857191810515078) (lf 117658683621460) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 698139315229851656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942183) (lf 6789077436038792790028) (lf 942183) (lf 942183)) (lf 3375389)) (node (node (lf 95119098552453) (lf 11543412780) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 1130538755930636302) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175145191) (lf 101166210285606) (lf 16175145191) (lf 16175145191)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783577290) (lf 101165472202808) (lf 130856783577290) (lf 130856783577290)) (lf 132507192107241)) (node (node (lf 9961448981879698046982) (lf 819750800632234030) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 8265006130714777223212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 1130537662861443182) (lf 1826971) (lf 1826971)) (lf 1040507)) (node (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 1071941932593037320) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 9530032142) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 88859811120685952352403462) (lf 139649654702126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 1130517865612050452) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 8560226106682844512324) (lf 16040943819) (lf 16040943819)) (lf 3244399))) (node (node (node (lf 4764803079) (lf 1080953531236483100) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 9371729702649489375262) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948553) (lf 1130531062973005892) (lf 16174948553) (lf 16174948553)) (lf 9224480056519836713138)) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 7896107282434980642868) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 666607516339306504) (lf 6241755165) (lf 6241755165)) (lf 2089087)) (node (node (lf 10551960982613777399822) (lf 94568603549726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 85221546967052) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 882786895523250196) (lf 15638241445) (lf 15638241445)) (lf 3359035)) (node (node (lf 31338833174565) (lf 123157516910646) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436416071) (lf 1130511268676403222) (lf 5436416071) (lf 5436416071)) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 9740205152082650513412) (lf 774711505823563816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369155862459154472) (lf 7379508369780556333096) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 7986667591) (lf 138004682096710) (lf 7986667591) (lf 7986667591)) (lf 69826975260727)) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 8855401031261475225664) (lf 4362543157) (lf 4362543157)) (node (lf 17114603743) (lf 7674728314962298044424) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 303139) (lf 100066832859176) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 738675560569667598) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 114359276273686) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 7046766601) (lf 131954818023496) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035269) (lf 1130504672546062372) (lf 128107132035269) (lf 128107132035269)) (lf 69826438324271) (lf 11275624488))))) (node (node (node (node (node (lf 90117) (lf 13087637548) (lf 90117) (lf 90117)) (node (lf 101716168335497) (lf 123158993305676) (lf 101716168335497) (lf 101716168335497)) (node (lf 114362699776136) (lf 1062939682415673380) (lf 114362699776136) (lf 114362699776136)) (lf 16175194347)) (node (node (lf 900812293645844612) (lf 900827139132686376) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308936883) (lf 7379562412976084877352) (lf 16308936883) (lf 16308936883)) (node (lf 135254830145746) (lf 1269830) (lf 135254830145746) (lf 135254830145746)) (lf 16577880279)) (node (node (lf 47830836371475) (lf 963880282359513160) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 1144024264971288648) (lf 12416639157) (lf 12416639157)) (node (lf 2089183) (lf 9127378952) (lf 2089183) (lf 2089183)) (lf 3227913)) (node (node (lf 1368227) (lf 117659019165736) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 882790748645785614) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 91270471270436) (lf 16577847527) (lf 16577847527)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 688195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 138554572243056) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 1062940781927301158) (lf 130306155323589) (lf 130306155323589)) (lf 1974385)) (node (node (lf 95118293049477) (lf 918828887084204067) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740197) (lf 6641611587432091074604) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007709) (lf 1130537662458789992) (lf 1007709) (lf 1007709)) (lf 16577896633)) (node (node (lf 1543675913) (lf 139648916504660) (lf 1543675913) (lf 1543675913)) (node (lf 2056381) (lf 828747552714588168) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 125906229436549) (lf 139649520484396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 738675560972320788) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 882806686732550200) (lf 132506789388457) (lf 132506789388457)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 774708756574732316) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 900805693018800156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528078) (lf 1062950677531951160) (lf 130856783528078) (lf 130856783528078)) (lf 132507124990184)) (node (node (lf 10671480971) (lf 95668451049518) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 918828887621337132) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 16846323828) (lf 1663131) (lf 1663131)) (lf 2072701)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 16845438984) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 82473304375316) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 127005875314855) (lf 12080283700) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878448541828) (lf 1130534358286712852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930605) (lf 13959299142) (lf 68727060930605) (lf 68727060930605)) (lf 3178869))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 4764917767) (lf 4764917767)) (node (lf 3154485289) (lf 8855355976573503766558) (lf 3154485289) (lf 3154485289)) (node (lf 132506252353737) (lf 1107993270875504708) (lf 132506252353737) (lf 132506252353737)) (lf 13724904574675183108148)) (node (node (lf 5704491029) (lf 918834390481076278) (lf 5704491029) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 9371954895824997842998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353229) (lf 6789140484234552836104) (lf 16980353229) (lf 16980353229)) (lf 1148555360443678942)) (node (node (lf 12953313437) (lf 109961766567966) (lf 12953313437) (lf 12953313437)) (node (lf 16980091037) (lf 1130531059214909452) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 6789140491931134230550) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 7046766631) (lf 112163071557696) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 1130531059885998102) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 12215148598) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 14362001492) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249731208) (lf 11007123492) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192058031)) (node (node (lf 1006739467) (lf 92369916166184) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 7896107275837910876200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135254830145686) (lf 1062963871671484496) (lf 135254830145686) (lf 135254830145686)) (lf 17114783927)) (node (node (lf 118208171532435) (lf 112155823800355) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 1135039055815114836) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244301)) (node (node (lf 29140078370853) (lf 139649252048936) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 936833944174329870) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 7379454319987958022172) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1098969578946330662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913489)) (node (node (lf 774704907278172292) (lf 963877534184423468) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973625493) (lf 810742496564248620) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 16846225512) (lf 1810643) (lf 1810643)) (lf 135256306679992)) (node (node (lf 466967) (lf 1144031964036055126) (lf 466967) (lf 466967)) (node (lf 2056383) (lf 137997836664840) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 129751768203276) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 8412526037914533249156) (lf 109962840309806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 828747553519894548) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145129) (lf 127555697705016) (lf 16175145129) (lf 16175145129)) (lf 3342697))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 6346436652957855711262) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 12349300792) (lf 62128917192781) (lf 62128917192781)) (lf 132506990739664)) (node (node (lf 11745222791) (lf 1144009973803499566) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 9371846805035894243374) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 6789032397843495747592) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 10537312397) (lf 10469670940) (lf 10537312397) (lf 10537312397)) (node (lf 4094009373) (lf 666609718919331852) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 6789149498030877360148) (lf 7315693605) (lf 7315693605)) (lf 3375413)) (node (node (lf 6715398561535624495238) (lf 138550545711156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 16845537300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 16375513158) (lf 139104396091627) (lf 139104396091627)) (lf 3309941))) (node (node (node (lf 11208302727) (lf 918823944785068062) (lf 11208302727) (lf 11208302727)) (node (lf 7583686697) (lf 9298239963929923944478) (lf 7583686697) (lf 7583686697)) (node (lf 1089988771729391762) (lf 114359611818054) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139104664576181)) (node (node (lf 99516339626117) (lf 1008906383028650038) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 8855337980866691924032) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523620447) (lf 7674593206973476683784) (lf 8523620447) (lf 8523620447)) (lf 9408965512754617893054)) (node (node (lf 12886196380) (lf 123155906297886) (lf 12886196380) (lf 12886196380)) (node (lf 4362592287) (lf 1098963530625744908) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 9076545764274534137878) (lf 7986815079) (lf 7986815079)) (lf 3506497)) (node (node (lf 2751766537) (lf 131954281152576) (lf 2751766537) (lf 2751766537)) (node (lf 7047028805) (lf 1130534358420930582) (lf 7047028805) (lf 7047028805)) (lf 8855504637150434525356) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 13422362659) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 17046683732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925323) (lf 882796796832153638) (lf 1925323) (lf 1925323)) (lf 17114718443)) (node (node (lf 1155085) (lf 1144006675268616232) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 918826688598081576) (lf 64325255864357) (lf 64325255864357)) (node (lf 712789) (lf 1130537660848177232) (lf 712789) (lf 712789)) (lf 140204310421719)) (node (node (lf 118209782210711) (lf 1080976073842098252) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992488) (lf 698134917183275016) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 942181) (lf 6789068428839538032652) (lf 942181) (lf 942181)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 105564659515436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1071941932995690510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282128667113555558440) (lf 7231952430489609371686) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 16107462768) (lf 4630618117) (lf 4630618117)) (node (lf 7315234853) (lf 7084324429206577840156) (lf 7315234853) (lf 7315234853)) (node (lf 14027415695) (lf 16845684774) (lf 14027415695) (lf 14027415695)) (lf 7584194665)) (node (node (lf 7527046286980775231620) (lf 1135001675037114412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 7379517379178834346028) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027)) (lf 16376463544)) (node (node (lf 466953) (lf 1135039058432458864) (lf 466953) (lf 466953)) (node (lf 1400987) (lf 1130531058946473992) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 91268994875406) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 88859811120685952419553314) (lf 123156980039726) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 85222083837972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 936856480001867844) (lf 7449976939) (lf 7449976939)) (lf 3309933))) (node (node (node (lf 1006706695) (lf 89620667334684) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 9297933719155262193694) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 936856485035114564) (lf 15101206733) (lf 15101206733)) (lf 16443662547)) (node (node (lf 10134659219) (lf 918833290969448500) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7379562419573154644020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 5534689829625983565832) (lf 8389369941) (lf 8389369941)) (lf 1139548161054572732)) (node (node (lf 1302559) (lf 138548935098396) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1130494775330652172) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 8707691946493453205524) (lf 15906709733) (lf 15906709733)) (lf 3359031)) (node (node (lf 8486322024707295297670) (lf 112162400469046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 828747553654112278) (lf 4899528773) (lf 4899528773)) (lf 130307900154029) (lf 3187075))) (node (node (node (lf 747680011046158471) (lf 1008895937332641822) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7583834157) (lf 8855211866882985787432) (lf 7583834157) (lf 7583834157)) (node (lf 7852433429) (lf 129752774836294) (lf 7852433429) (lf 7852433429)) (lf 139104664461493)) (node (node (lf 98966046916740) (lf 900827140743299136) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543159) (lf 1080969471202066496) (lf 4362543159) (lf 4362543159)) (node (lf 8523603999) (lf 7674674271766769500168) (lf 8523603999) (lf 8523603999)) (lf 3219847)) (node (node (lf 15033958558) (lf 94569274638376) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 10403020812) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 101165136543766) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 57727112224777) (lf 13422461000) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416009) (lf 16845553686) (lf 5436416009) (lf 5436416009)) (lf 1957999) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 13690830883) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 936839992360697894) (lf 44535388872717) (lf 44535388872717)) (lf 140203773452463)) (node (node (lf 9887652997285959254020) (lf 810742495423397932) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93089501971846011145191444) (lf 963862685006069800) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794709) (lf 1130533264412213352) (lf 794709) (lf 794709)) (lf 140204310323383)) (node (node (lf 963870386419851410) (lf 117653516222531) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564861) (lf 698140414741495816) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 8707538819708075819020) (lf 843811) (lf 843811)) (lf 3391773)) (node (node (lf 125905692598437) (lf 117659287601196) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 10403037198) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 107763280150566) (lf 132506789404873) (lf 132506789404873)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 9371756723147742019612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122059750981774) (lf 138001057890360) (lf 122059750981774) (lf 122059750981774)) (lf 132507192107217)) (node (node (lf 1215988393071165446) (lf 900815587817930787) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002839869819446395028) (lf 9298023798844391161900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 1108016360619688046) (lf 1728715) (lf 1728715)) (lf 2072827)) (node (node (lf 1286299) (lf 92369446043676) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 1098963530357309448) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 100617059377319) (lf 100067638165556) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878649893058) (lf 1044920335634071572) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9224444023324234301610) (lf 114362363281476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391))) (node (node (node (lf 1543626759) (lf 1134996726765027356) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260774) (lf 7527172388865490616350) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079633) (lf 1062957274601717828) (lf 16175079633) (lf 16175079633)) (lf 2007157)) (node (node (lf 1220629) (lf 1135006073083625524) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 9371846808334429126708) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 7674512142180183867400) (lf 8389369885) (lf 8389369885)) (lf 14093884496544902529086)) (node (node (lf 10671546511) (lf 95668115193886) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 137998105100300) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 7674728321559367811092) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 22542605918217) (lf 131953610063926) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 85222218055702) (lf 57729796874311) (lf 57729796874311)) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 810740302842593320) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 7527082322370501181480) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 134150821412934) (lf 5839052823) (lf 5839052823)) (lf 69826975162423)) (node (node (lf 3691241495) (lf 1144019866924638272) (lf 3691241495) (lf 3691241495)) (node (lf 3825639465) (lf 918844280784126024) (lf 3825639465) (lf 3825639465)) (node (lf 15101321375) (lf 8707745983091911983112) (lf 15101321375) (lf 15101321375)) (lf 3514795)) (node (node (lf 319523) (lf 105564391079976) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 747682759824424974) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 127553416003606) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 57728185999369) (lf 138551887888456) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 882795697320525860) (lf 114912455598217) (lf 114912455598217)) (lf 69826438291503) (lf 11274838056))))) (node (node (node (node (node (lf 90119) (lf 11678277678) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 131955086458956) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044949476249731208) (lf 1071946881670430756) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192090799)) (node (node (lf 900812293645844612) (lf 918826688060915747) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282388627) (lf 8855301938875533361192) (lf 12282388627) (lf 12282388627)) (node (lf 122060220809366) (lf 2056262) (lf 122060220809366) (lf 122060220809366)) (lf 16577880247)) (node (node (lf 30238650327047) (lf 1080973874818842696) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288719529) (lf 9298122893429356281928) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826975) (lf 8560226073697495678984) (lf 1826975) (lf 1826975)) (lf 3293449)) (node (node (lf 1400995) (lf 123156577386536) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 1130511268139532302) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015)) (lf 3342663))) (node (node (node (lf 1089541) (lf 1597524) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 139654083887216) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 1130533259983028262) (lf 114912724033677) (lf 114912724033677)) (lf 62129856946281)) (node (node (lf 112710479093893) (lf 918828892922937388) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025331) (lf 7527055302971760164908) (lf 134702591025331) (lf 134702591025331)) (node (lf 778315) (lf 1108013062084804712) (lf 778315) (lf 778315)) (lf 16577798329)) (node (node (lf 188437) (lf 139646433132611) (lf 188437) (lf 188437)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 8707691942095406694412) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 6641602578041397330052) (lf 98967723868206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 1130493676355878932) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 107764488110136) (lf 15638241481) (lf 15638241481)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 783715955829489692) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 8855355975473992138780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 1130533261190987832) (lf 1712209) (lf 1712209)) (lf 1085498367919587536)) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 7896125292435443646508) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 16510050422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675347516)) (node (node (lf 10478164998020038606868) (lf 105563585773596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 698136016963354636) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 8707601874500905631764) (lf 7047258149) (lf 7047258149)) (lf 3178801)) (node (node (lf 127004935774343) (lf 117659824472116) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504451858498) (lf 1098963531162615828) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129722466349) (lf 15570108486) (lf 62129722466349) (lf 62129722466349)) (lf 3195253))) (node (node (node (lf 4765048839) (lf 783715955963707422) (lf 4765048839) (lf 4765048839)) (node (lf 4362461229) (lf 9298077834343338311710) (lf 4362461229) (lf 4362461229)) (node (lf 1080987069898653896) (lf 1130538759554515012) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 13724936101521842143284)) (node (node (lf 5704687637) (lf 100066497560630) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 7527172407557188288576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 90169080578056) (lf 14832738461) (lf 14832738461)) (lf 1148555360443678910)) (node (node (lf 15100797085) (lf 112160789856286) (lf 15100797085) (lf 15100797085)) (node (lf 1564735) (lf 1062934733606715404) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 9076536757075279380502) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 57728185999399) (lf 12885590080) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436416069) (lf 1062934734277804054) (lf 5436416069) (lf 5436416069)) (lf 139104127393965) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 12214362166) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 15033172052) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 16845668388) (lf 1679563) (lf 1679563)) (lf 17114734831)) (node (node (lf 2885804043) (lf 107213658685480) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 8855337967672552390696) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1130533262801600592) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577781975)) (node (node (lf 118209782145171) (lf 112161125466188) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 1144046255204073556) (lf 12953526453) (lf 12953526453)) (node (lf 15101305041) (lf 129751499767816) (lf 15101305041) (lf 15101305041)) (lf 3293453)) (node (node (lf 88253503491431971867082756) (lf 95669054717996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 1044920335231418382) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960349040712) (lf 127554355527716) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (node (lf 3020251173) (lf 7527028272577902870556) (lf 3020251173) (lf 3020251173)) (node (lf 8117504253868195217548) (lf 1130537658029604902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211049)) (node (node (lf 918820095354028164) (lf 1008900885470511148) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025317) (lf 8264952087519248678956) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 1071986464089030764) (lf 1810635) (lf 1810635)) (lf 16510779576)) (node (node (lf 3825377289) (lf 1144031961552699459) (lf 3825377289) (lf 3825377289)) (node (lf 1466539) (lf 936833943771676680) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 134149814779916) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 112161863598126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 1130504671472320532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132506789159081) (lf 129754720993336) (lf 132506789159081) (lf 132506789159081)) (lf 3178861))) (node (node (node (lf 13221798021) (lf 819740898585133084) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 7527046288075924013086) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 16845832248) (lf 62128917192777) (lf 62128917192777)) (lf 1990771)) (node (node (lf 11745353871) (lf 819754099167117364) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258007) (lf 918829987132964910) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 7231754255613330292744) (lf 8389402717) (lf 8389402717)) (lf 139104664527069)) (node (node (lf 14832345229) (lf 117658213859356) (lf 14832345229) (lf 14832345229)) (node (lf 8389107757) (lf 698140415009931276) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 7674593213570546450452) (lf 7852564549) (lf 7852564549)) (lf 3391797)) (node (node (lf 8486322024707362447522) (lf 139650057355316) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504384708614) (lf 738675561106538518) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873069) (lf 127557308317776) (lf 132507057873069) (lf 132507057873069)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 918841536971112478) (lf 10134610055) (lf 10134610055)) (node (lf 7583834159) (lf 6420241649148895789096) (lf 7583834159) (lf 7583834159)) (node (lf 6241820741) (lf 138002668585030) (lf 6241820741) (lf 6241820741)) (lf 16980549861)) (node (node (lf 810733704834072708) (lf 1135007172595253302) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813353) (lf 9298059838636526469184) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338079) (lf 8560036922513145774088) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 15033680028) (lf 131951999451166) (lf 15033680028) (lf 15033680028)) (node (lf 8523358271) (lf 1130537656284774412) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 91269531746326) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 7046766629) (lf 138551351017536) (lf 7046766629) (lf 7046766629)) (node (lf 4899512329) (lf 1098963531296833558) (lf 4899512329) (lf 4899512329)) (lf 9298240007368015970476) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 13423108168) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 123159664394326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663115) (lf 1130511269750145062) (lf 1663115) (lf 1663115)) (lf 140203773485231)) (node (node (lf 24740957888523) (lf 783720904101576748) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864341) (lf 8855355982071061905448) (lf 64325255864341) (lf 64325255864341)) (node (lf 794711) (lf 1130538760359821392) (lf 794711) (lf 794711)) (lf 140204310421687)) (node (node (lf 118209782145159) (lf 1144026466477916236) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 1130480481410842632) (lf 516147) (lf 516147)) (node (lf 827427) (lf 7231790286609372577804) (lf 827427) (lf 827427)) (lf 3326223)) (node (node (lf 88255274414894044026257412) (lf 109962706092076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575609) (lf 1130534357884059662) (lf 12953575609) (lf 12953575609)) (node (lf 13282160193960348811304) (lf 7674674288259443916838) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 7527046286976412385308) (lf 7315234829) (lf 7315234829)) (node (lf 14966988943) (lf 882806692436803640) (lf 14966988943) (lf 14966988943)) (lf 7584194641)) (node (node (lf 918828892453707908) (lf 1144008874291871788) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 7379562415175108132908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 16846258284) (lf 1827019) (lf 1827019)) (lf 2056315)) (node (node (lf 1261038683465875464) (lf 1144046257687216240) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056363) (lf 1062934733338279944) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 7231952417295469838350) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 131953073193006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 137998641971220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 1044942872669372484) (lf 16040960235) (lf 16040960235)) (lf 3342701))) (node (node (node (lf 1543577607) (lf 85767544659996) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 6715398556030482104350) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948557) (lf 1130517868833275972) (lf 16174948557) (lf 16174948557)) (lf 16443662515)) (node (node (lf 14161191059) (lf 98966985932852) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 7527172400960118521908) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 6789068426640514777096) (lf 6241820701) (lf 6241820701)) (lf 1139548160517701820)) (node (node (lf 10551816850382935736334) (lf 139648446742556) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 828747552983023628) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 9002839851673342902292) (lf 16443580645) (lf 16443580645)) (lf 3408183)) (node (node (lf 1384489) (lf 12214501430) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091621) (lf 3219847))) (node (node (node (lf 1122313) (lf 1134996726899245086) (lf 1122313) (lf 1122313)) (node (lf 7583834153) (lf 9297933724652820332584) (lf 7583834153) (lf 7583834153)) (node (lf 64327135043605) (lf 138004547862598) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980596)) (node (node (lf 810733704834072708) (lf 105564055699520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655849) (lf 1135012667535818816) (lf 3825655849) (lf 3825655849)) (node (lf 15101321431) (lf 8560117987306438590472) (lf 15101321431) (lf 15101321431)) (lf 3227907)) (node (node (lf 15033958556) (lf 95668786282536) (lf 15033958556) (lf 15033958556)) (node (lf 4228243487) (lf 16845471756) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 107762206408726) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 3825541129) (lf 117661166649416) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874249) (lf 747687708499165220) (lf 57729796874249) (lf 57729796874249)) (lf 69826572574827) (lf 10940039198)))) (node (node (node (node (lf 1204363) (lf 13691543628) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 131956428636256) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1130517866820010022) (lf 59928820162573) (lf 59928820162573)) (lf 16040911023)) (node (node (lf 9887797121270128132100) (lf 819749701120606252) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337380) (lf 1080956277062533160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 696393) (lf 1071984265065775208) (lf 696393) (lf 696393)) (lf 140204310192311)) (node (node (lf 963870385950048390) (lf 123156241842260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 738675560167014408) (lf 1548467) (lf 1548467)) (node (lf 942187) (lf 82472767504396) (lf 942187) (lf 942187)) (lf 3440925)) (node (node (lf 99517145063557) (lf 123156845821996) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 16845488142) (lf 581699) (lf 581699)) (node (lf 15638257865) (lf 11140644902) (lf 15638257865) (lf 15638257865)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 7379562406379015110684) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130855844003982) (lf 1130517868027969592) (lf 130855844003982) (lf 130855844003982)) (lf 132507192074449)) (node (node (lf 1215997189164187654) (lf 900827139535339566) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857884217955877012) (lf 7527172396562072010796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (lf 2089211)) (node (node (lf 1302683) (lf 94568469331996) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 1130537656016338952) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 6124994653782087483412) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 96218610196615) (lf 105565196386356) (lf 96218610196615) (lf 96218610196615)) (node (lf 918844288368394372) (lf 1130531059751780372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 127556503011396) (lf 1941613) (lf 1941613)) (lf 3309935))) (node (node (node (lf 2617368583) (lf 1144003926019784732) (lf 2617368583) (lf 2617368583)) (node (lf 1071952929991475342) (lf 900806792530427934) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556937) (lf 1071964473856475204) (lf 123709085556937) (lf 123709085556937)) (lf 68727329300533)) (node (node (lf 1946329107) (lf 1144013272338382900) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 7379562420672666271798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 81372987424776) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902398014)) (node (node (lf 12819095703) (lf 98966650126366) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 936833944040112140) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 107762072190996) (lf 15906676933) (lf 15906676933)) (lf 3440955)) (node (node (lf 57727112241189) (lf 138550679928886) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 137998776188950) (lf 44535120453641) (lf 44535120453641)) (lf 132507057627309) (lf 3441021))) (node (node (node (lf 110512261111941) (lf 819747494782369827) (lf 110512261111941) (lf 110512261111941)) (node (lf 3691421747) (lf 7379517376979811090472) (lf 3691421747) (lf 3691421747)) (node (lf 7986667543) (lf 138005084799046) (lf 7986667543) (lf 7986667543)) (lf 69826975031351)) (node (node (lf 5838725143) (lf 918844280247222307) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 8855355999663247949896) (lf 4362543145) (lf 4362543145)) (node (lf 1827031) (lf 107761266884616) (lf 1827031) (lf 1827031)) (lf 3547567)) (node (node (lf 352291) (lf 109962437656616) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 1130494775464869902) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 129752439291926) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 101716168335525) (lf 139651399532616) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 90170355925028) (lf 128106595131529) (lf 128106595131529)) (lf 13503521126143666995246) (lf 13087604776))))) (node (node (node (node (node (lf 548871) (lf 13087653934) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 138552156323916) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839309448) (lf 1098968479434702884) (lf 127556839309448) (lf 127556839309448)) (lf 140203907735783)) (node (node (lf 109962438189190) (lf 918826693899681832) (lf 109962438189190) (lf 109962438189190)) (node (lf 16308953267) (lf 7527172394363048755240) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951382) (lf 1044949473161969744) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114783975)) (node (node (lf 47832447049751) (lf 1135017070347386952) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 9372081006510169096264) (lf 12953526455) (lf 12953526455)) (node (lf 17114587295) (lf 8707800026287440527368) (lf 17114587295) (lf 17114587295)) (lf 3326217)) (node (node (lf 1466531) (lf 131952670539816) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 85221681184782) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927)) (lf 3457357))) (node (node (node (lf 872488965) (lf 14362632278) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 139654889193596) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 1071947981182058534) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946257)) (node (node (lf 112711552835717) (lf 918841537910636588) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 7379508371979579588652) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 1130538761970434152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16443580601)) (node (node (lf 3825393673) (lf 1080981569252753494) (lf 3825393673) (lf 3825393673)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 101164465455116) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 8412526040113757855906) (lf 100067235512366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 747682760227078164) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 12348604472) (lf 15638241449) (lf 15638241449)) (lf 3228009))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1080949679992766492) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1071957876786708536) (lf 53331750395977) (lf 53331750395977)) (lf 132507124990160)) (node (node (lf 96217938911367) (lf 1080971124630487086) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 1144008871808499756) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 16846340214) (lf 1810525) (lf 1810525)) (lf 14020088513050675216444)) (node (node (lf 10478164998020038606860) (lf 109961632350236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 1130481581190922252) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 9002749779680795328532) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 100617059360903) (lf 123157382692916) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 1107970730417373204) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792233005) (lf 15838576710) (lf 68726792233005) (lf 68726792233005)) (lf 3228021))) (node (node (node (lf 9597689991) (lf 810737553727979550) (lf 9597689991) (lf 9597689991)) (node (lf 7583686701) (lf 1080950779504394270) (lf 7583686701) (lf 7583686701)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (lf 16980549875)) (node (node (lf 46732801187861) (lf 100061195821110) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 900825484228100160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 6789149491433807593480) (lf 16980353181) (lf 16980353181)) (lf 1148555360443547838)) (node (node (lf 15101075615) (lf 10603888670) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 1071941932861472780) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 90170020102166) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 57727112241161) (lf 117660629778496) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 1130533258909286422) (lf 57729796874309) (lf 57729796874309)) (lf 9298240007368016167116) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 16107044948) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 828753601303609382) (lf 15772262603) (lf 15772262603)) (lf 140203907735727)) (node (node (lf 9597722763) (lf 1008898686447255592) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 9298059825442386935848) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272597) (lf 1130534362313244752) (lf 6510272597) (lf 6510272597)) (lf 16577781943)) (node (node (lf 100615985488007) (lf 1008918477656555596) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622761) (lf 138004279394331) (lf 12416622761) (lf 12416622761)) (node (lf 123709958095056) (lf 134149546344456) (lf 123709958095056) (lf 123709958095056)) (lf 3162383)) (node (node (lf 88255274414894044227608610) (lf 98967589650476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 1130531059349127182) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 129753378816036) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 15033172035) (lf 1409392645) (lf 1409392645)) (node (lf 7315234859) (lf 9371702679952213475356) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898132620) (lf 1130538757541249062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211025)) (node (node (lf 918828891447050372) (lf 1080958479508570156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 8855247897879028072492) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 1130534364192292972) (lf 2056413) (lf 2056413)) (lf 135256306679992)) (node (node (lf 172041) (lf 1135030262339436640) (lf 172041) (lf 172041)) (node (lf 1466523) (lf 1130517864806744072) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 6789068429939049660430) (lf 1892547) (lf 1892547)) (lf 3195173)) (node (node (lf 1368103) (lf 11677630510) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 882790749048438804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638012073) (lf 130854232637496) (lf 15638012073) (lf 15638012073)) (lf 3195245))) (node (node (node (lf 7231862348606289805445) (lf 864780749122306076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 774706002963824670) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052884082760) (lf 107762541969476) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 7986913395)) (node (node (lf 783713206178758790) (lf 864790095440904244) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 1080959575597416494) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 7674476113383164837896) (lf 6510321693) (lf 6510321693)) (lf 1139548161054703836)) (node (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 738675560435449868) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 9002758786880050085908) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 8486285992611741450374) (lf 105565330604086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 747682760361295894) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 134156257230956) (lf 139104127639757) (lf 139104127639757)) (lf 3277175))) (node (node (node (lf 11208351879) (lf 89620801552414) (lf 11208351879) (lf 11208351879)) (node (lf 4362444841) (lf 7379472340983537303592) (lf 4362444841) (lf 4362444841)) (node (lf 7852433477) (lf 127553751547974) (lf 7852433477) (lf 7852433477)) (lf 16980549813)) (node (node (lf 85771907383428) (lf 1144014371850010678) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655861) (lf 918839882737614912) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 91268592222216) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 123158188507292) (lf 138549069316126) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 1107970729880502284) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 7231952421693516349462) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 31338833158153) (lf 139650862661696) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 1130537656955863062) (lf 57729259970569) (lf 57729259970569)) (lf 9298226494919463764140) (lf 100066497421366)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 131955757547606) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 91269867552806) (lf 1679437) (lf 1679437)) (lf 16040943791)) (node (node (lf 42333143932939) (lf 878297596391964716) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661720085) (lf 9298077839840896450600) (lf 33538661720085) (lf 33538661720085)) (node (lf 712777) (lf 16846028880) (lf 712777) (lf 712777)) (lf 135805995245751)) (node (node (lf 819742003734659206) (lf 1144026468625399884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417835) (lf 698136016694919176) (lf 417835) (lf 417835)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 99517413531813) (lf 112161729380396) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559225) (lf 1098963530759962638) (lf 12953559225) (lf 12953559225)) (node (lf 13282160193960214593576) (lf 8560118003799113007142) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730767) (lf 1130511270958104632) (lf 16040730767) (lf 16040730767)) (lf 7584161873)) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 864785692092792876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 1099009161364930670) (lf 2056415) (lf 2056415)) (lf 1024123)) (node (node (lf 237595) (lf 1144052854756982908) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 1130533257969762312) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 101164599672846) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 88859811120682653817520134) (lf 138550143057966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 936833944576983060) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 13153910852) (lf 15906726091) (lf 15906726091)) (lf 3162479))) (node (node (node (lf 2617319431) (lf 963856087936163868) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 7379481342685233922078) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 1044942876092203076) (lf 15101206729) (lf 15101206729)) (lf 16309182643)) (node (node (lf 14161207443) (lf 963869287243235380) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 900818887158333492) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 7231790284410349322248) (lf 8389369933) (lf 8389369933)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399830) (lf 92369580261406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 882790748511567884) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 101165002326036) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 2751782949) (lf 117659958689846) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 882790749182656534) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823917) (lf 3375485))) (node (node (node (lf 4899282953) (lf 1144003926154002462) (lf 4899282953) (lf 4899282953)) (node (lf 11216124835161132335144) (lf 7379481348182792060968) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1761367) (lf 130852286480454) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 98966516703364) (lf 963875884313002048) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953542185) (lf 1144019866924777536) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 101164197019656) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 698140415144149006) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 10066903062) (lf 7986798663) (lf 7986798663)) (lf 3260741)) (node (node (lf 7046897705) (lf 123158724870216) (lf 7046897705) (lf 7046897705)) (node (lf 7047028745) (lf 828752501791981604) (lf 7047028745) (lf 7047028745)) (lf 69826572574767) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 13691805772) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 138553498501216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 1044926383417786406) (lf 59928551661581) (lf 59928551661581)) (lf 17114718383)) (node (node (lf 95118293049483) (lf 864785697394393132) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 1134999473396285480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794697) (lf 1130534363923857512) (lf 794697) (lf 794697)) (lf 9372058511608756486326)) (node (node (lf 963870386419851398) (lf 131952334995540) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548459) (lf 747682759421771784) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 99517413499013) (lf 131952938975276) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 698140415546802196) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 129753513033766) (lf 15638257833) (lf 15638257833)) (lf 3162467))) (node (node (node (lf 11074084997) (lf 734173611149213724) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 7527136358968959959068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978771065159822) (lf 1044936279022436408) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132507057856721)) (node (node (lf 1215997190170861574) (lf 918829992434565166) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857885867424645268) (lf 9298059827641410191404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 15973179502) (lf 1728667) (lf 1728667)) (lf 2056435)) (node (node (lf 1269907) (lf 95667980976156) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 1107970729612066824) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 6789077440436839301140) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 127005338443943) (lf 109963242962996) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 1062934734143586324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930667) (lf 129755526299716) (lf 68727060930667) (lf 68727060930667)) (lf 3342703))) (node (node (node (lf 4764852231) (lf 1144000075715338268) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260750) (lf 8855337962174994251806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178579145) (lf 1098986071620747332) (lf 132505178579145) (lf 132505178579145)) (lf 68727329169461)) (node (node (lf 46731190509587) (lf 864791194952532022) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 7896107283534492270646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 6789077433839769534472) (lf 16980386013) (lf 16980386013)) (lf 14093884496544365527102)) (node (node (lf 12819095695) (lf 100066161770526) (lf 12819095695) (lf 12819095695)) (node (lf 12684992669) (lf 1130517865075179532) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 936830091722801172) (lf 15906676901) (lf 15906676901)) (lf 3506491)) (node (node (lf 3825541159) (lf 139650191573046) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 1130517865746268182) (lf 7047028807) (lf 7047028807)) (lf 139104127590605) (lf 3473789))) (node (node (node (lf 92368171745412) (lf 819747502097350696) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282405043) (lf 7896026211044618059816) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 135250333057094) (lf 65426780905495) (lf 65426780905495)) (lf 13798700558169410289718)) (node (node (lf 5838921751) (lf 918844288233209928) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 963880277192114248) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 936823494653034504) (lf 17114587351) (lf 17114587351)) (lf 3178761)) (node (node (lf 417827) (lf 112161460944936) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 828747553117241358) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 130851950936086) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 92919941079177) (lf 13690896460) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 137999715713060) (lf 128107132035209) (lf 128107132035209)) (lf 13503584176538450182190) (lf 11544059948))))))
set_option maxRecDepth 524288 in
private def p27168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150475d4f098ada3b7a72fc5871e111efe7058eba8f571c1c3d585908f731eac38347af8c3e1baa38ac6330b210f0602583c0837313ac72f40bf849a15ec0bd839d0f5e1ee43df87cd0ec61e0439e8715079a06e408380be9e93054c0a18f47871e05aa3d7c5b30c5217f2220c7d50f5d10f621e84b508813d162a684750cc51c3e3e9870e9e8708d42a4841f1e39021601e80849e8317f43a087630f7d1d663f3875906313cfe1ac82bc9df305ec0f08ef89e7b13dc2874f3b8aa616d431c85ea9e7314441e44f37858a3bea79ac03d01013cce34882e29e4301947904f318d221222797c20f010d3cb61d183c09e5700f403f4f29817a1c4c3c04f27897612d42414f25807601fa3a2c7450e713c8e01d80809e330e8c0238f189e433bcc7768ea49e3f103421f4ea582f63a9278ec5b30b913c6e15780f09ddb3bb43c14f1988520efa78bc57307913c560a580430159122e24587409e271a0429d4f1180b23bca787c65506711de62888e8c83a3060c0e846f78dee1de2786c01d01653a962bc8ea49e1716d42f54f0985ae0742783c47705820472782c57b1d193c0e38d87249e0308a419c4eff829e03d277ec02d1dad3bee0bd857b036d395e2c08e569df309340da4ef782963bd60218e749de70e742bb847907953bc60058eef802e03ba76dc00b002e3b6a776c7930e7d3bae25a842a9dd33adc3b84ee78a661882772c53f0b253b8e76e85929dc3164c76fc3c91dbb39fc3d14edb829603ba76cc24f03693b5e1cd854d08de0eca76ac70709171d8c3c283c8878f0e741e34489891212cc2454ed38ca2158429d4ed188e20eca3cfc3a30f3d3b161678ec49d9f15dc23f83ca8e0b1e4c38242e580d20212171c2e3064a0b92766c03b1d653b160bd8ec49d971cf4389c7cd0e253b26007800b022d3b1e00581189d8b15bc03081b6857f1a24345811a85770afc18e82ba9d8704e435c84eb06f21b746ec81569d8313f42414e218a061834371411f8716388208dc11f002e046a75fc181008a06922f8c40d087517b606980ec8a4717c429185ec9d7b0c8c18d86e89d7715b42c94eb987060b723d5c7630f553ade3e9877d079106460bc8031046e064275ac08f019d3ace04780ae9d63060c0e9c58703a538961be8e249d5f0e8c26e83c28ec31fb418c876f0ec11d5e3e887569d5b0e8c2b283c29d57023c0564ea9828204ec05647c58efe1f543e24ea7830a088c0114e8d80b23a32752c2c7036d3a8e00c853a9d4315ec1e4c39d07913a7e1ce806507953a7639987c98f761f2274dc27f06713a66190833304753a5e0c185850a753a563b686fe8e5f01e439787d50e011e9e3d387498f9a1d22749c5911d2306d4747c76d0f451d163e987449d1b0e741e48e8b80f21df43e986fe9d13088412c4e8780820f02742c1791c260652741c34107250ec61cd83b09d030e741e24e7f8fa61df273ec4b1098610b273dc17903211b1635b86c49cf301a404046538d7e194a1f3c39b0a860f9c1d846538ca6131273bc54307d6164a73ac0d301dd02d6283838d0dd102c6058800d016939ce35e84ff0d3a1b9a738c13906e203ec0ab4e6f8b52117c3254e6d8d7a1a043734e6b869a171c3644e698f321e6c3b546d58d7a0e0427c86e70b060d5c26f86d50b6a03da733c4f91ccb1af41c086e89cc7138c36a4e6188261b0428186130dd20c9c2dd40f78d761b4c36a86510ab614ea078c0f1001e03da044c181007e158c15682090355021e044800b010d1bce02583bc8de3002437986f09cbf142c36f8e5d8fca1e5238bc7d10e2d1bae1c586ea9cb7155c1dd4e598ab208042d84e5783060b5410281d09cab18b42b485949ca715140c84e5186aa05b271bc17309c205aa003c007000238da727c2870671393613f82de9c97056c067801d023139263e987a28dd71af43754e4587463912723c3a303020134011452f8a5e1484722c3c308a20f023e5c22104751ede3e987b68def1bdc3e54e43972a2e4c2624e419c721e9271fc565009a0efa71ec7930ef138ee0ad8117003a033a71cc7d50e5d1cde0698049056603ca37cc6f90e6d02460a080909c6f150c2c98e0b076538d626e840d08a610b2719c199004538c62f9825e9c5f161c0e84e2d8306074a715c0d3022d38a6066825e9c4f0334712c22104bd387e2068e1e9c4738542854e218d7a140c30f86e89c3f11442164e1d89ba11742164e1b8eea1c2e3e6870a8f631f343d84e198d761b523b9c7d50ee5385e3d887cd0ee938563ec87969c271de43c987349c230d4c6fe4e0f8e9e1f4438e4e0d862216bc35846e58d7a1b92705c7730faa1e92704c26d13551f763a787d10fb9381e110825a9c0b1bec3f04e03812616f46fe4deb869637aa700c7e50fad37fe0c28187067137f611082409bf7378c4fc4df98d760d842f286d69bbf1adc6ef4df79bc20e4a6fac7670e371f6c38d4df3832e37c61ac823a9bdf0d0c19f8abe9bdb1d9c3a6c7db0e990e961d283a7098937ae26d85c30d9137a613f8de784420d6419c4de5826e136c0a24de384e626526f0c7d90ecd377e26d86c68f3f15841e0476d8fa61ce237ec6fd0ed91bbe377879f0a3d377603a82168fb31f6c3ec4ddb8eca1c8e3f387229bb31fac394c79b0e511f963f387e49baf0c7416f4dd586b208f237dc6fb0e3d374e2dd83330989) (ReplayFast.packedGroup 6 0x195632a828a9dff010c77f500980e20b540e850078092158c15981aaa00b15841e150038a8a3f2a800c7050f5216527ffc56d07c600ac7fec5451fe53fee2a285690c5a3f047e54ff9804e014c03c4ff780ae3b627fac565009a3cb27f9c7ab00f13fc620b83b09fdf0aac076462b8ad218aa3e0c55707f21f027f6c02b1d191e7e025879e8f83011c3e04feb805a3a3276cc5751db13fa610585591fcf0aac0d54fe385263f8a7f2c55107613f8e2a781929fc30f5c1e44f378aa23cda7efc5731fbb009c746440f881e16ea7edc27f05c13f661e78fb09faf3de437f4fd5848e033a7e9c0471ccd3f463c183c89f9f01ac7924fcd8c6e0f6c2c84fcb806208c473d406180c20b147ab4fc98ac606aa720c03907aa064c7208eba9f8f09fc1c182e08f4f09e43d385949f8b12a42434fc38ab206a27e0ce390f4a16427dfc77b0df2064a7dec0650af63b627ddc47107653ee601f8f829f6f07b41f58fb09f6b11ec1ec81b49f6700fc0404fb18aa239ec70983b29f5f15940d54fad93ea03f44b14fab84ca26c23b0c32704811b6e3b086da9f5315940d44fa7807e01fa7d2c04107fa020a7d1c57b00ca093c71d4f4b8bba19123c0c56d07b60f243c08e7f0eba1e8c7a54fa184ae16147164deb84ae37aa7cfc38505c13d3e0318f4e9f3b199c29d4e8f8116106c7474f9b86f60e627ccc03308363e5e227878b0f121dcc73f8ef89f2b15747c9c42907853ca602f8f1704a23ca27c8c587039d08a6114853a9f1f12e4261843a9dc315b42a18ee09f1b14140b04f8b83be1e427c4c50902e5386e2a4808b006608d404e8e1b07613e1e20c83e69f0b14240b64f8380d201fa7c0c4df08d53dfe3f38f3c9efb12547ad4f7b8aba0f0a7adc49b141518ae1e4862b1eb53de673f8ea08f3316d43cc4e8f817a3a3c1d74f778a82164a765c0331d953dd631b85949ee715341d94f4b889e164420b8f4a8e231c4405e4f718a0a0e140b04f6f849a05ea004c00901793db60208557077d3d8e308843c9c9709347254f5d81fa0f327a5c53d077d3d0e1628ece9e73274408389f481b30a0406c4ee9840e01ac04147138a220ec2004c7130011165e2b68ee88b2b165c2888594882310440484bff97fa2ffc2624f3788360ec277ccf3907613bb62a986390b613b8e7688543006e1e943b983b29da70174126856f02f53b462a185909d9f3a847768efa9d97106c1f34ead8d6619443584e9380be394a71dce3b1d4139ae25984bb0875399e2ab8f2c9ca73a842bd824d1c75392e05e8ecb02f538ee3c2874102f537ae2c281ce8fcf12a43f34dd389ee17c23f3c4ad087502fe02e80be8fb715bc74947158a7e1c523eac56f1ec51f4e0268eac8fa301b471d47cf80da392a3e6c6c11ba51f061d18ee28f770f7c7a547a18c523d0a3cdc0571df11e661d18ed28f270e74767479180ca3cda3c7c1791ca51b5635b8e6a8d971b547334145826e05120aac13902a9056609c815887971adc365418f82f2063a0cac179032906360bc818c832705e40c94147826e051a0a4c13702910eb61cd83ac875f0e6c1d743b587360ed20abc13902ad06d61ce83ca82f705ec0da41b382f606ca36dc6b90db51b8635c86e08dbb1ae436e478d8d6e37aa363c6b70d8d0f361ce83cc8d931adc36446df8d721b7a3b7c3eb1da11cae3b7872a8e431dbc39047638f361e62383c7630e0d1e0e3c987828e1b1e4c38647878f821e1a3a7c7d10e9d1bd63ed86f48eb71f9c3ad47538fce1d4a3afc7bb0f9d1d763e6878c843f1f5410f47098faa1c22376c7d30dd9147e3d0851e894f1e44253475b8f1e129a18cc75f06311d0e3ae83188deb1d6c18c421f8e86087a004c6f500111bb637680089e2f017c78b4f1180d23c9277dc0651df53af61f08f108323152c0c84e218d7a3882750c0651d41398e27c8ebc9cb71aec73146f387461bca72cc3a31cb51ba62c08e5881b304fc06c46598d7e1962371c6bd0dc51b9e35e86e68da71af437441cf8306073a0e6c1830399054609d8150835b06040d641ab830206aa0d3c181034d06a60c081a88397060c0e543bd87460ef21e1c3a3078516ee36085ba8da31aec36946cf8d761b42235c6bb0d9d0a2e0c3828a874f0e9c23541a5830206920b0c13d02c11b5e35d86d69bbf0d3c6ef43bf87460efa1ddc3a3077538be0388e2e8f5f140c3d74e5780e2395a739c3871ce502d635e80b49c7f0e8c71f4df989c637e2771c425077d0f162b6839d1dc60f12743c3a31d0d3a3e3878770848b0fac7ae41b78ade05ec74781b6847f08fc18f82449ed718942c64f69811602f2768c0371da13a4e0f18e929ecf16d42f34f1982a605ca724c1d500fd1ce62b687391c923aea783c55d1e3137a61c18de88e3f1c7c18c879b0ebd1df603582031cbd1d063b187408e2b07dc38a473982f60e7439c877d036e3c1c1e54f65807a39e27b1c1e31d2305ec72a824f1d213d86206842e9ebf019c0404e9382f6093c3168e92891715b424546eb89fe1baa7aec0371cee382c7684e8f9d1e164a717c18305b638ba7adcedd0b213d6625d848c9cbf060c72f4ed18736150c76843c187460f027a7c39d1e9d0ece1cd83b29eaf05ec0db4f558ada3b520e9c07103060b6c0e94f538ada0f227a8c0c500453d3e23d83ca9db305ec76c4f4d8a8615a431685909e97)) (q (ReplayFast.packedGroup 6 0x3d0620f8996918f08d459288c71826073c2c08c5703f225ca463c24f03c229b2460c629009200fc0a0813f1c8e00940ea819d118208d44638b25175e3d046098745849e15d402b82790e8a05ea7a0c141027e391c0fe812d1869231e11a813b083e15243d08aa5146a2aa43d9824f1c7a0ec41da80e7174e2c6410083ef177523060ea86290b6600fc589889716a208045b085692141225e127857500ae3d040bd484786420ccc120813f0652050444b8fd10302062472390b70046428c4238235214e2d9c5ab8b5916a2429412d8629049e2d84463820d0b5a2c4c1eb88bc908f12c42618431066604ec1948b65195a316c63990ab04b6308c12788c10132211a855c573006607540ff8201166a32641eb805900f218b43dc8ed0a1470c8419982411fa2050409f81811006008a7e8c89706420ccc120813f065205047e8825b0306008c45888029fa3229475bc4c30972110a489c251019e2d12458c8b121462d92458c231046a300a457c8af04a2093461348af898612e425884bf16f6093c72148a5828204f4067489786420ccc12084c3027e0ca4258814121563f444898259115e22c472390b70862225c5a88b4516ae2d6402e8e5307aa0f5c5b0820d1625225e11a88a5112d22c6194832106660904855891304b23f44261813f0962050475b82351162225c01183a308622296452841f182609345c14eb796a22d145a7824d0466225a458c321066609047e882350ffd22be85584c3027e12c40a081d5217208d444b826b216e42c44588023115e18f42178eb69163130c25c88b10c7a10ea85bc13f028242da85cc1d52171244e7e883210666090485584c3096210dc217891303aa3adc85ccb5103ae078c5a78fc316c13ade09f8141046a229485a841d1c8e306c0eb8d8a922710dc09f8141122608d445290b5083a0e8c7238c1b18d6008c6c5857b00ca14a40c883bf0e5a0f3c75b4913886e04fc0a0813d16ba18d44898b4f0466229485a83a3004642e44574913886e04fc0a0813d0302391c01190b5122642e630880ce9d2b3a5403c50b7835206042938022914f0dac1c948a5827e050445288a7004542d685a841d08322d5a85acb5d083e314a859d0b303ae07ac58f50b397ea078458e50b1a16207b40f18bf4a16330040eb8c1e9fa30c841998241027e05047e8802316ca060460190ad84621ffa7eacc730af601947ea4fd186420ccc12090ab18462d9426184b1074610c462d8c73006615ec0328fd1180608c42a881d7114e39ec20d872d19161db47eacf6f086e2e427e8cc2318e615ec1d18c5b0066149c0d481d51fa232641068b3507ae3a327e8c1d5184631cc032857b0746316c1ea8fd100ca15ec0a0813d0e7e3b4c0bd8fd5172142ae09f81410306008c1d1852721562d9462d8c73006642b460181a903aa07fc1008b3519320fbc857c56d1d1942b61188802a157429c25884c3074610c411988a716e60e8c854c41f18cd429e29390a7046a200a853c13f02762d3c0d481fd03fe2d54589812d01de2d22852cb6716ca14fc1908333048204fc194814116a2096c127889704662d3c7238b5716b201941ea87da912f04fc0a08897112a008a851c233169d42860a0813f1c8e2d5c01f804916262d241f78ee308ea2dac2b1812d16aa07f484fc2ad034d427604c8146a13713346fb86c8a1330d8c27390891c32199c3394f6388b203347b1509786ce0b441c987570ed116e636085b9098942562679032a127042c0888022a1230acc84346738baa172c29d466b8cd619cc29d508f8ac21e7c796908d814a054225ac4bb096a121a845c7e50e460de483781590be602dc2214f5989fa3d642214ec38cee03e47614f1f88aa3c7a785c63b1e1542261b186d08dab139c36a45338a6619d2843c5630359421627e8442a107187c12e42618d1213fc373425d84c20c9c12e47af8d121eba840c1bb05c541ee307907aa0ff19dc16f507d89f241ee1c586d2a0f3137c70c50778b0e073283ac3571c3141ce03781caa0e317dc837c37909e61b7a836c415012140f606d903ca0b70d2c0a4865f0e421f8c82d4ee78a5a3b9a835c4d70d9141a6116829aa0cf0b540388e2a9c6302dc71850658abe069a831c68b0dcd418635c86b7160d417e2c18620a0bb158c2af86d6a0b7171c26b83ca8dab0d8c70c431789ae1b5214ec317045a0a7282cc65f208d415e2d58218a0ab19bc36845cd8bae173429d505386da1b72828c3490cbe1b1a81cc3612071413e2fb86dea09b09fc15c504b8aba3cb2824c36109be1b42823c3490fba1b1a822c7570e4d40e626f9038a08716140e650418476157c0d5503f832e0ada81ec65b057140ee06d82baa073176c70c503786f21b746ec8158a06b024c2de8240a06703840a247dd8fba0a7a818c32d04791f7e193823c89a319f436e428f851e1d620a4c34509a2026407381488f0f158c0d344218fbe1e1c210502f847608942f3502d80920692815c0f90cee0b82814c1bb04b1409e2ac81a6a04b15447e550238ab200fc0d4502183d23f2a80fc0391fc6384c76b501d81a6391a80dc57b02f540663978fca9f4301bc7d0501780561cbc80150158c6e16427f6c57b1fd9404e27c86e6a02318f42d8500f82b604827b9c4751ee537ae0378deaa01b00a41f68fba831b0a440c64fe980923fa2805c2010355) (ReplayFast.packedGroup 6 0x1ed23a2c23504ee211c19083330482130c09f84b102821d140fa87b30e92391c21887b5a15229c23a4cdeb0e911ece3a28277108e08043d981f5155e1c0c21b875d1b162ff431a841d07ba113a3d9c745108e1d265bc808b03ea08d40128aaf0e021c2404e841f112d1d163a28201040a2fda3a2c2770afa211c1908333048204fc0a08deb039e07443a48e47204e1d1430286e906060f3c5bf8c350f4f107c70d474997ee395c0948bcc8e8b004c190832f009215648138e9708fa19a415c447d865e12fc72f87b484ef211c008801306420ccc12084c309720ca4258832f097e1f3413b825b0e92075423e81eb03f207d43d98745180a32743d38c468f670cbc25f8b4f16c22d543d3c5590b02397c48947458962130c42384b9097e1f34199832904ee096c3a481d508fa07ac0fc81f50e8a10c4012801100260c8412087a70f66107c62747b3846a265a3d3c7a718ae15243d0841f07ae1eb63d98e3d07611e9e2b9839d046a16cc2c087a717ee30d42ac85490f42107c29d87ad1146193437747a78b020cbc25f8e571cbe1e9c2ac89138a761ed684f86588f4f12e425f848d17f62f34604841f08fe2b123a2c04d0e8911f63a481d506660ca413b825b096212e426184bf0f9a211c0088013065e11f43d383a9118e07b40f48b31164616042ab8e5f0a761a9c32c47a788fa2c4c11a83210666090426184b108623d04592447d908e00fc458804106420ccc120832904ee096c3a487a7097212fc3da88c703da07a462b8c350efa395c6318bd7090e11f44cd47b586660ca413b8847007e22c425884c3008210c401e874904b6091c012832104821ed47a08b4e8f6b18a40ea8321065e07b40f487b5083e2d845a48b550d4e2dac15e847505322aaa3dac5490b6604ec51a85c90f5a1ecc3da87b71c7a1be42fe83b5032a159c2b880e703a22eac16b8bc68f4f2ce4489803d03da07a45e08c9d188e395c0928be88e930ccc13b8247108e0c8412087490f4d244e59c803f18091e9e01287a70c52244c5898041007e2d5c4588b4f0a9209e473d8e390e8d244e314823504f21d1c2208e390f420644463c8c7009a010458e48c7964a00fc5fd47a7898612c45b38b39046a01042188f4118b91d26199832904ee096c1238847004a1e9c45888c70a9639ec398874904f218a465f47a786660ca413b825b108e0c8412084c3027e12c40a08e4708621e9a3dec7830f791e9e0248141027e391c1238025027a244c3d3862915623d1c11a82790e8e11043d08baf024604b45eb8c351fa30b547644f4796ae0f5c5ac4ab18c52050409f8e4700f21c0438187730e9209e411a8b571692152480647a7848e2d9c62e8235083e29c41008c9d0c660fbc3d34913828204fc723891295472ecc0968c38922701645ac8c770c5208d413c874708821e8462748c791622d3c602862904f21d1c22087a1112f2fec3a2c04b174617ee09f813d025a048c5fb8bcd0b470b5408b4277908e0c841998241112e22c4463862904ee168c58e85fb12261d145fa4913912e09dc2d185fb163a0c841998241108e231c31488b1004a050409e8973122638b4551820517ee2abc3818749214e4292557c025098612e425884bf155e01e402c8bfe955f04b45d1804b17f60f5c5fe4aa3804a2c7410c8c0105aa2f3402a8aa300f20fbc0918bfb154b012c5d14aa38ad214fc31484c3097212c425f87050f5216441f18bfe9227159c2c08bfd1802016429f83e31fe5226e3dc80788bf72c740ea90b303f2073c2c08c008b4709dc44b85a303aa42cc0f581ed039e160459845a38b460c841998241108e225c46388b10c5206443988749214e050409e80cf1735168e13b8321066609044238897118e22c425884b9098612fc3e68025169e2c4c2a581eb1cf61cb43b689130b463fdc5a845a38b6618a45a7854b004a07ac73d8e390f4a1cb40bc801100260c841978aa516c216041028e2d16aa17ec5ab839b11361bbc326853b0aaa168c5b582b705262aba44dc57316b117ee5aa8b4f02f200440098321065e012c2ab8b49056a14ec148864d11362a8c37785710bf62dbc34a8ab0954b15a42c883e316b129b65a481231699244e19083330482050409e891314d909de19083330482211c44b88c711622a945a7827703aa07b40eb8b6111822d4213bc54b0c52009409d813d1cf61cc43a488a5168a09447a38276954b12c42618847008210c419083330482225c46386291162050409e8fd1154a064439887b10e921e8485380cf1705429e1288278954b01040a0813d17f6107c5528251214b033c5bc4fd180823f447a08bfa9fa3075402081ed03ae265c20f8c571182304a463c8b1098612c45b38c051fa2429459c80410862317420f8a7103da075c46350a59fa207ac4b950a3883e29c27e8c54b16ce07540c887351c7a3f44020804b167204bc5e050a1883a265a7e8cb67004a130c09d84b10862317420f8a3507620ed47e88b39007a038c5e04fd187ae31da44bc84706420ccc12084c3027e04ec25881411c8e00fc0248431112e31745b38b391782107c11a8a351fa206740708aa89fa329c40f081f9118f309c64e88c18b02073a44bc4b10986050409f8e470862211c01f8321066609042d986291182231c589889716a2073c2b3858116c207e4850489783c2225a463c235118e))) (q (q (ReplayFast.packedGroup 6 0xfbc1f18c4e94eb2d5c451c55d114529ce627891317f528d68578c4e9463048c5eb491380b23ffa3edc265132917b626184b90871168e03287da8ad7022c7944005827e05042b5800516262c947238b1d03da400c71c87a5028204fc7238b1d03da151475d8b28800b319c0fc8097066604fc190813b0282391c11d8005169e151401585a30f4a38e40c9828d025204bc5a68b49009617b22d1c141027e391c5a785451d762d62002c55d000a050409f8e470aba07e42d187050f52165472a8637180a362c451c4231e15168e013813f027a01e4099812900ae2fdc5e685a317e9001601381f90462400c80b8ffb0e6238e400280590e161e9404e8595082e188c2f585b518ed225e02c81b48ad715ac0fc88a30e0a1ea444b8e76914715ac0fc88a30a86244c3b987a51e9a39dc3d58ebb0ade30e45ac8c7718fe305c7fc82d71f422e1a489c1f9005a1dbc76b891300f2016461c491380f2244c02b813b18563c6c5d34913827604f403c812900b22ecc83380f1055e2fb2463c13f02760124077456b9146150c5898b230066231c0ea81ed03c62c7458f856b0ede3b5c58c9007167515ae72f8b3f0ad61dc43b98e7f0f4a16343168b390b0a402458d8f4f1651231e44b80330a8604fc09d8593048a1e9458c87731c723b5c8128b3b163a0abc02480f49147150c09f813b03ee228c2c982450f4a1dcc71c813316262c6401990251dae2c7459d804905670acc07a48a38ada04cc59448978ada320a423c5b51d2d1f362ae83be8f5715ac2c947a788460eea3a3c13f027603ba1dfc423077d1d1622b8170879b0ff479643a988ae05b213bc4510b61067639f87830799065674283b0812f211c01283210666090426184b1012e2d940ca843118b6067459a803f007a22c46018bbf04ee0ea464583ff193211c47db43a98836265a13bcc7307a626520cec09706420ccc1208847032a316c0128b65033a300c024827719320fbc0fc83a91d1a31ca1d4c56d18e509de62d819d18060ea413b854b87ae31ca1d4c55903aa07840fa81a71846310c2c0830303a109de62d819d180615645df82770e021bfc3b98e7f1ee632c46398ea11846080484f8279825a310a13bc07900b231ca0cec1eb204a1cd43828c7300b20f5c03c41958082012c04dcb35025e2efa04bc84706420ccc12084c3096209dc04b8b73046a06740208431013609e4463874707fe315c3a28c4e813712c4020803d098610c45b982350136107c561819507522eca0cac13b01c628d204dc041007a08d401288c7175e026c85a8abd093a2b0a04dc54b02f208d4627874518ae026c0ca9021053230d43538c5e81370e7439687310e1610dc5c1808b00be026c4cc80df0dd91d162a5863303da15b41ef87a6833b211c04b8b73004a067459487cd083e231c592854b00962c643d58e390f4a1d14598863303da15b41ef85908f9b025c13b884706420ccc1208b730f9a06745948235004a0ea44638b2500962c643d587b38e621c2c3d98801811602721d4c4c309620ea41e9843115790676423809716e61f3426184b110020ea420f8431033920061e788c7164a152c1fc8b31165218cc0f6856d0f4f3f040c8419d879e211c13b809706420ccc1208b730f9a08d421b8b170f4e06723e6c23506420ccc12084c309621f320cec13b146a2c94025819d16311f3621790a116591ece21b8b168f57152c11a8191032a40840f6829916462cc43538b3a8e8f42d44cb4279846a3d020cec0e31585025e5b98277108e009419083330482025c0ce82790e8e1eac21b8b8c8f570164319853f03f20f8c2b68ff28e8f01641ce8235004a022c3a387ab18ae01340258c01177605e40f581910e5a1cc4376870b01ba026a3d5c3d70f4d1d1e319853f03f20f8c2b687ab1ff109e6012823518de18cc0fc87b30e761d1c13c82470f9a012c5d98437170e3b4c60b8123025a16147168bdb05aa30e23e6c4c3096210c47a08c4e8f6714fc261813f097212c425f81410ee638e40c88bff1c8e313c20f83ef076106760ce88a30f99067626184b1085e025c11a884706420ccc120899700b2107485a8c87009a18cc0fc8fff1b15025e11a8847004a0c841998241098604ec258832f033a06240bc854b03d63f2c39687b3112e10bc400839d00b240641eb83dd18a6324402582bd176e0a645188aa9012e03743764801898612c421781eb0a963f2c398870b0e5a05e411a802506420ccc1208913004a04ec4cb893d1002107485a809700961bb406e8bb69227001404e88a3883a31aa44bc19d03d6152c7e587350e0a09dc4238025112e40647fc8059086e2e1a44bc3e119051ece0f5854b1f961cc43858235004a1ecc04e800520321a9c1f0813318711f3611a83210666090426184b1085e265a3dac3e107e631aa3d9c1eb0a96009420e90a90e8a0f3c1fc901900b231aa3a2c4171cb1067611a884706420ccc12084c3027e12c40a087451816391c024819d041610c43d9841f186a04b45d747b3827628d455480e1175e16bc1f68abc8e93197c0738bc48e8b1d1411a807506420ccc1208749216625ca3a4c23504ee211c19083330482130c09f84b10282391c024855908621d243d9909f0dae1ed40f08c13174e30ac20f847515851ed65388a75216a170431e8a728f6708d46078c3503c2428a3a4c23503ea) (ReplayFast.packedGroup 6 0x1e40ea81e1098612e421c843b1bd630c206ec0590986013c2588141027e391c2168095004e00140d380dd03ea01e43808773033e0804389419f8986013c258842d12fd037602c8141027e391c01380dd033e0e6c47f87139d420f243898c1291ff3fa402c8141027e391c72b83af0c463e645188bae87373fa402c877b0e0e01e40f0839b025e2e9a1cdc05901ba397c1cd43af88061ba21cdc3c90aee33120cfc059028204fc7238027186a067c0f08c0f07361e2c1d787750e1620045bf8deb1216311a1d7c141027e391c61a813d0762144444b88c708ee2eac08c812317a50e6e3b98ef8833f050409f8e47186a060409d807914e228b4444870100461dcc024819f075e2eac0738a7a81bb08041058ea1181d02560278097000a069c11880dd0dfe39fc04a839b11fd242e317844e91ff130c25c84b1097e2ffc5fb80591216081472b8e5f179a1e4c604409581ba1bfc73f876d0e0208c41158027009e025c00281a70aa607d447f80951fbe0e6c60285b50c723cec51bc5e91cfa1454485cea117e914561d1832109622c7c74b439b8456130c09f84b909620504723842d01bf3cec21c40958ee608c411584c3027e04ec258814117fa391c2168c4f1e760e6c1d88c770a2a153476c8c7b182e1d241008bb3145a025406f48ff809e00140d3805900ae305c5fe8201216e012447f40dd846208ac0278005034e037402c805700aa305c5fe8bdb040242dc72b8049154523fe0968bb281bb08c4013804f000a069c03c81e103ea037460b8bfd1872395c7f48bdb02462eca06ec27104de098c0fa81e10462013c00281a7012e04fc0a0839d089e1e2473f83c90ace15cc06e83a31c8e2fd46028b3f17ed0376118822b000a013c0d38097098612c42168f3b18ba037447ecc05188e3fa45e040dd804e0ccc190813b0652048c06e8a37147e291431c839904b6395c5f440dd812a038c06e83af0ee2242c37641a7898604fc09d84b1028204f45b08b31190e31bc01383dd073a01645b78abd046230040c08e47085a101462b8a4111fa23fc04a802300922eec06f870100f207840fa8123183e069c61f40df8ee61bc406f83ae957b2d845988c8718de2dbc1ee84c3027e04ec258814116d630040c08e47085a10145208abd11fe008c024819f1776038456a4b6b80b20f740138b6a96df01641ee8027027e050420d8c571c8e30045b5c1eb163b1de480c490787d22c744834b3f83062c8a59dc13316a92ce60938b54965313cc81b4b238aa60cbc25f85b50a761a9c3528658963f199c3684b1d9c263cda58dc2311319013e002804f19512c660fa8c3e834f3f445f0404f809e069c75b4ab196a2309c60b856b16f50ea6013802d16ad013e0a083210666013c11d80970c7e069c09d8329027a033c12d83a90dd1013e027813b027a114c0b648a19142228c4c9826713d5228e132826d133d22864c688a11369013e04b863f064212c4291804f0da1228613989a88e8b31ec65b8f17172d013e190813b065204f402786a707321d123d9c5731d1915e62ba8b55187230d45fb80590aa240622bac1eb03ea2fda13bcb6f18c6241c604404f812e18fc2918141027e154c2f585350a6e008c012852b0f6604ec2d881d50d4219bc2ba827701e2013a2bac0970f662d040d383330652050409e825b019e15d465d8c27172615e44504575986215d45cd88a180a61e6c450873f01161c145ab83ed00f122860298e4a8f67154c21183f9077511f6403802284ef0c8419785810402409c85b81d10cde012418182b883a71a9c36841a7812e16d431d81d3114611f42a98f0b0bd2105c55881a704ee07544508b13163a2c94118902500621eca450c09711462abc4504b178056009c5a748a1812e154c78585b50c7617a45588277040a114445042778afa09da450c0970b6a18ec2a985e91562060c2be8321096222843684905903214ea450c5e906420ca433383990a76228447982731209069e2be8201034d2ac62be832109720ca425888510da21a84373490783d6409223ec09703a6228c0028b611662315c013847d120e30042a88ab1162e4062558c3d718dd241e5988ab1120e2c5e02c8c6e920f157c785841708fa228c62b80790e021dcc1d885111d1a31ba3a4c0492121069e0c08321096242dc0d380130cd61b4223ec5b503aa07840f581f5183e300461f81830b0a157c85b847d002614ea0e9c00506660c8411d8b410e922d840e981d503c207d460f8c3f0b0a40240948be083a72ac40a0813f1c8e315c1cd8027120e31bc02c81d300f2091c37f84370e1e3da45c64907994a31bc468c0591d163af20e9c02700b201e437f870f1cfe1c0421b8b8d1d1a0f1c750808b0176146c60f86f103a6040c5f047498afa025c2da863b06420ccc11d855f030212e419484b10e921b9c42886e908a2179c36886670cde14ec009900a90a30ccc1948621086e09623a4c57d012e16d431d8321066608ec2af8ab1028204fc7238181098604ec19484b1027a1a9435083990da2179c58b80230e9237cc2d88e1d02e11d2609f813b035603d42d78901120e23443a48850962f15f40cc82769563050409f8e4716822abe63383d719050016557800516820fd41f18c6a955f00141e78097155e0fbc1f187a78f4e313a557c005079e025c59483d5164a1e9e2ae87a69553)) (q (ReplayFast.packedGroup 6 0x1ac0388b3517ca22c40fc81eb03ea32646018a45188522c613c8aa500d62cd4016806f172231cc53680510016241c6458333064204ec0a080790e021bfc3b98e391cfe3c5c6568abd0a2215b41d88c99082e18f43748c03047a39ec05988b0957b09e45528c7314da01ac7f58b34954b29b413c8aa5166a00b46118b3518e60784028857b02522f940368b911d2a1e6a552cc2314da09e419984b9065212fc0338069172209646398be5090a093423d8ac894f704cc6214a6d87a631ca13cc09704f231ca51bc047084a3aa213cc2791932241c6458a41084a316c1ea8907191629042128c5b082e09e464c8a371e462cd251bc5430ada00b451b83b094830ccc190813b028202b40588045047928de02c87711cfe3f8213cc09704f22cd451b8a4084f3241c64580970f82316c01682791846078463983d71e0909e613c858103a2241c64580970f82316c63983d712fa07ac0fa8c03188601142ac8303035509e604b8a6d177e29ec611820504f129ee1998097064229b45df8a7b047a300c0ea89071916015c2a587710eda3b647ea8cac95473f9420b80b094f7082c13c4a6d866604fc190813b008629b411e819701d929b609d81410155152e4838c8b0f82316c016813b0162105c2a58fe4948300ec0414a3786660c8409d8141041a001411e803b01551cbe2a880390e5e39ea483ca37120e2d942228333064208f4261813b0962050405880ab008e10aa51bc90716ca1114261813f096205040228a37088a130c25c843b00ce2cd45208c2318e629b44838b6503c23f5c028807900523b6c5df4a71816e10ea536c3d918e5290622284c309722904037843a948b3fa40918bbe9483241c5b28141008a111425884c3027e28de723842b1d51241e0498a411722241c51b8a6c920f241c5228b35088a130c2588093085e0f3c1f48e3f18b528de5228b3503c228da483ca45166a300c4838c9907ea07cc5388c2300ae405a538ca411722024c0378096920f29045c88093120e29b6611806f0009241e601890718b629b45228b3503b628da536c445098612c4049842f079e396251bca45166a015c0138a3700f1241e5228b35004e241a522ca411722024c0338096948302dc2228f8e946f1bfc73f8ea118e528c6279815883cf14fc0f3859091ff16347058eca9157136c1a786c8903f078461848079bb60e4a401c1e103f2307a3bcc30d07311c4e0fa8c0e8e07006400d857d164517ee09d813d02d915d62a985b08a6b04fc09d8029162e3fbc5a443bf824a2e9a002c321000a04ec194813d02d6080e1888398834f080c1f581a68407313c1ef8c56834f0f4c637404f8aba01041fd83be800b0014027813b027a05b422b8086812b37ac21d404f809e17b404a8deb1f1d0256002804f064204ec194813d04060e640b5407d807e42da027c3330652050409e8f8f009e096c067404f9f1e01f41908333012a08ec0278141027a033c1cd8611133e069c31b8c6e8737130c25c84b1097e2d641188bfe83a72e341268c1e833f2fd41268b7880fb130c25c843b033e0c8419980950476013c00284c309622dcc2f681a7073610b403e83db07a2315a03ed0b10276074c03e851593e2251c04c899480fb01f449d897f013225ca0e9c13f0282074a1cdc13f028201040e9c023215a050409e8c010c6e033c3088832834f025c1908333012a08ec0028f3b1cfa01041fe904a833f3e3c29a83210666025411d80970a4e130c25883a3085a17ac19488a501bf184412d4095898612e421d804f028204fc72384c3096210b40c08005007e008c06f809516ae2d441e8857b00ca050401f813d019e091c1e487850e8239240bd4095828204fc0c0803f0046391c04a8c6681bf2d6462780958836207a027cc6b1836001409f8141027a013c0678247012a0604723803f18a6008c724857b00ca05ec3fe873f041a1e0c64383d51d4102562bd806516ba0014199813f0642050411d8d8b0462075c3ff880302f6008c39d80411c724094629404f98362d740028333027e0c84194814104b22e2c1268807100a008c01f823b1636362a002c04f012a2cb4635805907362d7400281a7098612e421c843b01be0ea460d8deb033e075458e8d8a81bf013c04a87b51659025604b8005009e069c2618333027e0c8425c8141012a105c06f839b087210ec79d823b1c8e2abc0cf81d30836313c1d7cc130753078478241d396b22d442bd81d2873704fc0a08b171c8e0ea20e9ce8d03c207ac0fa8b51169e2d547f48e5714d9037e04a8417000a013c0d3809709860ccc09f832109720504589841b164a391c11d80de833f08046f54095812a2d0206ec321096216c40e98210812b013c3da804f000a069c09f8141012a2d6402c80dd03c207ac5a88b4f1c8e0ebc1d48b570c463e5a06ec059027e050406e8b4f1c8e0ea45ab818980f21c043b987790761037602c80970aa60ccc1908189005608ec03c87010dfe1c0c3b98e7f0eba3f945ab890b16ce16d431c85e90a2a3a845a84095812a320c0f5802700b22c7204ac095009e00140d3809709860ccc09f8321097212c425f814101ba08ec5ff819f03aa42cc2ba81831cae397c5e6848d181211fc4558ac50bf6008c5528e7c833f016401385531fbe01e460286ff0b6a18e479d8e7f146d0376641804f004e016406e87850e0e) (ReplayFast.packedGroup 6 0x301205dc13b02822e0c5bc80b9885208e4059409d813a15bc039807d017231dc05d80251d1902ee04b85270bd902e62b7805700fa3a4204ec07300ea01f404b813b0282305c61380590c5a244c5fa855f013608e40228217035a02cc15684271856306c2a0862a80e70014039806d001602740138b4d024e14d45aa409d800a01cc0378c8307360f841d48c1e80e70014028801b00fa025c26184b90172157c0398c6f170e2d6404580270ad63fe438086ff0e121db43878ed3182e01c45ed80bb017a091c1288c770b6a161474b809d038207142da8051098612e425f8ee708761a4c0bc85e7091a114479c46938b6a006400d8321096219ae07b84b906521b9a04ec0970abe001400d85b51d2e161400c800b065e12fc0d581a91f1e0734115863b013a3b9c20b86950bce19ac32c456b87ea31ac1e783ef0e06313a039c00500a2002c03e807307c615b42b580711fba15b41f1807d168a3b545a68747167115ae1f1800500a201f41cd8027168a394c5a8439b8ada0f8c03e8e8c8207150c1d84073800a014403e8b61171a009c1f080790dfe1db40398be100e2307c2bd879a80e7025c5c68b61000a0f842b58c9d0b6a014403e802700f21bfc3878e7f011602e42af8019003601d42618321097212c407c879300e632942c28e970206091c07b8179038b18ec21d41798b6a130c25c86210bce10ec22886950d263ce405d410387c2014403e802700f21bfc3878f6881730014028807d012e0ccc194813d1d322c5c3d380790e021bfc71c8e7f07360e740e2824704b2071c12f8071037a02e46008b61171a2f840bc90190462022c37885111496040c0da40b9873a0014028807d162e01e437f870f1cfe3a642b681b50f322de45a78bcd011602e4081810710fa1bb23ccc00500a201f4489856d012e405c31b8feb14ea2d721cdcc6f07361e3c5fe41c58f7e01f458b80970f4e42bc0028075042a0714038805100fa2c5c04b87a700f21bfc73f87011c7200646008b61171a2f8481290190ad61e4c62b854f193a32943cc8ca08f4f0f841e78c6f07ea0fbc3d38c6a8f7f1efc75b480396f23c5c60247bf9f1e025c31d807d12ea3a644b98267130d1d1e03c8ff90a691c4e71186c88e07108c71f4123983609345c5407d812e0754381807d0e26026c002880300de048a389c1f903d63002091c07d098612e4091844280fb01f45a041238e06075440185850e2640240fc81eb17c230042af809b000a002c0d582ab02462eea389c1f916311c0e03e8b410e261c0c0fa87468e271a9440f870380fa07543df809b1682001403887130e06001426184b900da110a40fc8b100fa2d042c0881e91631efc0ea809b000a002c2a981ab00fa2d0445887030606207c199832900de097c0e648b183aa154c3df809b000a002c0d5801b00fa2d040c0833306520cbc25f82e10e2601bc0e6825f0b6a14ec33486588e270784389409b808a026a3dfc07d168207ac605474782522f4a37bc69d05cd152e37b8f44877f31bc1eb8c568137157c11c81a880fb075403e80691e22001203ec7bf07f6026c25c84bf0a9612141df88b10e8e01ac0ea800503d201f45e648b180d6075426184b9096212fc00281e900fa2ffa3a3c141027e01ac0c1802308f620aa1dfc74703be0efa3a3c1df179d152e5e981251755149e2138ea88137130c25c809b0a4e019c0358069179e078c5f087030885149e0ea8f25000901f611c807c8137026c1fdc03b0016001204dc09b1c9209e626184b90203019c21d409b83aa021c03f83ff00d61d1c1df81e3024a2eea04bc13d120e322c08083cf04f2316c04b8c030072154404d8b3507fe3264639856d0a4e07540ee81f11846310c2a58be51e9e1dfc3b983fa8f7f00f43a3454b9fa23e0a293c101120e322c04d8b3518e60ffc64c827918b6025c6018551079e1efc080809b166a09e462d80971806154401c83cf07f704fc09d8fbb177e0ace01e80ee813722c4080807504f2101c639805918b6025c6018039079e026c7f680790e5e308c380822b00e21dcc2a580048137025c60181db03de308c72b8c42812f026c0058045012d026e080890719160acc64c83ff166a026c7f48a7a813704041598c99120e322c1ff809a8567231c08083fb166a0acc13c8c5b18e615b42a18181079e04fc190832f028204f45df80371f7609143b881d51cfe3d3c5f280690046149c0d582b90606045a159c3fb166a022462182b302622efa159c13f02760aca458c12917c90fee08080750b16101c13cc279177e012c5228279920e322c08083fb025e2cd2080c279020228dc5c88067116128de0808279146e2f9403488b0946f28dc0808a6d18e60f7c0958c99041e310a536cb3504f2002c0918a458e8e2efa51bca6d016e28dc6118333065209640f0824d12e928de080827900d622c663983e11669040613c8abd18e60e740388be500de2e445528b35148a22c462d8051120e322c09e8a3716ca009c7fc808b12c6204c4be870103821bc408089d0957b308c5528b35148a22c462d8907191631cc2bd8a371fba2d92552c279097212fc0348c7317ca121423d89f4948b07545228a6d810e2cd2522ca6d148a3262536c8b118b609e400581f3180615947964a459162316c13c800b120e322c3e081d506660c8412081eb1f86300a458c279154a)))) (q (q (q (ReplayFast.packedGroup 6 0x10a402a81830046014c10387fc80ab0fec0a0813b00f60014055822b012e3aa42148417031201541e7807d027a048c75a824704ae05e413b412380f600141fd809703120504199813f06520964091819f100a11f2091c055079e025c1fd807b000a3aa421482d480f7015403e84b9097e01ac03d806700d21214194833304b204f44ba8957130603f40d3405584f20014194806b0666019c12c818d00aa12e425f8069090a025c09e81d302463eb40d3cbcf049a2dda091c1a7009e0fc4091418d897212fc03484851356125c4d8405584f2001404b818d00a90b560a0813b015608ac754841700fa05e4197427987f609e404040539d52025c0a0813b015608ac20b818900a601f40d382d51802315c0bcc55102f109e61fd80970a4e09e2053c5510072029a197cc4f18263a4c5c142d5827605040568417015608ac09f82d500460e6c2a18179065e362a1cdcc53065f18dc41a42d5827a060c7c78eb5048e095c2a2817904ef313c0e28c1284af130c25c84b1097e2ffc5fa81c580ca0e6a0bcc03902f1029e7b982991f7d027601c85511cf5015626184b900ce110a029c13b028202ac2ee80ac804b025c02a8025013a2abc02987b4813b320c02a80a7004e00a404e8b1716923fa459d409d812e0094053802b005a071404e8bfa838b025c01281898276050411c80aa814f009404b80a70a4e17b4053809700aa154c03e84b90b6a18e40e285e70bd2105c2138429045608e40c485f104ae016439783ae84af050409e825700de033a0c4c05903122fea0e2c025014e025c09d8141015a179405540dd80363a8a053c005012e0154012827701ba029c036806f00b201f403c86ff1cfe01641d483c708f62f3a053c0050aa615f42da863909860ccc25c8329014e0964310843b08a21a4c2f340a7800a00642a9857d003616d429d8639065e12fc05386590cd2199c8058e990bd1029e00c85530afa006c2da853b0c720c842588681014e03dc22885e681bb016403e80790dfe1db43808005073a015426184b9096212fc06e81c500e23a34288851b0ae62d9c7218be92032022c37880d1024e23f213bc00500aa025c0c685ed012e0154002818d00b201f403c86ff0eda00942a9863f00a603740e2858100b201e437f8e7f0dd2200c3808e390b6208142bc8fe30e8a1a844688276838b2ac4457901a81bb001403783a901b9063600c801b0aa60ccc19485b50c7215f429d85b1031a18840538437037a09620c6c4b9065239b2053c4c30972029c31041798762384c73d40a7819610ea04ec4291d51014e1fc87cc804b025c02a80a7004a16042618321027612e4194813d087218fc0b6816b08ae15d41028398804b002c0028047155e025c02a80a70b0212e4261800b000a05e412b80130aa610ec2138f0b00a608ac59f80450086011c012807d05aa1c0471c809d175e2fec0c68c34813b025c02a80a70b0212e4261800b000a05e412b80130aa610ec2138f0b00a608ac2f980450086011c012807d013a1cbc5fe409d80fa025c03c8e8d0e0214442bb87731c7239ec5fd809d1745029e053800b000a0114023802500fa04ec6098bf5182e01641eb80790e5e1c041158773154503763d98c26814f002c002804700aa01f404b81af00ae2abc05380dd038a22bc16a86ff0eda3b640bd857b18ed0b56012807881bb18fc00580050b6a15f4428861f02f1029e0058005008e2abc0d78045012e01542a9807500fa0b5420185b50c7215f406e80a6873715ec71d42d5804a015c03c86ff0eda39fc76c8ea118ed0716199832904b622920bcc0110026154c19084b10b6a18e4310866b014f179c05385e880e70394071894080ab025c0398055079e3c1c554805500e6025c1e78f07077d02ee0c080450045015602a80730176315c016807d012e04ec0a08c6f00b205e46008239008a02cc20b818882f3016405d8c5702f2010c5dd855100b200b403e80790e021dcc7dd41798176315c2a8802d00fa04ec0a080790e5e1c0411587731fe202ca05dc097017315740238f92813b3dcc6028c09180e16d4328855b1d2d0156039807d012e015404e8001004a00b40158029017215b40bc8637017610a45398baf0472424462f81c19dbe3dda05dc13b028202ea0bcc097027605040bc80bb816608e47bd8bfa813b01f404b813b028202ec0e080ad0a4e02ac0e2822b04721dec04e8d8a838b105c0818178838302ec03e81c10e0201e40288052838301f404b84c3027612e425884bf02821dcc71c82d5038a0f9c20b80b3045608e40e042d59f2a025a0e2c07d146902ee04b807d0016011c02282d50176105c0e287730206313c0bc8bfb0c6e244a16ac045001601f426184b9096212fc11581c51c7207063c781c117fd0716029870100f1014e0a0813d00b2015c0298c17170e095c06740bb827602c204ec6f90f1d0156039807d027e04ec09e809d030602ec0e08c770ad218b40e28f4d0f521c1403c805100aa2f6c08b82d5187204b477a8bb2838b01f404b813f0282313c1d18047004602e40288ffc838301f48574179884e10a462940bb830601f404b813f027605040008025000600b4015802902f218b405c8f29017601bc01183a314e62ebc11c90910166317c21385410c56314a05cc4c3027612e425884bf02822ffc05c8c4e82f304ec0a08c5d0172) (ReplayFast.packedGroup 6 0x314e82282d0989f19f43704c05980a1b7a623c27f0ce219a43474c438d823c0230bc6170c3a14ea087c7e517c21ae41b881390e461f9451882cd016e1d6410d825e8213043c084802280e3033429a8c4300e20962166c37309e619ac16681569887097c12c858503a12b26272835b159130fe23484c4987313f45e04b798b5e0202488c38516f1243e4878911004530d63eb86c8966313cc1bc87230fca2cc2618c38720c530ae15a85630571309e33b848c98470e1416f4c1f89ae17041e541a9856e157c0d44c1b8e4e1c5c09a4c17803a03ba609c06d022d303e033807e981705b41bf8398981316a43594c079bc2377a602c6fb0fd5300e1c08398978b1c845e24c0187022c4a5a4c45916912ffe09b871e97fb161c3554bfb9bea0e4a1fdc4d507f52fde26a834107f7038c0a243a580ce01ac12c40b58d760fec05a85070b060e923efc7df07312dce7c18b7300fd2fb6795803d1ddd1a5628186d30dce184c34a4b398cee03e459c4091813e02425f4c1f503f207846cb4be583be33a25f0c5f320dd2f6e1a78de497af1664358428388ce1a0c33482828b7717342dd853a966b0de42798b3520dd2e2e1bc8b8a97a709fc16e4bcf8e462dba14cc34f09b60a625e3c12519b92f163f183ca978310342214bbf8982110a5ddc069022d2ede27e843897671c6c1d44b6196c233ba5d7c0ef05692e8e033807f001a033a0e9c5030736074c3694b9b89e20de4268810716690a9e1538338972f1d4c38c4b938fc21bec2f64b23869e2c8a5c8c7eb0e522dba5c5c22104b2381c05b85f3171628c2372d04320ee1b925c6c3cf0b25086610c821300d63ac25c5cdd920dd2e1e34583fa970711bc6d24b7f9d923e0a5bdc22116ab0e245aa4b798d22044c1704b7781f60b4a5b9c0671f192dbe2798e7096d701c47ac4b67815213947b04b659cd612125b0cce503ba342a5a7c27f034237a435f8b4e96bb0d9c17983928d37036c34d4b5986861b1a5abc66f0e012d563088e2896a3176c1f34b4f84fe37a41c186c10d1d2d360cb823e969316a42044b458bba08fa1d2c3a501ed2c4e3068b129683176472d4b3f8b5e1aca59dca370fd92ce63358b359bb2055a598c66b2056055a282c5050c222cc2218c4ab097610c2598c0cd1e3d2c6e1b68b1a965b41bc7188a30954b187c5524b25864a0ad2591c7d90e360d6426d862b07521b241969034963b1b04112833883430d640d08671056d2c6e3eb87e3059228da041c06701052abe3458aae954702a45514b198e36379258bc1a10ce20aea589c5030da5032632d87cc818703240614ad5832e16f432d83be958b1f6436440cb81963d42140c13f0502379a063c4db069e2b140a240c1818e0302564c0eb21192b167028dde88bf117c7a5454b8c9e152a55ece170b912ac607480eb0045030e0618022955f140c3734aa9865a0c7c15b40c18182008a141c2830cb1152e2a5874683530adc15c804903512a961c58e268dd71a2437545bb882616ea551c4e502a11a6e32d82bc8d2b1a6c34a4a7b84b629ec12f42299bfe08a419c4a7b80de074253ac4590c1a29ce2d4864894db0ce46ff82250a75292e4038e708c37186c29d42a38546090a34ac6950a75103e112840e948b0d9c6fb4a378dfa0e4a51ac35f015209024bac10709e2055a489c5c120d51a3e29d868503920b7a342c6850d1e14ea301c6030c1214ea483c27f1f3d10fe27e843e91fb088411e46058c0a182c29d48d183d64062463c3d11e1106e635c81b883130f540c448b187fe3ba20f3c56f03cd22be1a1909a914b0f84468429d868a0a7243ec5511c8121462b68fcc906b0f54770456b8ac215aa2b4c377209d02ee2b480ba903f15043d5407d8a9e01f2401c34720651f361ac903e8f7f018c7da47b580723ec23d9c0371f75017602e8f6e843f05f410f47a786961ba2335c4f30cd513461b984d08aef13dc2bb44c389ee130a1f3c35d07cd0ea61a783a88737140c1cd42d589ba0b523ccc06520351e4e26990508f1f0fb477e4747806e3dca3a2c1e31da518a603187928bfb18a42b982510b6617f229ac5050a6906362af818c82431584090472f809a3ea2384c35720f11c0627390888dff083481143fd87fa3db2378c6bb02760d8c36b85df0b9e1314233853a8ddb132c225850a8dd3136484e469389b20e4c6fa909c8d0f0944837466b86f21b72315c34f09b61c6c3ec8145207a377a2f6c4d301c60d3c0a245e983763ae2268c4ef09a115e627c83870dcd15de2068453087d15d626e84610a1d15ae1dd84e5211d0b2627987230fca055c16486dc8a6b0e2406681608a4f06fc3058e068a37044c7b844c389ba114c28744b989e203f40ab44b19cba1b7223ec38320510fee283838d0dcd0fe6734850a87cf19bc36743c78c1a02d21dfc35920620ada1d7c359061e065c818903e8753136c0a3439b8c321a1c371432f88b6191a16ac40d08a610ba14cc1470e421f8c364427988b6143a13bc04b2095095e2f28e5a83a7184c29d41a78d0e3c4a0cfc26d13f106360228239035906262b685431d7600b43d287a30ee639fc1d9814f8926225a091c043029e3c3477f412180960f0a05dc53f1ed5025e09f8141017501f614c819280f711442f840558846179a029c06d024100960128b4107f601f404b813f028201ec00285271d52)) (q (ReplayFast.packedGroup 6 0x51a566c18504791d7e26584c9159919fe3af867e9eef126c4f24f738b7a00927b8c447132938fe26584c913fd386e70d89588de738fc1dd86f30ac20aea7b7cf4d13c53d064d189b904ca27ba67ac4a91e81339e24d896697d32fa467a81e303ee339a67acbe919da077c67a4f6d9eda25627b4c1811ed13db649c87a712c93dae4d3897513610036006800b019d29b61ac8a6c9ed3060c1084f618e361e9a7acc55d07752f4e01f808280df01b40378bd29ea314240ba4f4d935a09944cb4f47899a2d62578c4cd09962bc27a2c5dd08aa2d9a7a0c4ad08713cee17988ae9ca31f6418b4e238e52056270dc31712dd380626684cb09922c226eec2fd05e625e2629c49b13e5300e19f834313411d5613289a08b9f09941348972867732ec781897484a70dd409c825285db0e6c28182ed0b9e3982176c71f1c460c6c37342d3826e039c70d8cba80e30b4c038811f0ea901c64e38a2100e20b4c6018c53130a2764176827d1bba0df40b1833b12d606bc5c54ddd93b209f44c282ed136606c419dc37302c60cec4b54c878ab617aa629c2d3130a26740c5834500e2058c4b58c0313b209f4169898505da2dbc392874d053603945064c0380e22c661aa8e3a8e870bb43a1407180e205b23a1c27d01c22c643a181db18352c6613e834701c22dbc63f829a8e870de419dc0fb18a501c61698985138e0bec1bf894f05a6261450e89c714420cec3aa830713b201c41b9827d043608843a1818b13391d5650e89b304d62612169cddd0a06271c61889d905a60bbc4b58c3113b2271c13e83810dce19dc1c08261190e2852169c503186227644e382ef02c6271c4a78503186227641698a1f06220d5c60142d3823e26cc28183810dce19dc1308a15068e0dbc13e80e101fe0b4c58c87549bbb0c446ee4de58ad238044894c5398a62dba129c7230ea61d640aa825305a1377679d8a21138e20b44188a1d13b20dcc13e833b12d6379450f835707320df44d98267133a05b427387010daa156c2e882ef01f62dbc3938b1f0eae283429d82d101ca167c0d78ddd1835379619d896b09e639441cc837d136615a43f487d90f26283219dc37f02c60e644a7833b06ae0d4c0708a1f133a3794702878c9e770c141ab835506a6271c50e8a1f129e267426d8c730f193b9e1b88ee69e73158c33a4f378b3e1ac2029cf2900a5304e7948c129e573f240d5855f0d9d3ca600e8017019d3c7e21b84009e37178433686ce9e2709f4643c371190d3c462558ec095470d7c5514c4f86e6313a6d5c3831b553b6e76d8f2a8f0f1e1c83286ce98370dcc27980fb1836055a786c69102313c2e1ab8e3a9e0b09f463b4f01867a0a7a556c33d067e2ab277fc38f02e53bf608985349df30d0c36447dd8fba3b5277ac68308ce120a777c6830d1a1732774c0e5053d3b9e393875716ed3b8612486f49dbf08741a286f496ef09f41778b769db7005c0794ed586920f2a299c5330bdd3b4e177829e9c770dec71d4b39840e1ac22f4c38303760de427985e916720b7a75cc6530ce9095e1b08256963f0d8458f4eb786c20ce275ac30905bd066e0cd82129d63094c3ac4ea9847616d4751c55f0bcd31de1a38c77197502d61c686bd027a37fc05a8e188ea30bbc16940b58ba202d23a5c71b1005128e1a381370e961d443ac86fb0946200a3a1c0e1068e04dc648829b09461d0a707ce0f100532461a380e11922200a74ac3531d293a6602180ec9d2b0e041014e9199521d9a32bc65708d20a2a746c2eb1959365e1be83531b2d187e1bc861e9d170a1c16f4e7d83760e0c5c54e7b83760e0c7034c5b86da316a736c27d1cd92de65bc82109cdb0bac84b42898d7e0a2419c4e69803a003c0564e5d803a02b2596c7230fca2cb272dc65f09a603948234c4f89de313a321c64b086e190a729ccbb1c0a1e4a724c34f1c91392e17c8bfb100539263f487ed191628da720c1810306084a71dc307073131de0738c769c6300ec0564e298a421882571c36706da2b8a711c1a70bbf138c2ef4e038426380c10b4e1d86fa080a2efc5df0cda11aa38fc4e31cb61b442e785df1f390c161bd830507311ba613e871f0dd11d0e3a78742955f0e1c5574c8b869e322a70dc7190e3a1d643a790689c2f08b43ac4c5d83763172701c03f210d379e0e382589bc308846fe823d008a37662ac81aa9b571c8c3f28b31065a2cb26cbc22119521fa43928b2c99df196c3564ce98aaa19d265fc4db100532ee1a384d501ce051265bc4db01ce4162658c71b0ece32b61b3839299530d3c26d871b0fb232a2596c379165925d61b8897499530ea470186c8994b0e4c32d8c06994308841c48070993b07cc6d54c99809a3eba648c71d0e9e0a6a645c71b0fb2379414a8dde990f041c27882d3208a055a63fc74f0e4d31ee1be839898ef383c14f4c738fc21bec4014bc5801e005c03f466589b60d3c5e283a88cc3011402182b48c372dbc78187a68b131a342c445138cca144c33046158c2a186a637c5b7088531ae15c8049056d319e00a800b015d0b261b982c90e31318e279837902ad28c61bc8a3097833b24040461f8726376c5b745078a0e033430f8bc08823089c050841098bf196c81d4b6589fa2d9262ec0cd18b909762f980b704b93176308825c834703ac0d182ba97fb16645fe4c5b96761b7a62bc22720d9) (ReplayFast.packedGroup 6 0x15ec3a081cf0f3634da0e7c06d0e82056c0f0812f1df6355c1608e2a832b1a946d286a11b62073c67b878f0ef61c1c0168195092236641df80591b4d0efe03c81d5077d124602b846b83c201e2213c1291ae50efe0948e2f1ae5073e0ca86a50d4236c46d2854d170615fc1df8da9084e349c20d83ad0ee21dd43bd8e7f0eba1be423584911b4e00cc20d890b1b5e12646cc8e2f00d6073c6f58d73048e34dc0318e8e893315ec74f44919b4e11ec6b98e2f1d423662235c1d5041a3f2c6c244278d4a06543508db11b4a00ec2138dad08d6361401c8ed70ee212641038490893336c42358d8500723b5c3b88fcf092336647bc8da688d7083404d44278d4a0efc6d481950d4236c46d2854d170618d420c83ad0eea1ddc3d887c9084e172428e8663051a11ac6c2820d1bb111ae35086a5170636c46d2854d032a0efc6d48419075a1dd43d88635084e172428b87711cfe1ed40ea81d71b3238bc6b987bf1b4d109e11582330dfe36121dfc1950d4a1a846d88da50a9a048c2bf83ff077e16c431f863d1b5a36bc23584271a4d11ae20f80330f5a1e82213c03b0106369c69b8f170f7a17f21dfc1950d421a945c18da503aa08342d58d850f6a08ac11982311b5a349c21385230e0202c20cac6a51b2105e66dd83d31b85048e2d38fed013b05e409184910aae154c2ac853d0d4a1a8404e8fef032a343c6728cf7007211bc14985131fc50656352855702463fbc67e409d813a34341f68dbe813b3fbc2e185c119ca343c67e846f013a00e47094179832a155c2ac817903d2361a0bcc17909220efc2e185c1032a048c35083d30a7a366c7428dca877f048c2ab85531b7e0f4c6e341959b3a048a0bcc1790fbe0efc4f64179824612443ef85530d4201f423584df04ea09c455b84991571048e24887df0b4e154c2ac85a50d4205e40ca8aed15061b541f3807d0d9e177c51e8ad315ce2ad457280e7031602642e28d450246347a0cac1790922169c2ab85530b4a1a841df8a8f00fa177c5448a6f032a2a1a1dfc275092106562e28dce82f312443ef85a70aae154c2ac85a50a7a1a9435083bf150228ac0bc8a79032a0bc4568417994561a8435285a50ab2154c2ab85a70fbe12441df8a81150a29f41758da51b5a36142e085c302f12a1624886a10d4a16942ac85530aae169c3ef83bf04ea2a02515c4910d421a942d285590aa6155c2d387df077e2a043458a8514562a4417b8b83160528ae35086a50b4a15642a985570b4e12443ef83bf15021a445158275151528ae35086a50b4a15642a985570b4e1f7c24883bf150219dc5158a8584ea29e2515ca2b04da09cc13a8a7714de0d7c6f04a2b86da13bc82982751c9228aa540cad315060bec5c18ae6877f14f41df8a8115ba2a0c14682f503292a06541869104fe2ba40d08ab50b86371c6c7847b1c5e35f20cacda51b5a36142e085c3007206521dfc27304ea0efc53744918fbe169c2d085a51602124454682fd15d5124658085a10b4e1f7c5408a8505fa2bcc2488af8950b16842d387df16022a043488a85093a2bca542c2f11d392a065428fe515421a441798a809fcb124454e408580d6021274ec2fd15012c066ce86a10d4a155c2d285a116022e0e5c18db09b3b1a942ab8d919b22369259dcb3b20a5366e2ab85591b1136461e98da68fbf154c2d086a11fc2364451186a10d4a16942ac85531d3a36443ef8fe1093a284255fcd9d07a6366a3efcfe10fbe09c455f4d918d421a942d285590aae169c74e8fe5010e3fac2378d0f1b2207bc6d84fe59fca16845074feb9fd633f2259c4b30a1d3fa64fc84471409373e7f48dce9fdb16940434f9f86a23e7c1cc4fe58d4a15642a98e9d1fca1a942d285590aa6155c2d38fec896313ac2584fed810e1f7c7f68ff09d0b00e423782931d093fc62e189949fd7361c0f78da49d0b3a141da444d889a27c26c7cdad1b1e07646cf4fe59b5a07a46c74e9d8b4e155c2a985a10ab2169435286a11d3a3f942618fea8fbf0d4c3ef4fed9fda3fbe09983ed1b493fb667e83d31a053fae2d285a71faa2612709ce1307693fa62378dbe9fcb3f945468a870b8236fc6d68d8f203e373a7f2c97f093a3f9454e85c11b7d3f961f68fe50b822a727f2c0871a193a7635085531fc2169c4c445139d3a144a775c4dd1dd6143a6c4cd8907a6361a7f0c3570d9d0a8e1ac832d05453c0e5ed8f0302ad3f7e4018f0309713ea63378fa89fbb0d5c5a04f1b8b3a1002713c3470289315e1c48e2695770d0455d407d86c23c6a01ac03500f90cce1a39094818b031462b4321866600942de832104811ce603287388de3139c3784fd789e6422a7cbc3d11f2d1c4e266871299e30d046784289827e0a2279dc3671e753f5624f849b15113f4615b879f05693f361a686c69f930d2c0a34fc196360c5a55dc34b15752b161a18ac499e32fec0a34be597ca364c0f08cf097cb07d45f24fbf896e10ea7ddce7113bd3ede27584ed12e13ed670283169f630dac25c4e8386d63a0a7b5cf6b12b53ebe27e84849f5b3c5415a4ac1893e2b02629c49b130116ee24f8c52844b14ec11285ba9f530d7436b44b18962142a7d0c4eb20a53e7e192831b056d3e7600f80aa9f33075c0f58cea959b06045664f9589ce1b5a7c9c36d03713e3625b84c108712aee1a78aba8d270d2c3494f7b8682))) (q (q (ReplayFast.packedGroup 6 0x7142c183ad1eaa0efc10483c90496207c2148437031a3dd45af44379eea3232214c5650d821aec156819719662db421485ee879308340ea805704923c241d6420980ae0efc1608b99192a2dc431b807900522f24155818d1ba2079c3d18e7f093211dc07f820917e10eb62a685830e8a2e246408c6d1d8a18dc5ee900100da015c1df807916b600a4047901d1769092e31981e684931534026852e841b07141058caa838b00040e28216841301b4069900e838b167c0e24103820632120e2c1810ab2082462686c10d7e153429d8c8506560cc463483d7041a0b7c0e285af11c20b1c61941c5985e075419a832b0b5616bc0e2825b197a093c45e420d98d20f5c35085af120211bc661420980022d0a0ffc3e300b23c220e2c6c10d7a188412381c48367107c1d8417b9cfe3d4a081cc6907ae2d0a030c12917a900060008061079e3fd464283d518d101860008061079e00fc73c4061841a07fc610820918822f8c162832b066a075401f8001079e31c419882dd0f223d7c12c8b8f049a12dc0b08a550e7e1e0c2bd80651eb90006106800118e20004106824903fe3de46104001849239fc3b6820903aa000408180611d422f72030c56f00c23a8461d410383fe00041248e7f17a215fc7a78c18800307fc2bf81d504921db400081030e8a05ec7ab8247036639fc0ea876d1db23d5c160817b048e1d1426086bf096e12bc35e84bd04961a7c2c187d11c85092e23b81b50fa22e220d9c2c1041206cc3e88b8083670754124876d1d4a1f445cc4103800207fc1248e7f07923062000c24b000207540ff8209049214743d287730eda153c03283ad0bbe06cc1278c790b061534628843702060b0c20b8f871d9631d45ad82391d9906ce0ea81b305821f422efc3350656096c2c1854d18a21dbc76b8bb50e6e31f22a7c1ff049608341248e7f066a0cac2a7825b00d200fc04085830a9a306402f8f1f16f9153e60c805f16fa153c3e7424b83fe08241248e7f0eda092c1d68c1900be2df21d6c74500ca2e22125c3ad03aa092c12385df00ca06cc1638c808bbf0cc419582df1832056c08d854f88ee3a02125c3310656092a1d6cc3b00ca3042161cc1d00ca31b2125c2df0fa109263d1820903fe08340ea851d188230846388f21041a07fc0ea82090f461474610877118e207141068ca718e207fc6108b0f041231040ea86c10d7e0c8c1958181049e09341258249193e2e3c2c184371d9e322416182030a9a3164200854f0a76157c2b18c9b075a328a2a7c6b50d7a23cc48483910db5153636086bf03020e8c2b2853a875b151c23784190759147619a832b0a9a14742a7824704b2168c60c8c150a86214421b8c1c8b470714642454f8afe153c61d8c11186e150c4288c3d086e3a4c5c0457f8ada15bc60c454f8d821af42a785830c42188c7688c688a9f153c66382c70526150c7678c508a9f30641da8c148a3b1b0435f81810746159429d85670b0614746088715184a165402786371839147628e87150b2a18dc2a78f2118ea013c636454f9ba2013c64a451d98921eac29f85950c6e14722a6ce5519811476622804f1879146628c8b8916fa168c5ca45199cfe1db43a28c291e2e3062288c5430a823182240c3570da110d61868c7a87830f0451185c714090f062e285c3140d0ed62a183d51d750a4e2b7859283b30f4420c8549079200041d841cf933e261c13789ea832b17dc0dc418f86ba137c82a417987021b9a05fc1d91e8500c605f803102f2063c1038abe831f00c42134179810600c40bc83cf031e06546db418f825604c46ba8f651ab905e63508083017e16ac01881d5079e15fc1f683d3031e05e46428d031906372c106854d08de362401c82931fc61cb439987350eda1edc3e48e3d0cc60ed428e85190c9a105c02e8d3908ca10dc21a84331b92093c2ff81b30db20b0434f84810a1a13120c7c08307a604ac6bb403180620f3c0918e870bbd00c63e080bf03aa0f3c04181230d420f040e78041041a013c0188d2d1a5234846958d230526153c119818f0e5a1db43c88e791a3900c609183cf039e01041fe8417009e02fc1068083078207542888d831b3e00c411881910e621c2c4008f5f1a6514460e783fd082e02fc106804103aa0f3c0418e790102019c31e85110256359a288c031046220042fe870d0a221cd4810463d825634c22fec05d10021c2c39e405382b6014a0e7c12301060f3c0e743c1879e081c0e7c3c10a2502fe04181cf017e012c02085128bbf177c1f083f31b85177e68483d91a05144e099813119b905e60bc8dc307ca36da05fc0bf084f065468183ed1b6d073e0918083017e073c0998d02879b04ac67041cf879e3cb40cac3d307c233f20bcc3d902f102fe1e780868107048c352857f032a073c1e783cd0b62144c2138cf71b4e0f646d4804f116218f46d68d991b5e3e9404180691a6e02fc6b9451380960104235cd57025e33da1e6c1cf032a1a941e68cf7084f0f846d343cd83aa08341038da71b0a36641ec80650af636a402787c11b5a349c0c8872d0eda017476c8d37086e36ba0e7c1950d4a048c0e78cf700820f320e7c6a5084e1a946d386a500b211ac0e78d9888d7065435286a11b6238bc2d785ab040236142a7802b11a2349c3e08f071b5236b431a89f8839f1a940e787851d410efe013846a839f) (ReplayFast.packedGroup 6 0xb401b800700ae015400086bb00a2158c081856d024e324c23a8a9f1526170477141279f0e382c09341039912328c20c8475152501460138549005a00dc0038057073a015400086c10d7e1aec35e818100a2040c6448419152e22244428a9907622a542df853b0ee2189c2b3876d193e1bbc74b85831842329c33c8efa82070144013800700ae000402c84190c622a52028c0270b7a001c3254027800e325c016800700aa000436086bf030201442b18471151222340134051805a001c02a800100a2162c200847115110146016800700ae0154000812d020611d4544888d0802014400086c10d7e1aec0c0809b0abe2d8c29d859b0bcd04b606d8001064612bc049841b02a22a4c0718a2c824f15b43188ed082070004659809b16d904064448102805b00b402cc007192d00ce01981b2805b00045e59007000e015c36086bb02021064016855900a2179c31c8f8c80a3156402a80010d821afc0c08cb300a214ec2c0857d184a3e8c657405188de2232016c41b083204b4028802d024e2d8c58a8059118e0ed2093c0010136311459b81271dee2f9a028c0010092001c2028051178a03ba028c41b0002012403f8051029620d45b1412d8002401c00380550d7601e4155855f196606940c6840482032f2c00380570002222402a8a8700921b0435f818100c210142ac810280c3130425b810100fd009e78d853a800f0154000812d038215b4003900700c239dc12287a31cfe3d3c5d08027179238bc7508ba8804f15b40134061800e00048038bb100c204945ec4061800e00048038bb11f7204bc5934007838215b4096806100aa144400385930f4639fc7a78bd902f607440a78b2682f70154000817b1511001e0e0812d031215b402a800708de2cf40e88e7717de1e8c73f8f4e800f070409680550ada001c41a41c1825a018402a8001096e12f462c81c1194611bc544840703a212145f1847b153507060308c59025a015400086bf0d76158c8038bbd0cea11c41568a89080e00fc0e0412d80c232ac09681f9168504b60308001007e04b48038089038207fc0fb8bac83ff04b40448131189907066208f8302562f8a096c061025a07040ff81d117c507fe0958c40838307045de81d1024a2f8a0e0c001031904b60e081ff040201542b68f4f0efe1dcc000818d025908060f1812b182107fe0e0803f000207fc7c18bd103ca2f520ffc03f00aa00040e281d117a201940c68ba10b2e1dba0e8c03f00023e0a0e2cf8317b10706035803f000201fa0d2ca8f1512197c53c418d807e0aac76d417b9f72101a096ccc318d2079c5e5407980923f9a030c07900c2156436086bf0302167429d84b7097a19dc24184791055018603c812d0ab2000436086bf0302167429d80dd002637640bd86a500c238bc3fe818d03c23042030c061031b07d43fe417b82f607441818133189105ee61781e10ff901e6096818d0002156403c80550d820cd435f832b03020694441853b0b02096c0bd8c32834b06942c081ab83c230ca0d2c55900aa1b0435f818112090636000855900f233020bdc24f14ed04b60008b4307fe2f4c25b80010ab201e45df41038b3a14ea03cc57d2021015602a83cf1fea040a02bc001098212bc216809b085501561e7802d8002021a014c001066a0c8c0d281ab0abe0902000c0011909009e23c8e80800300045a18029004e08046554029804e075436086bf0ada0f8c01483a30aca3a5c0ff86c10d763b942ca86230c6e39546478055195d00a61f18059004e07f40ea8029186e0ed4016889a805301640ea883500523184096812717621cdc5ec40538d7e1af42c382db0d3d00a60ea83e30ada01640e040278002075410680571642009c60a81891831009e02b8c19009a000402b8b21038a083410581d500b2009c2048c1d0c6e1e02013c05703aa0714106800116420f8c2a68567066a0cac03c802700522d4c5d48425024230b42a087bb0f4639fc44b8ebd1e9e11dc6178bd10b060b6412d80530a3101e602b81d5041a000459083e300b215344528079185e1c142c187a91caa30a202bc20d0002015c59583df00ae0004106818d0f462cac032817a83cf0f543a3418d80ae00040c68b270aca08342b781d50d821aec0f38ee50b2a2cdc31186370bce108c59741e780ae00040c68b27041a15bc0ea83cf03ce163c29f8b370e060fc459741e78c6e18cc5978703166d06360008057041a07541da8b2a80af08340c681e707c6015c24541e7831a1db43d1873f0e0a08342b781c503aa1afc35d8209049215940f383ad0791092610482490a220efa104c209049214441fb82928413092c10483ac849715bc1258b8d0e05092e7fa83cf049631d21e4cc6d07ea40521dfc3bf07ea0fbc62a43bf8ade16441df863718a90efe02b802d00f1063610683f703190eb62a08c7c831b0714124820d031a0eb41df818d0f463de462843bf841a06341d687a90e0a00b424843ad8a22075414942498d7e1aec1568f388413159435f86bb03cf0ab433a418d80ae08342b781c503aa3b641248209191e18dc0c682ad055632e45e18541005216443dc8490831b015c76c8745172a15bc7ab8c7920020efc5b4818d195e079c3d18e7f093203fc5f5806d00ae06340478caf1c8e079c06987a917861c1401480788413092410687450a9a07542b780571eae)) (q (ReplayFast.packedGroup 6 0x46068c4d03d2014c663847916722a2a0c8cc4d02562fca05fc01303061b0435f83df07a632ac63485810aae14ea027c001181a31340f4819117e632147c580bf0e7638e40274191989a113439f87830e7638e40008c0d03d23214750804f800230341ec83df07a6325c6558c690f82013c5ba8191196900c62c186bf0d7a1a7c23b81b507be00c4655444d800230340f48c850af63bec3cc805d0582091c3e88b9c888307540008c0d03d6075c5a1808518650a0617c824a8283004c120823d011e38ca037c0130706088413f8de9050205041908661004601bc6f3431f865a0c7c15a40978026025c0024437801e3b1a215c49b158d004e009849b1049074619e81d087f30e4c26583f8885311fc66342498d220922213c4f90dc510961a0805e87eb0dec1fa442389d615a20cac377032910161be8e06877f2d841df81f91b190fd617f8fda87df0de425c41fb8622415a0f8c1fb03e233921f1c5a90d610f561ab820287933e646c543bf83d6075c0f68cec8027004c41843b59b02078467143b38622302a1d8c4450a1506361a8818c875b08cc69041b986e606e21d1ccfd1a060f54685439d86ba41520a3c34b046a051a161c001066a0c8c11e42ab8686244a125cfb11bb6229a124c309210109161a88778841b3fa4225844c84173d843cb4209871e3d42100c38d04c107fe2d6808083ef0bd40c5827d1921079e592839883cb176436a41e386c2176c36741d986362c4a0e8c2f90725071607981508383176c83a41b38bb623f20d5c5db0da906961b18150831b0bfc7cd41899bea05120bdc34316b905be13f82ff025b0dec16e40598b52192a009c01308ae0e8c20180590259053e26f84f90a1d04b61d18013024f115c200401380262062081c6750d65040613e8cb6817b13d4242401b86fa3a22009c013079e006c04080bc81bb0f841fb83ed1b6902f61d1842681772e4c455405780ae2f6a04dcfb50f4d02561a884348113196c063406184fa1d4202fc36d0725016600d80130b5e01fa02bce051155015632d80db018d0146290852b0bd500fe60b8f14806f0d342e184cd0d9100ce2da8e290bcd00a670c86d509be05ba013c0390765000e26f8480800312f425b86bf0d82000402a800307461cbc2b2854d004e00fc01b8c3d1fea1f4c0148c8903ee014474b858718da323c22f8c95090618b40194051983a07dc63682c31e421f5464a8583191d00de013803f0002000c64c828d0a9a15943978055055a01e46498bb90fa611cc55180291912150401b8c8f0c5a3d2c17483230d760c341818a9d1616291c5798ae104d20d3c6568e91159d00de2c2858318da0b0c01b8c94805300fc0148002809b1a34241403f800601342b28e44805b0d3c6fb88aa804f00b401340378c9e3bcc3e28662805b11140018001009a0182014c02d0a99009e22280030a9a009c014403388f22a82013c57d004d00a62048ff50005009e2228f8c800f189c78e4003990a01540008007004e00dc0018051191215b42a18059192600a4646805f00662d7c75f803f05562ee40f387730f4a18cc2c6403f83ee30f2019c00700ae009c01b800300a2322402c8c930052017c64685430ada015400084c1096e00cc3b987a5007e40b41558c3d03ca307405d8095191d00fe2a180330ee61e9420f8c930d762ee423a8ac31612170c2c6402980aa000404d855f03f207dc0f18b2f187a307401f877d00f200a464a81031771017e1158037000e000c0288c890a860154646805f191e16cc312808916be107c55e80328113000c00380511912009c000804503f2078c5978c1d00d601fa02fc003000e3234013803700a232242a1856d00aa00040fc81f703c618cc5978c3d183a1df42c28c9520122f7c2c68edd0c5101660fc81f7165e022461e4051800e3e3400180070ab2009c00086c10d7e06042be853b00261b0435f857d01ba130425b843b1bd630740f0807f165d000e01b8027000e015c02a80010d82130435f84b70d7a060408080510ab215f406e853b00263f0c02f80030c4210ec6f580cd00b230940f0807f166d016619586bd0832245c5c5886c80070cd419186230482016420c8003173a37ac0d58f251685016602c8deb184a07847928b3680bf1b0435d86390bcd014601b800100a2106420d81891936026c5b14051800e015c02a800100be049c0c48c9b00b218d457e80510809017e0808007000204b402f809b16c6053c0bd8b4680bf188c0808037004e015400081891936000c5c78deb184207840288b328007152402f844f1f2e1e2c3c4800308821dcc73f870f03b202f428b82630b9106260808007098212dc21d817b804e00046f5817b03f20144590417b83c6009a0a7c4c1096e29c2096c0370c460154655856d0a8623fa093c6c10d763a8a081c28d0a9500de01b8101800e3e3201bc101000200dc62c85590d7e1b042be8deb182a037401381e11f4e2c9a080c00700b313047df4037800e315401380550ada01645c280370f061ea402a81f703f218dc61b8b27011214442c640598ada001c62a802700aa00040fb81f903c618dc61b8b27182a00fc03380891cbe1444632858d0f4639fc31481c480a3019c7d3403780be3d4a013c02718d100b62be8f8c804f001c02b805500021b0435f8181004e00b42ac805908320404543402d804e) (ReplayFast.packedGroup 6 0x1aec5fc88db09b600b467885bd012608dc121889882bb159414b854f0ace233c42482c500420044076838d11ba1ae41c488b706ce0d0409b818302ba057c46a80e317ee352c69f8d2f0e320b2c75845658a9e0a5c42482c5004200440768019022e219c07d85651a7d159e2a7829710920b14010801101da0a440c28019030e159c19c837f022e219c07d8d728acf15945d64297858a0084008854f01da0a442b3856d109e0a5c6268dfe852f09f40c18019004206041b2837f06fa0e0408b883f108a217409c80fb16de1ae469f8d691ac61c9414b8ee08adb159c16280210022153c07682910306061400c8187189a0ce42b6885d071a0e2c08b883f108a03ec6b481b1108209b472085ab10b115b619e861f107e060c1c4815f108a214c0728d4b049a34ba2b3c0e1004200442a780ed058a355a2a8c3471c950b763f186fd03a10b16010854f052200641628117058e0dfc6ff855105de0b722a8c021002203b45e542c785de0bcc46742c5804200442a780ed0522060c0c281870aa20b1419c836505de0bcc467837d06fe0e0445b886711ba03ec2798b6f1a7a1ca416387eb049e1b82162cba9058a2e822a8c2ef0a9e0b762b288488523004400c8021027a04ec2a780ed05ba045c2a8829110ce212407d8b9f0acb038c46a42918042006409e82dd022e312c0c181810aca0a445e682c517e915965d382c5173d15460108019027a0b7408b80110276153c076884b119a03845d5812b173d0b76194813d03060064010818705b9153e0088021030e06045d7454d82761aec1b18dfe85bb0b7416fcf0d05bd146634c85188a970bac7824549837639321e0c3c1132e267c2e089a085af097c16b82588a8b0df42a1c3510731150641f8b8b10b9005600a800b015901ee27e807a8a7f201c0ab453d8bca28d229dc71b17ed14be5b2843d01f217cc59a40f781ee1b9a295c6890cce124428c451d86da07420bcc4f902f106261a081890849146627f86e28a2f0db4288c33d09b6392a260c4e70daa1c0423f8c86896f115c79e44af89f2137c37380f70da512665fd83fa892318643098190891739ac76044818a560c0c13f852d0a42081223fc361163e01f470c85d1032103de2c18e190b6a03da23cc68b0af111d62be8eec88df16a4354446d8b561922226c4f30899117e38c87d705a9113e1dc80a508590b561d488ab012616f416a444d86f21c8c3f28a310dbe02dc2f985768883011c05c83c30ac21b5a009c01314d9089600982248853004c55842ed80260bb2084c01302110f160098eee877b004c38f43358026311a198c0130c2d0cae009861485cb004c30141d38026074a170c0130d29032e00980ca8187004c06140c180260302114c01304510b6e0098b4e834f004c0d342d78026211a149c0130b990816009868e83e7004c37841ed802618120f4c0130d09079e009909283bb004c84c41b7802619ca0dac0131d4d064e00986ca81ef004c07b4191802614ea011c013004502fe1a881e6814f13fc34486e2813b0c0c726408580820ef2031cf9105c2072a029c04b1ccd013e179861e806b39443b3403189b633c2015c1d703d62c82013c001181a013c64280311956009c2208bcb006a31a42a883d30f661dc473f8053186600ac24c4053809e32140188cab004e11045e58001181a00d4634855107a61ecc3b88e7f00c62d0c2388e5700a61df45f9842915fd018e1748ebd0106331a01ac013190a00c4655802703aa013c2ab86a5198e11045e58001181a1b0435f84b7097a120c23c8035120614ec2c08c3303b62d0c02082e5024a2fca01ac0311956155c64283e11d0e2d0a013c0311956321402784b7097a009c352802b090600d41f083d3168631a4107804105c900d65f98cc706560cc41f080bf168630cc173820f059e29fa013c03119563214027802700571a9423c8cc6804f00c46558c85009e00d40138cc10ae600ac3c2874100a63ef46194053896e12f472b8484805712640da8c3300c6395c5f94027802600d40188cab190a013c0008c0d0d821afc25b86bb097a15f40158881151e1a9c29d8cc30a7a155c63480a71796009c3bf84991866395c042809d0919009e01c87731c72009c32f8192805700040158c0c806b00c46558c85009e00046068a8b005708141078c331686126401587850e0e1242018cc85000230342a283df0062331c23c8053078900c60278001181a00c40ee81f318661df45a1403180623304642804f07be15b40008c0d0a8a1a8c2c98cc30f4a1e8c71c8e7f006a3d3c78b8bcb17e62e7406982d900da1ce408e8c3308ee1df444b8b42806332141ef856d009e000460686bf0d7a00c4619858503220b5c3be86a30d3e2d0c661847703e6225c76e87ba8323004c35f86c1190a00c46198e9707be162c02782e9096e1aec25e8cc7090611e458286a90ce2196c2b08ad915fe31a42368471208e2f2c13e844115be0c24545403187be0004606854503ba01940188cc70f563b74779403180ca000460681dd07be15b42a28293036e1e8c1608e7f0061014e00081ed1819013e626804f02662d0a027c04f1866004c0c18001181a31340f4832306560e6436083350d7e12dc25e8c85017e064402984830b0e38bc16d853b040e1acc2ad8561195632d411e8c69046621f455982eb1569014e64280bf0322))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc54464411d80560474174854f06b2001417e87f885bf061c0c08237856e015415a411d805614c429c811d0d3e0c0c2a7835905c606043f8802b106e05de1b6834109b6126208ec02b046e0c3c010801905be04743f88183030215dc1ac858511da24a449b88910cfa03fc0bb4585805620ec29dc36d0a7515fe07189228aef00ac16f87f1104e0b8c1b6834107261d943f284d1101514ee1a081870302136c128869b031108de01582df0fe20d040c0854f06b208dc49488e91256136c1b3849984a2317c0c44237846e0b8e45a826f000a224a11bc36d068206041c987650ece1f9438d84d111da227401683a9046e361216fc18306060b7c171431589f241ea16ec7650e461f940d2428f86862914363425d85ba0c5472d4251980e0e4a127c13d049d075e1a08498834b28c412e906e800b0a3c0d282e90156001440781d7055209443f8816b049e20ec21287670a762082128c1a503ae0c0440587ff0156203c147865b04a220dc0bd87650ece1c8c3ec8fcd0942133473885770fe9094605581a503ae0a3c15482af0022007c12841d78056075a2bbc16510590eb61c28183030e044c37b432386d60d9c434429d914e1d9c38d87d917ee22a41b5869317ee243416a8920851f0694187802b06120ba40558809101605d413e8701106e396c410425189ce05440578b4101e9093e35e838d1bfd08b61c580df8306061406f41a59ed239040558011003202042d680f482bb139c0d240f5901e1ffc13988328167227c179889c815702cc18680f501560c6c1bd815d02d2075e410849b105905de6b281d71ad503d6055837b101502ce055837f0fea02cc0558381107502ce05980ab06fa03d40bb87ff04c61fe20bbc3110ad903d644a837b06fa22e445b86b9027203ec07a81498e4a318a07ac37b06fa22e4177827d068a0d943a6829d0de902ce055837d06f60e041bf8365016603d4459893711b621d44768323119103d607a80ab06fa0dec1c083650d6e052409c84ed02ee237445a88ef11960d2410e827d0dea1c947384177829202ac1be8177116e0dec1be88b906fe0064010811701f60bbc1ca8d7282ef03d40a484ed01560dec1bf836502ee0064010822d0dba41bc32785710bf2202432e8117049e1fbc28f84950cfd093e0c1824f01f635b211ac251049e34ca116c14901560dec5c8880a829302ac1bf88670cbe21ba07ac02b01560df41bd838106fe0d94456893110e623ac462832311b102ce32d87010022007c055831b0da2138c05984c7004203d41be837b07020dfc1b28235045a237447788771196245442e8923068a09f409c821d02920264073871916961d62116c021002203d41478867119a234c4248099045a3f22147c6b9068a0a3c435886f10d2219441f814904fa08745ff428f868a1ae409c828f10a6230c472890d043a1ba2147c139068a1ae40c083ad1172238c425821d029202640738719051e34421d6c139068a1ae40c0827d0646211445f8cbb01ce026438c8e171a210c8e13e81390d723b7c3928b6e846b02ac1bd838106fe22d444c8863113a22a44218cbb045b2f3c38c40ab81560c8c188822d046621e2116c0ab075a00ac1918311060e08b4119c183030208d2116c6b50d761af40c0887b1122224c447887f0692133413e83731622303411682330eb230d2191c0ab06460e621d6c0ab06461de211acc3303ae3032055c185030e02ac1ab8576815715fc05588b306aa210c1a888991ca622a2055c57f06aa02ac2c28181046a0eb22c2c0111f3915fe0c281870aef001419c40ab804a37fc1aa83510fe220dc40484db18e622aa002c0110032007c09d80ab000915960c2818706a62b347b98338876b17941b08acc872f0c4459f412d860e04b216fc183003200840c3811918460472096c183003200840c3837b05be04b2163c14302d503b60a9816a805720240108011058e05a407682cb00320ed4174839506220e5c183807f0fe2038401588911116040443f402b830606140c3818121660ce40158ba4876b008400880ed003215b403f857710a621042b283b48aef004400c856d00fe03843fc83b58306060417d83b503ae352a2b6c183002200640c08b791c81159e26d8fde859f118c539412d8306061c09642c7858e2082044c0e1011109e627b8278858f0b2c29481830022008429c81870cea03cc2b682cf02d615dc1638385170e0b9c41b84d30ace212446b88dd17ee13bc38c81890fca0ba483f90528acf197c2b387f0858f0b2c2b682cf02d615dc2bf85850686197c42488cd17ee0b1c6584585859620da2bfc57f11b6216c2a588ec8aff15fc06388488aff15fc063884a8aff0be42bcc27d1cb515de467884f11f2124c47b82e711be0b1c08042e78306061c1c281130d220b9a167c56d0022008407985290a720b2c33a816510120b3c407456f861216bc35742cf906e197c2b782cf10ee15ce1b682dc859f060c6a78019004211e408b88691a8203fc16788710d1235822b7c36b05bb0b743c9456d81ca20222b3c1831a9e06046a382f91aaa0c240eb88910a2e224a2b2c0e301ca212222ec45d0aca357c1f48d588acb0f5c1ee8d5a88bb336466b83d119b50b2e26f8821093a12dc40a42c588ba143a14bc36104750a4607c8c6282bb0a440c281810a9e0b1414b88490ace233c1b3815d1bfe) (ReplayFast.packedGroup 6 0xcb417485e886571c8c3f282a88647065c10c42ed90062e5c03042e788a6374a021c34f0e2500fe021803e85cb114c2f842e385c603840728a4285c728e40718ad685c316d4637401f8ab616dc0554005800a007a16fc00509210b76002847e85b7001426042d7800a14aa169c005095d0b2e002848080df00140374141800a0502067c005019d0b0e0028428852700141764109800a0422140c0050789093e00283bc81df0014077424d800a0cc211ac005065508ce00282e483a700140e94021800a0082065c0050195030e00280c28183001406040b3800a02ca0d3c005034d07ce002829281eb001407a41ed800a07ca0f4c00503d9079e00281e883bb00140f341b7800a07720c9c005036d06460028192815700140c84023800a008a008cf0f0da100160558005002209bc40740058ff208cc00240ab815608ce1158010845b03ec0d8c1b11ad9089627a8574840b03e461341d98686013a05ac9e913b202d44e3408b89c61b5a02dc6490b6a192a004c05b011600220d9c7e70fa212120c3ce3704f106161b18f9483070e0c196828705ad03be18180ee830313942274177867a0a020afc03d1f0504b61a98c7a823b174c20740f786960b4a07ac383040903be1c18334819f0b9411240b5867a39b2059c30305b502061b88b7680570d8405a4021870e0b8200fc4ff06ae0e0407b8e6480330e0413040118ffe14dc2988183030a061c010801106a62b342de8025005600642ed80df0c42201406782351a7609346d0401986a62b3400c801f0102058c096408182d2058c402880b106e1fd42de80fb06de20b426684ed02ae1c9440487d906921b2200fc353030a060411d80190152061c0c0801f061a3eb2015c185030e1af41c08338803320dc0c2818106a608ec0498acd0b7a0a643f840118ffe06140c08011159a37541b0835f023a03bc47c81b3109d004601087ff101e02cc1b280f50b7a176c2ee88050306004400c818104d220dc40e87f90686135c364802b0fc61bf41c982e901020842059c0b301eb2014136883281bf1aec75b40b38b7a176c2ee881d004a06140c380df06720d7c05940df8d7a009c0bb8805005709a441b87f90686135c2d686c91c821f8c1748a36804300843ff8185030200ac0a180df01ea23e40af87210fc622ac2de8dd5119e06ce72988f482bf136c0c281810752200c0498df1119d03d6123815f004e0f3c0c182330b4630ca06fc6bb02be03d2015c7ff00561aec0af824e80571ffc0c18185030200ac1be840502be0d4c00d86bd058608ec29b85290306184406685e701521502015c80f00431ffc0c28181071e037c17483910366093c3f8835f159a08ec2de80a9106e00843eb85370a52179c11682e905fa0bcc2b6889310fe36ac01588608367037c174838f028603d40d981d9106d06ce1c782f9023903d60c080f481bf0e3c0c080df02860b2c07ac361036603d2165c0df02860e3c059c0b302e9037e1c785370a5206140c0824f0fe20d7c566823b0152179c06f85370a520e3c12787f106be2b340c28181047602a42f3822d0b7a0e0c1c482dd05960d0c41b42dd90ea21ac434817b09ae2b143b3424f8fe215341c4824e8597060c45382bb0ece245449b87d909ae3be2015c18516a9008600880190042061c0c0801f0d8a3be432d84cd09ae0adc015890e85770b7445342a98d0e28c214ec4d919e10a5e175827d1e01057e1be8564819f006400f815f019d093e165817282ef0db41b488ca81eb004400f817701ea0ed40564177830a06040bb829701e905de0c2818106ae08ec055411d919e03be3f8834101de133c08e892111b6123c49482df1c95047608e849b11a9047672984cf0aa20dac1b3886f11ca1254173891881df02cc3f8892f11b2394c48e40b3906e1fc401580ef0a9e0d6418d828d01660604130811d116a05dc17e8005049d04763f880b301de00ac2a7835901360e3c27a826f01ea00142ba888681df0a7433b80b30fe20aec015830305d2004401080ef023a196c15480c70a760c8c2bf429d853a02cc3f882e305750c8e00c80210402045c24442e380560ba41a08011004203bc08e865b055209446628cc706ca37fa08ec02b030e060415e831b04c200ac187811c85bf0dac1b6836710ea24dc1d688ec85770ba43f8834100560c0c4768367072615243f8429d85d202cc3f8802b061e1a24351829d023b136c17484f50682004401082bb0aea03bc08e82df06da06241288473121a026c45442df922a026c45a42bb857624d413a889285770ba41b6853b084a075c1ac87670fb2247c3c688a8853b248426a80e303ae06241b389370d3a23b2127c87b10f207661ac82de823b061c0c08f3e8167093c08e84f90fe200440108187030200ac17181d90a721b9c05982e90d4603bc15e8359068215dc139829d10c502ce3f8811d09f230c4171824f03b200ac2a7835906460d041c780110042060407782bb0cb615dc13980b304a115de4938493123d14e618d802b09f230c4191854f05d20d040088021030e06040778ca50579076608e81d90056004401081870302153c07782bd0d463882171c11d078e04741c68539071e00ac35e85290a62061c09e801301e9093e015838f023a0b8c1ac824f02d50b8e08e82e3116515263b3871b17ee248224cc3010a910b8e13982651266)) (q (ReplayFast.packedGroup 6 0xd0c13483931df22d644c182e915a9043e50d808d13623d14500832b0f2a13cc1868169142a142c222844713ea0f8c2d4864b1d5a19242c181f2820b0d6404689b114360cac3eb871907522f6c4558ddf0126036c2de865b04822d341968983057209a418689e6811b286c04681711336041450b827304e2279c2b28982820b043c4e2817113360d14082822f13ce09bc4c1825b13ae0bac15d81bf036d08be4e2899b06c6054c2b289830f0e062c78589d7023603ec6b34171821e271408281ab142e0b2429e84f8821f2d5c082408d94362864046899b02e2041411789e704de260c1a6810f04b713cc1bc830904b617a42f9832d0dbe11f4127c7eb016e1ca4518422f86aa271471d8c7b13ae0ba413e8e5b141505c604a89e704de05c44c141a584fe0c042f44171812a279c1a6830f08e6043a046ca19143604140b889c50692069450b824f13ce08bc04682eb13ad093e110837d165a1f5c4898a010a8a05a42668a14834b286450d8171138a0d2408281a513ce043c117c22106f20e0c73e8b2d13061d9417b8392834b150427c4171812a279c1a18105027602cc087c04f13ad04164a6843513ce0d041178a1902e2271412f899b04de04144c18a010a761c8c3f281a5037e06ec4eb810f0636093a164c9e7011a09d417589831cfa275a12fc22f143205c44e2843513ce253412b8a0109b2282c0738cbb03121c6417482eb04bd05c61178a19086a054c0b8410586f21a4c3d38099020a0ba438c825f9b56275a0b8c18f02e108be4a6843513ce0d042798379045e266c11082c9138a392436f85f304be32a4645831b084a2cb43b2425f86f21c943b38a31072602dc175825f0706275a117c94d086a279c1a083790d7204e4137814713061c8c3f281a50376275c58d82cd115608bc3ac42c9868213cc1bc8359059232a44c187e90e4a1d9c36e8c63072619dc07c82e905e23f1c4eb4435929a153450c8435129a27142b2898306ae38ec3a189d68acb0df41ea4435929a153450c83570869153e29b8a148a9b0df41a78d971336051c08789d7060e36aa0a3c4db0e321f5c0a388aa8a93142478c453d86fa13cc110853d165a28043ca86ec8a8b0df41108a35165a16f461a4541899a0d241be84f304422cb43ca87d70a161b2422285bd0c22191a29dc7190a7332ec505420b84161bb229bc1531f0914c626a8a0a85930d641108e7d032e37cc4eb88fd012616f414c8a190bca280408289e7048f0c2c2a2410589b20de414e82c91ef50236123836b04ea09cc4c1899b1cfa08844eb808d138a065c6f98093020a0d6447e894d0b7a0a740168a010bca2862082c2731336088413a8983048e39f44eb808d138a37cc27980a91402013c73883430e4628643ca85310dda2852046c4f30d720dac09c833d04fa316c453853f0bea1d9408287230eb202345184531a072285c13689b104ea260c73e89d7009e0cf410fc18f13890236046821e83630d7c0d88a19035614ae1cf8a17039b09b44d841b182a614ac4e2847913ae046c07d82f31ae60c3c4c1811f073626c40e681b08a570d0c35b836b02a611e44eb82eb04fa229c3b287230ea603ec168815504a606bc05b90831ed514a60b2894c89f305a450a44e98e4a1fa43358c630cee03e41fa44e382ce2852260c34116b912be2ab82de843f087c38844a78ac20eea248c69107e9123e3468683015512061a0810709e214fa21fc40d08a22eda0d9c1b3091e20ba1d6c50102761144206807b098a060423480c284bb0be412e43a78b5e0c4a16bc50103ba0582149cded052d061622280d5896a10fa057c6df0dba17cc33b83ac814b0d8c0c2856b09020572050c0a1014a008a00ec50309ce1aec09d82930e021b541cd82dd0cce19b400f82d7098a0e9c00e800f01aa02bc0ae448f8936208a1dbcef508020edc119418580961e7c8258184890302e40c240d988d2042c07480d888ff181c053444186c6139c220815d009604841e1855d030911ce13f85e888bf113422f444f89be09e2172c4f7019a0b92214c4f90c1a116c67a850e881f13642a841b38366208c24e8816873f0e2c16941b388ae06cc3fb839f09f620e41e2c4df0a1d0e8613f8910873f208c0d987f702ca1fcc26d8137078a103c41e836d0d6e0e841cf80e317ee075c063871905fa0bcc32d875b0ff620342b7869109de20a2207c1b30fee0e34411849304c220a21e2c81102ce06cc3fb43bd882a1004204804103b90e1e1b182d2836706cc26f84b68367115c0d983871072103c41486b702720e841cf84f101fa124c492885509b61d6c1de871906e211e41e2440f8d6e13840b4850f09d213e4492892d11f6134c07e836b07790e1e0d988390d6e04e41d0839f09e60e1c07e891b09a61d6c38c85ed10ae138425b438789e60de441c86b7070e0ef20d9c8390d6e13d428784ab098e3ebc07c81b306f213cc1de41b3836613d428787e7016e12ac7d780f91d82138441c892510be17b4348871911e21c8c1b88154836713d40d943c5909a17b447343bd82720e841cf84a70e56055a1dac52f016e056459487290cee1fac5f08457075b3c9c5db43918686229a1c3c4c7096d0d2e3448ec08367115c25b811f1ce612ac0d942c589ba0b1219ac5c111550cc61a88e9a863b088418e8285047a37f4022802284b70e0c0dd825b0576) (ReplayFast.packedGroup 6 0x24628480c3012109de27280a9081a09da061c20102e5024621680c301223ddc1d08f88874f139c34682dc874311042478e3f06da13ac1d087650ed61f943b183b1015d0e860d5836d07420e9c22585311f25123e2738fa90cde0a0c2f085d10b760bc4247859d0d5e101c244830f09c63e0a298c5f303560db41d085f718ae13261b681d113490e9e0e889c0874307444e4432d82f6277a048c0910b750bde18183a0823b259c3c9895c8123142421681730a5602447bb836d075e04741a182f70ece1f647a3865b0d520e9c35642f787260ba435885af1bb904760488f7706da13ac1d78343018638041af86770dba1fa43f687d90dfa3be47a383930b7a196c1748b3f0d6604746f082f681230ebc7bb80c31c02132428d832d012113262988691099114c61d78f7701863804264832d86da13ac33b832d0db90ebe24d8a10865b1fb437e87e90fb20db41a18ef91e8e0e4c2de865b075e377217bc2f706590246244809f06be024478881508a57044c79844c982b61222246c4ab1f8910b624d8a128773178c2e980aa8187030c15ac07b0b750abe24d8a0e845b13342648a108187030c2dd411d931625dc28e897a81871424061817281e73764074cc99080d030e27280c300020eb2061c5090186056c0b940c3818614240b98501154602a4272835f027608b407480f308d2047424687cb20be10fa074c0a909ca0ee470f40c3954614240b98ac901d2030a153c66f1bf109de2168277085d077615e86a30569042e35482af0d6103ae00082a6812303ac048409f813e0772048c111021602420e2c4ab08d20712294c59d0b4a02aa28fc47305b913e624f849b160513a66b9812919ed0e8e233848681bb03741d1411d8b7204720eec0a303b9138e0518483807a0572239c68d091111b6233865888c70cf4746431d813e0c7221ac4fd1f5e3b0c241424f849e02ba20ac60f0dd5102e1778578836b1164057409183ba06d4048432d934a09a44bb40178e0206dc353860b0c91002e00b800b01e5069e03e81a68657199c119431d8146008a11ac68104690bc62f085d101550b56090840a85a713342858e15062d0b362d586aa8593151c33187c9059106ce35f8e4e801306cc00442c98366147a111c1b30ddd0426111810885770d4c71d426389a6197c76a425f88c6016212dc37101f608de0718f02845f0bcc62d406186de0182116c0a91689024620a8090843f0dfc12241d385e6292a082c2ff020907362ee8e6e8383065c6f9814b017d06c60f9831c82e3139c0e041498b560c8c358408d8a06023209ccee71ce1033e03e808d8dce1a040e9402b805604e404680cf1361023650b802b0292279c0468969154a08b2067c14913ce00ac09c825a805702344b4802b143613ac50a80cf143205944a6814913ce0db42508551043d033e50d80cf129a05244f3836d039a0ba40a489e70362266c28b82fd05e627144c189d701db0d640cb827f046d033e0158a1b09d62854046816512d100ae04689691eb6285406784df02ce279c0768a1b0056266c0b8808d12d23d6c50a80cf02ce279c0768a1b071a0b4c1ae89c505f205944a6831513620da40e640ed811a25a47ad8a1501da14a2116c273133503b60678f5b142a02344b4816713ce0db40c789c50a621542067c08d12d23d6c50a852914323d6c50a814913ce06c44cd80cf143608b450b808d01da25a2116c31513620da423c89d705e607360eb8a0a819f033c50b836d0362266c7ad8a15011a25a411687e90ad21b7c4d885f318ad033e04689690362266c5bd89b11eb6285422d80cf06da1fa436f85f304d211b44c141b184e6285c04d8a01011a25a42828faa829302344b48f5b09c504e604683c712d103b655281cc819f1c6c2f68a0a811b02341178a14811b03b40678149011a06440d889e681db03b44f38149019e0d84046854f207214aa087c39b05b903b60a9808d019e06440b640cf811a043c4f380cf142e09b409c40cf81da13b450a8149011a116c710860d0d020e6c0f980cf0b421902087c0ed09da28540a4808d023e043a116c34f04bd043e4d881790702054c23c8e95057e275c372822d130503b650c8149011a08bc50a80ed036205a44f340ed81da285c4a6834f021e1c9412fc71b0fb2244c16a8a00821f023423c8e7113ad03b608780ec84b709b450b422f811a04e41178a1704b609b44f3425b8a6e05241af822f142e02341c0826b07320c444c1422f821e15220b8c273142d05260a489b1023e02320a4c14913ce09944cd4149933602340878a1704ce04e608f89b0821f3004046410586a209fc31584e8811b286c04689b106f21ae409c832b020a27140b8899b04ca098c4f38983045e28641ab830513ae09f476f810f029105c60b889e7011a26c450d832b0eca04144e2837903a105c608289c5011a26c450d832b0e32096c50c825f142e17dc0b8425f8bb61b5429c894c84b704144e2808d1362286c195822f8fae1e4c5054105811a26c450d832b0e3204144cd826704ca285c4f3822f14323f7450087a716ae2532117c147129a05a47ad8a14820b02344d88a1b020a2d4450b826d0bee279c0b8cb35021f3c2c0874105811a26c450d8a19020a285c13685f713ce2cd40c6810f81f6275a082c08d1362286c19587d70eca0de4082894d1e8a280426b810f13ce))) (q (q (ReplayFast.packedGroup 6 0x1262143c383059509462b08eb881d30d0412840d186d614fa057c1b705b501be1ac806e80ff01fc074844701a2006c3ed89aa80ff03a40688445050e01fc18e80af19ce13b421681b50a5e1fac05b8e22838f16a420085410786157432540af863a112c22281c7016e0c84276815909361ca43f580af16190c8624d8a66850f11140fa844b050d071e21e81c70b06122a18ec36906da0dac52c4287803626d4121c265133d03563f487250cd641bc6318a310cee17cc07c80b701a903464f180e901a2111c4f040d19f1203a422281f501a101fe27e8ef50d120d2c2448f27091611a45db83ad00da184c5dd852908d615042b7807e83eb16a45a481f5080201e42ae864283eb14042d4843b077a2d92068c0e901a2126c57740d1889627aa004c0d1001103a67c480e9003607d44db820103bf26344d681df137107d600d8f6f03ea006c121828709d60b4c144c49b13310a1e00d8f4083eb07d400d80e90ea9090e00d81f5078e228a116c2d3062e171c2528420842f13ac4f6820d05a6278a106c01b132505c65788217041a13ac28587970e3605c451982d3147d05c624d817115dd085e24d8af4841b126c57b40e981d207d4106836d09d6085c17b875f0a161e7437e84c8842f006c4d3898d135a0bcc19f83f8841b08044dc80e983ea142400d80e902ea228c0db86090b3216240e185ce81d3006c0fa8369041a13ac4518e3f0a161e543cb879d0fca1c6c37e81b504ca26444cc846301d22fdc49e420d803608040fa8265134507f629680e5147507d64d482010a56273c4f189ef06de132c27581950a1627ac3ca87e5036a279424e89e083c302644c941df89d60b4a0d6c17b13b505c655d87a707f62ada074cb57154e127455540a38146268205cc7a7131902a61418671015501260d68049008a057201dc03b0905028e0bd89908067084c7d9821680371424048803300360d4c1be839904423874054856d02d9006e04882bb0066006c048850916f605b40b88e01012200cc308840504420df41a983990a122dec0b680b914f61604324844502e210547db8095085a03a4285401b81220aec019801b019a0244019835306fa0e641868509014605b200dc03309fa024428485fb06a60df41cc82211c4a006c30e837d061a38742a690090909025e1108096823b0094143832081d31e543cb8b2d0fb203a2081c743131100ce01983a50b7503ce24d89ae81d304744b74033820600cc0e582bb012101e602083c2806702441a98e3b0a12040c019807901d20e64605837f074e2dfc24440e981220d4c01982571c7e38ec00c81f509121f44144848a80f313f40488353020614240fe803304ae01f403c8ef501d2302c5f485490da903a60488353020607f4019825700fa01e471d80e880f31424043820d08ca0f240ef830d00f23cac022815d076235340f08cda8067024400c83531c7614242fd8103045a00cc121839906ca0dfc5d18b7f01e612242228677096210b2121c4fd020600cc0438ef5178a08b404880190a1217ec1a98e3b061a0e541458b1d0a5211541218289888a126c2574243810e00642548ba3038d00ce1168091003214240fe84fd06a638ec08185bb1dea10b427580e90732302c5f4832706fe16942ce852919ce104c7eb87950a16111401983b916cd03a61a9830d072a144c07483be83fb314c081c5bb01220d4c18285090622383412183a7020507e634b8e8a838f3e3c27e843d0fce39ac0fc41bd944a112c50440b98a4e08840fe81bd0f9623f418e828903e502a655180a9017106c60f88d0a812f071c0d8809706710e86110835307410a1e2de8a4083630a1c0e481b0822f3b2400a81168743384421f823c864716042d8424386a60eca0fac6830485077e1d081f503bd086623586b2820716bc35883230d621acc08185630431045e72e811689530c4418683531c760dfc25485138d4a144a254c401081201045b9404d895612a402642438d1a1a8c12145498ba214a2235c40108d61022289c5a50b3a3b0425f854888d70104802424385e21b3a023c51308d500ce5db840300660f0c3e98047048515b677e8ca08ad708841a990411c21157e2ac85b0847f40bc11f4551832e2aa46f943a589fa16a422c86490c963bd430481f2839741cc82181cb20ee2daa081cead0205077e0ef8cea81e713f407942418812100c09183c281e7122c079843d1cd61a340fcc5b90c4103ce2558faf1d821f9c3488c12817308ec1208078814702441a98e3b1c3a04b41be82210276154434686830d4a29ec1268241014602e41d28f24817302441a981f9080e03cc05c823c83f31424232820d1b9a34240fc8fd4848309042af823a8acb194c67445518a9a3b022a7c1c7022a3cca2a6c4bd0cae0ce22a4c4670cae2c74055454584fa03847694149861e052228cc6190a31150620080410811032e24780ca8a7b19c42d086b28a773b2473a452d840229220cdc5a70335115629685210d1a19d43544439881a115421c443f808a3aaa1dbc45509fa16a41db843e8a6f14dc5094539928e27cc65d89be8a6f25544e68e53144d14c61a1834112a5138e4a389f3137e394c4fd44af9426283c0ca89ae891f04fc61f410185d60402048c0911ea10ec6039894b01c2270a1d6cbb7080612bc204427784ee2a8a1d0ccf303c23652061c4e50759) (ReplayFast.packedGroup 6 0x1dac3f28763085a151c26684eb0dbe3e84285849b0c9e198c3e387b104ca001a0cacd0507be33fa0bfc55b0a6505f62c180aa823b0eac6ae410f8fd21c9415440cf96de31fc14b404986c6139c82e804881230d3c32f8cbb1c0a307a03ec07d06c20e6c067810f064a047473080910d9d047625585d105e21b340d3865881bf05f40bf8758819306544ba4055832e37cc2a88055063d02fe06486c681470cfc7e04011807e02fa007c0030e12156c1ab84df0d760df4110812d023a037c0088169054a0bc41268405014606fc145800f1cd215aa0e3c457080506f62ac82bc83731a2424441a98d12109a0d1c381048903ae5a8835d0cde0f9c181827f0baa172c0d481e7059902be1ac813d070a0c0c13f904d18d60adc58e81a101d6079c05741958e521fac627410d84da288a030c0ff00c104264a587a7133103be07f80fd12bd02ce1c78f88815f0424483405f892a017a051ce25080a0e840e482f080bf0034015404381660cdc0fe40238d220e0c09d835b06060a1c13f8283045a153c62180ab021a03bc61581a300460adc11380ea802f0dac0e9400d832a00341008016801b005c006801b0086017c222844b014606f44cf80cd1dfa13ac19f843d13b617cc11740a3802e03542dd409785e6276a02fc0970086006c00b84cb001a028c102842d09d6142c3ce86fd0a3a02bc19f805f05e62d5c4dd40af96ae263a051c01b1dfa028c4d18a2713be171c79d40a39806132c275850b0f2e1e743ec86fd0146017c18b82f313b9025e10480438036005c00680970086111422581bd13d613ac0668efd02c610f44ed83690be60dcc6024043802e0034057804282e3044c12440af82c6132c4f78efd139e06e41b985f3096219dc0668f272109010e0218097002e132c0068509015e05d400683571c3a10b400d84cb09d6142c3cb871b06d21e9c138893a815f1aec00d899313460d5c275850b0f2e1c6c1a280af132219bc0dc86d10be612b40fa40af827a146c089832104aa05ba021c01702e2025c00d83c1008602bc275834b038e289a057c2d31446082c4a94043927a26844d184eb0085025e00d800d002e0e2404b8447015e085c04a8163016208341ea835701e20ec43c38d490462345a10bc0d513c108360068017088e142406a8175012a138a057c01b1ec63dc204bc0170996003410280af02c605c43808b570cb6083404b87970a1613ac24d82e0812f1d3404b41f58a0203342214097939e279404b89bc82e3058c4f78163042d02be00d800d002e054c284817106ee0e54275834b02ea07d405743958996142c3cb871b0f4e077a1bbc01b0856006c265850909d6142c3cb871b02ea132c04a834482e3006c00b84cb02e20ddc1ca87970a1613ac06a84f8872b1c6c3ec87a7062e254a1bbc00d002e006c1bb8f6315810dde04a801b099613ac28587970e360d1649e8803131d081600b8efd001907162ae85611fc106d652885c714d5005e00b850900a300640b94017802e01440da844b12d906d6028801712e2006c00684cb09d6142c3cb87d90e3625b47b689591c3606d41398960836b0d8c70e827112ad014600b8051002e06d400d84ed0996142c3ca87231ce21e5c3ec8a25038a277c4d182731e1627ba0dac4cb09da142c1028794802f339c7c2801b0996142427683450936142c4cc8173088a13b400683551c7631ec00b83af062e1f5c3918fbb06f206d21a2cf850a1205cc27687950e4639c43f283551c76277c631866b068303e433b8488832724e404c8958812f0bbc0c940018002025a170c41515ed08b61818fc683fb0c0c037419384fa0d1477440af815e0d5c0588a29076628ec07881fd032628ba0fac357003614240a18099016202bc1d989cd076203c44c581938f0e064a0efc49b1295064e0c58d10815f19bc14183e7061a02bc0c985ab0d1a1aaa002c4e7000900360068195893627fa06ac45903e901fe3488340801b01fc0068195088a112c0ef822b01aa288c4da82e101361f5c4a88723045a058c4b640d583be0654222800d00fe0ddc4db809b062e300449f87d9137203540b1895a86ef077c1158195088a003403f83771802289c0e2809b0fae2554391822d02c625c21bbc1df001a0ddc1d781b589d60c5c0da87d686830c1c1f1422d89da0dd40ac8157016e03e45b241df80360a220e3c4cb045906560ca801b001a01fc00c81de832b071c006807f032a006c00c8340832b006c26584eb032a142c3cb87d905c3288c18b899e838f006c006807f038e30040efc1df136d071e03f8019085a132c27583770a161e540dac7e5036a16ea0e2ca27062e268a05cc5c10b8a294a057c3570cde0f9c5a88245061a0c940d4400d801a16ea048c66701550036006801f88b2071a006c4fd1dea01fc04883570d7602bc00d842d003e04ec00640af80fe02440b1801b085a007e00f805188960aba00fc4eb0996142c3cb871b003e065405c401f8996142c3cb871b06d100365ab84e70daa1c0402880af003e0b84262800d1d660712102c7e50e4613f47eb8c630cd612ec102436992a21e9c4cf436584ce268a05cc0b9127d0d2e4aa809913450d064d182671449024600c807f80fe02447b7433186e2120203fc41700fd0ac61a3854481d70ac407540cf8a06033a190c37b06610c7600d802a85b7088423e42cb8706)) (q (ReplayFast.packedGroup 6 0x27ac3d78269136902be0d9818f144600844f58343005613c407e809d002e276a04ec02113d60c0c04e4021815e0084512837909e606cc0fe8205042b05a44a842058366063c5118f0301c6283a0fec0fb01fa276c248802a815f03e40108a2518c61c9438d81b3031e288c0b48204813b02bc5128c630e461d9439287d9013a00ac05fc493141d02761c7827f0366063c511809d06860e444a882fd0046261c50788a109a602fa057c47903650086106896d036605a44a8819114460d4408f89b506ea02bc4ed8e7304fe0bfc01584f101fa3c0c06d8020815f08344b681b302d225440c88a23015e1c9438d81fc841b059c0d9420b850606a434486b103eb1ab42aa82de815f25d4117409d9e9227ac082809d06f213cc39287290fb21fac6ef86dd0cb619dc18686ac813b2dbc4ed4013860209fc1c2813d06b202bc58e81a10cd2079c04e801283db0c3c3584009826e170400441e98b7a015a018c4570061022e2de81410366037c2e1800d06ae022a0dac1b5026604c466941b599be04bc69f40b9817229342e18a6482b306d453140df87821c240cd81410b8a06ca002c16306aa062c0e9818506e209f406f800d09ce03ec17781990da2039432d8005011e13cc5b78c1b02721c943938677093a1d343ab804505420b4470681db015900160028157892600aa06fc1d3030a102c0cc405785de09f432f87dc805f170402b4009869e0cd402b82990fae00bc39180df02ae00240ac40b589e203f411b4007800e02d2038c00700e1077e0038ae283a7001c4ec41bf800e26ca0d9c0071439069e00389e88337001c5014199800e28320c5c00712d5061600389c68283001c4ce40cd800e253a056c0071309023e0038a20808b001c4fb403189e60ed2000c0011cf600c40c282db06be0112000c00107060d7c110813b036639ec0dd830903360932000c2db000201161a980cd02d500c63088e7a804b0db4018400185b6023c1108141000208f402280ac800316f42eb80250001050673d82db0376088404780151cd23aac718814103323d9c2a98214830b08847548dfc8303154c7b340ab8d7e1b04055408d896e16940468381071a38da041c08319de2d62052c0a50165043626f82dc81670e2c80940a5846a41f2050c31b0ec101ee391829080bf001c5564037800e27a44ce82651365006e08689b6801b287c003c00d041a01ec003801b075e133c2758495063a00dc199871b0e421e5c3f1850b115611142de80590b7500de72983330e421f8c45582890b86283a00dc05f000f00dc00383571c3a01ec24a831d0f0e006c07880e10936062c6a4407b8036077a02fc01b037e14da01bcf510037006c006820c8037017c00d8007006e0e3c052401b80f600dc19e82f900be001c10584eb0a3a316c3b385f30fb2126c7be801b0142074c0668c38814300dc7be800d00be001c2848eff1dfa028203dc03702a602ca01bc007006e017c24a802b0c2202a201bcf770416125424d802b063a058c03d84cd141e0a244b38185006d01ee7bb81630b76017c206820b09ca001c2288181092a00ac03d84bd0d7610d44b740a58a0a3e22050c50107120d8c35d84e502761034061853503ea123c26280a5022207b432a80a108ce10c42ad8228800308841c181b303d208841c181b31c0e072400081f3047903ce06a802a800f03cc00381a7092a00ac06a85ba800f082c0d38007049e058c0ef83330e321f9421182ae849f126c507823184da27920d3c231034e017a118cce701e6082c02f8495055e0dd427685690fd61ca40ac80b7056a00aa105c42d037f08c41e381bf0462017c283820b1141092613989988463082c7c4422f803200aa113c0690231062e4cc818b13010086615802081ab0edc06a401f876e007a0e0c30b038107d630e81f4830b13b43eb87e10e461f943b18a3118c619ac837850b016e03e40c241c59fba07141dd41f1813226420f7c34b141106162f98677030906c60f781b119ed07be0f78c9d1b0907be0f781f11b19042608489fe8197319c0ae400d81960a3404a800c81971424113817280f701ec27e840d0195089e113805e845b35e423d8dc2844f0a34006822d044e0c347a84227844e0a34006822d81823df2113c28d001a0e24284854302e903662048541181d03061c480d91592030420882d684471494290869e83a7074c534400d892a00320e9ca67006e293a006c02b0446074c079801906ea0034276842d0b7601ec228824e8447001c673416f8b561aca054c4fd0871029e141868908fe029c30080a901561684354406380c605ba0e9cf89000f074c00389a4842f0d4c1824007843e074c00389a8813b070c04e420d8936270a105c0191ef9082633882de840b25440fec5ed141d074e02f81a71efa006c144849b04ce283a0d3cf7d076e16ea003c00704da09cc0df898c800f001c0d38a2303a627220d3c1a7075d074e1c7805f054e22820d3c05f071e14240f28174800f001c0e981a71349074e00381a704ca263c0dfc4950639069e17b8f7c800f001c1c78495063a2282003c007134e125418e82651321001e1e3800706ce0d0c26682f302f622bc14787650ed616f42a387e50ec626e42758c5b1f42126c285849f0be615c42d9864f088a191433185a90f8622ec111400786ce133402f82f302f6105c457828f0eca) (ReplayFast.packedGroup 6 0x4420a7c16500890446311836d13f627c41a189130fc638246fd86fd00020e4c17989d080ab01544df40e982720112051c2f306da0d0c28881d7005a03a404e811118b500d61b680a3006904e60a8816512c60db409c833d05f20e4c3b287e50e4613cc25c866b01a20d04015414b829e251c0c7815315ce2b5c57d800309b2052a0a9c947027205ac26a80030297196c061814a829f059c4f08151029e27f20a8c94706da04e420782f903ae2bea066c16905c5025e015849313e501be0a989fd06f200ac25c87290fd6057417482f305fa27440a8806f0cd619dc04b80cd12f905761bc84b90e461d941c8815193f604e60c789be81470ba418b826501461f5c4e88dab135503ae25584b281cb33d413c405f87763d6409c404983262592005c6c30c46002c227805e8017113c005403b84ca26aa005cf0b02ea03942ed800b028202b413781a6801703ac07285db001606dc0248309038600ea072c6d51e1605d419786c30c46113c02f81510b3206dc07241518d86188c227805f02a217542e581e706561aa20a8c64b02a2199c336823282a318ec36a8fe11f0205d208fc19f023d053e4a3814f023e01f42298151031e05b4136815c82db0994553415d89be11e44e8815d1f021b44731863b0485057632d80c30a96136457d41518322054403e8ab482a311e44e88191031e2b4c13e836f09be087425182b10cb63e043688e630c76099c575411f823e26aa0a5cf0b13a104ee7fa8fd080df258c01580270686188c125817705d237ec704806f137d04e63368f80826b0db401a413182ca251a08ec9fd13a227cc4a3837303ad0016002811280c709fc1bd8062822705b406280708223193c2d9867b059103967858174819b16ac35840cb805603162498198817f32ec702826280bf00a405f800d02ea069c380865b03a62d5c0d5818500be0664072829316b9030627780708017079400580ca80770844109803b03fd02fe00680bf0182087c0c540c39c1e0ac2060c029017e3f741ab81d30336062c002818506fe033413e82ef01c20d1c26c8e270e3a1d3c14f865b03c605040fb8203015902fe78c800d02a605b4273839d02a600140b6409f800e05ca038c007005500de68c812919950086010812b0262350a010cd57024a35ca00fc5ab010d001e00f81a7000e003404f818504ba066200fc007001a058c066809f030a394c0cc4007800e027c0ba8185019a038403880f1003e3f740cd8199008a071408e400788ee058c0038535037e069c136803703560082003c09f030a044c0e9827d01f206640728163034e0804047836d067a0be435d81d1000e1d9c3b4874d0e2e0a6c09a807503b6127405680450b5e030c2208406813f02fc04f81a7005203041398140813f0f1c04f40c1813e0f1c04f801902ea027c5528163034e03dc0df40bf8032027e10f80bf02ea069c060819b1dfa074c17981df0a6a04440628139013e050401a8b57001900d619f8035072504e60cd835b02a20574263800d06860e4c3b387d90d920c5c2de8dfd028103160a580c5058502fe0d381bf017e03de1368028817f066406a849d008900261a780bf09e61ae400440cf819e0fcc1f883d91a0102ee2e080ba819f06541fb83e11b8102fe2798de4815f06c47fa80dc81570c1c34886b1091a121c25a86ad0aaa12fc75c408989e2005a041c4db06da109407487670cb61f6404186b2805302fc010c02112da00ac0148201144900a604481b30056025c51184df0a3e283c0d9802112da05944a8816713d60db404b8a23031e272435c802b133e22840e7802902e2276a044c1b3004225b40b389eb141e05944a8802b012e288c08989db05e60d9c0c78201139228942a5827d0d72196c07b8088813b0db459d4097804225b40d9809702ca254204bc09d13d6025c3b3871b17ee283a04bc09d13d606cc04b8a2508f206b204bc09d13d60d0c1b68393012e02744f5834306da0e4c174802112da06cc0e882fd1392261c0b282f712a200ac27780ab0cee1b743f487e51646051c4cf40ab84fe0e1472682cb0386228400981a101550276010820d12d90226824899e80530bac13e80f680430084044802b005205dc4f54029811200ac2788021036600a451281790cee04e423c89da805302240158029144600841bc809d0ace254204ec169036502260d9809d13d6085404489db01f60dc404e89eb0052288c01081b309b603841768f030cee13cc0bc8a24811302744f581b30052288c0108691060e05a4356808912a102760148a23004209745074029815e27ac010815302d604ec1b181d900561c043338a0f0052196c33680e5013a289406789db0d2207d43938a3103da072405b818283eb054c057816b06c60764015802113d61c0432d8a0f01ca027451280cf13b61a44336866702760be43a78f0104f6072635d81ed070608a419c81c904423ad40e741ed836627ac26f89b5114209a416e898706123cda04ec153015e05ac0d9836303b200ac38080290cce27ac1cf89b5013a228a0ecc0af13d605dc01040af836608540d98191144a13cc1ab8021141e32ec38c87231ce238ec4ed409d8a320bc2010c9c90042027407c80fd1e6200aa010c9db015e06cc0108a25050606a434481d9061e07d40f641d9804228940fe8986804306cc0c78a23004207644f541fd8042)))) (q (q (q (ReplayFast.packedGroup 6 0x30041e382c680b7016c050414b92f225cc49d897f0c36262a0a4c1f1128502665038953013226820a0c45b000904f607581399cb2033209bc02b023603c41d880ef1a8104c60b28004823f346c0958d24823b10dc73c40cd823a03340098db6823b340c05b8cfc817302e467c80cd1b65045e016841f0539031608b80af018a33f208bcd0301a636da08ac05b0a7a0282089c0eb019a044a05ccd090172370a089cd03015a371203cc55d00f104460038d5c81d7342c0658d0280cb15ec03240bd81d602f2028c051010e04440898cf9083a33ea089c41b083e341a088c051010e0444667841919990446043805119a1042e0b4800481cb059c00240df89e6096a050c6b30d62037c3244045800a025415d8149061a091419281a1064e087c1a9816901da021c07280a10276011408840e58292021c2ee810b01ca401c088823a81cb1acc31f863901c9042e15c80710cd2042c08d4111822e00fc038410b85022f5c0f940ed859e302412f85b501be0f8a074c34f069a24f2070c4f70009037e328817c80270fb400940dd87d6004a069c3e90025033e24b8012819b0f8400940cb87be004a062c3dd0025030e1ed801281830f6400940b987ae004a05bc3d3002502be1e88012815b0fdc00940ab87e2004a031c2ff00c5029e2de80de812f0dac781408d8616025a00ec639030100660c78004801b029c00e800d014e138400c84b70025006600684ff014e13841308329040211e40468689079e06e479380191d9209442b28e7901b902a61f28012803300341308325035211e404680190d121ab4354846d05be169c18940a7840200640b5408d800a082c34480a9021602340d48261064e029c3d78019061e02ac23a8dd5114102a634480a704c20c9418d81a9050602b4054808d0afa16c433881bc815b0c3c10540ab861e0ab4354808d0afa157a054c2090d51027e24e801281371a0c1d1408f81a6023c04d81690565026e04d84c308ae0b5204dc09b0d65023e0478169013e1a4473a8167086d027e0b481670a75023e047809b861a05a4078408f89861ab409085af02be071a03fc4f5058a12dc22b87e7095601fc7d78ec10d223b24120408b81720562040c4dd000901c6038812b036901fe7608faf0d22056c5bf8e370b5e11ac1cb4077829a02c2032c065033901c60da812502523352037c4d901850186224801280ab1174009405180ee004a01ac409019e004a00bc0dd0025001e1d58012800b005c0028007033205cc17b8156802f044c0b1818b018a00ac006808f000a001c17f837b06b61a440118e4d07ea06fc07c811518c61ca43f590710052080c03f80ad010e23040578012801b39cc003c0cb000e0144047801700aa003408981d302c6062c0cc84d3173600ac07d8b6f166a1c942f987d9006a05041a683171f9a1b240cd865b0152022a01ac11302c6062c0e98b6f0e521fac5cd802b000a06641868035012a06fc2b48029048a3d141d283270336004c37981c1075602b40e5808717c9005e0478055001a069c1a1803503a6005c0c580610eca1f94268807080c3015400681a702f6074a01ac4f3006901560898b57000b032c002809e806b03040c5400582262c640024013802600d44f040458bba11847754035808a015401a8538808b01840c7804480c3015401a894713f617b44f9405580aa26fc022818f008a1c64391806f00c2020204bc1971f3d01be03780450103059c4b1406f8e321c8c015801900de27445b789fc80df063400c804500aa1c64391806f15b501864ba83ef13a211e44fe4055812e01844e8804500aa00d44a383470e421f8c38e874f00320204158865b0006026c0b38a5f14b6244c530409b808a1c743a78035128e0ac432d800320c20d1c177827d0e321d4c39186fb026e03ec1b88b6f04a60b4418c8155159606bc10d80b706fa0962040c4c300890186022805509860c1c34886b10d5a15541bd828d006a251c070806106460c1c34886b1006a081c18283530a2a02c407880811a25018634886b10d5a15540fc80350026052c33a405581360184022847913fa00ac38c8723008a124c1f7805481370a3401a80f1008a033403082bb060e089434886b10a2a02c42d58d13010e02060998cc880df318c07c84f50155018638c87530e4601144e8806f0016059c0308a6116de2c1a037c035128e274413e82ef196e01ba030c16702f20c5400c8677005602040308a5680df300402287190e462c0c5b7805582ce297201dce691d3100d6022816913c2004e00980351c11004e0228013085227e201ac04500260c5408f401393fa01540098045132a00ec4b1803513e2117c4a3826500de26aa01dc013132a0154022814f128e026c4f882e5007501be0228963002603a46f786d901da26fc02789d1004601ba076c0550ae627ca02ac0e913f5009e18080ec802703a44fd801304ba27ca009c9bf00aa00a4022838f0026061c0a782f70db22744179811c802726fc022802b09de04444b18131027a03a44fd80271026028c4e88de9002626ac134897c82231b64037804481d3011409c800b04ae37ea02ac27512fa03a4088894700aa011470482e512c501560a881530e321d943eb82731d0627ec4ca82e907522f6c6ef8093052a01520a9c44d00890546139825713290446074804508a609dc6f140e981d2) (ReplayFast.packedGroup 6 0xdb4001809308b20bcc14781d70312020c01681170cb6270c06d85bd083a11bc1ac82a31b761f4c0ee40f381ca2794074c49301e5039e005816b039a001c00280e7002225544a9894312822dbc2de87250fb2098c4a540998016025c07b800b000602640b5814909ae03a40038005002225044a583b103d103de0a680e5013207bc0a480f706e60bcc09a893d03ae266207bc1e11289037e32d8c088197032c06f8db6819702dc06540ed92aa19f44a140379e4600da068c04101a102be0578d768123024403d40e7800e24e2016c36d005902be6ba80af1af103467af80a4818b09b44ad40ab81a202ac06240d181a203040548db481a303446dc40df81ba3712065c0cb1b79034605b8dc0818b032c06e8db280bf155409186ac800b017c00240bf9dd6001205ec0bd000902ee076800481733dfc002408f811e001203fc07f000902d6112800481670b14002403180620012053c3c5000902961738004814715d400240a1859e001204dc2790009025e2618004812b3abc002409189ea0012046c4fb00090226229800480f7143c00240738a1a0012037c4e10009018626f800480b3115c002405589d204cc1e6405180a22f1c6704051825e04a46a1404f800a138479e4045824e0012007c00f0005005e2038016807300e47ec4043896e001201bce35000900ce1a1836d0726316c3b384a11589004622c8058801f01840144009818a02e2003c0370052001c002800309b2010c00489d513760d1c0738167028a02444af871913ba1c8c0c8835713be0fbc631802b01f200440078e1d132209c44bc4011800a269c1338473021a2642004c005000600dc0148043060e050c1d881671e16001423c84d900660114008849306f200ac00484f50d22272c35686b11c4e155433a871900f6026a022ca1314220de4004404386a238ec00c80370052001c00189d50176277201bc007000a00dc02f818d008900de0038043006e011604f89d4806f010c0028143057600dc022845b0c95011605885ab1cb205040018051013e260201bc14307620aec02180f100163d640bf8307006e1acc043863f00a9010e0058007000a16a412f85bd00860c1c15d817f0d65010e4ea89bb017e277201bc31102dd001e021800701ca00dc005814312ce284c508837101f62dbc2798f030e4a0ec438d8045021100de01480e5000e010c00184d912ce284c1b8800914222dbc00c87250e96270a003c00502ce001a008c9cd0122289a003c0430286000c002804f0032038c0088007008a0254014806f06de00cc01b8a27016a027c03f802a806f0dbc004826b131100ce017896e800f0c3416080b100660bd400380f901f601246898bed006d001e186800301121bcc003807281130064186800500be029c2918d71011e354a039cd510a7635ba019c14b12ad0046071804f00320c341a88043058200140a18003048e0044022820301620c9402f813b000e00cc68a834b0092037c04c40339de200ca02fc30d0a7a03b2019c5ab1e6a00cc0fd8e2d0e922ff2008c043009e0064123806f061a0d440a1802900be02340cb8671002208fa037c9b912b6037c4db405f86ca099c4ac80df1341013e021805f011201bc32d804f06222cfc04f406f80de000a02fc14301e201cc002800309be12dc02f8110811325744e580df1399013e32f896f0206289a021c2c10286000c002819102f2003401581a30086013c072896f12ba416c32f80e712b23a544ab82bf01e204dc17d80ff0d4634fa027c043000a059c4b340438086003401583710346000c26c8fdf1385010e006802b06e202d40d1800d005600140c8833b1395000e0018a09029a259402184f1001a00aa021c0050086278c0018a090322281c0858949029a259423c808913a5000e00189c10032281c02789d30086278c0a6896509e6042c4a4808984b627fa027c0031382010c4f1810b1292053408289648087000c4e080430032281a021c14d12ca0224279804f1292206c02180a313a5010e044804f129205344b2800313820c0c04b8b230086043c4d64097809e25240a689650112000c4e08303132e3d346d581468113001450484791412274c0278949014200a400189c1029a25940028019001a281c015827309e2041c4cb826d0662025c4d682e901b62c5c052404f829a2594002804f141211e404489d2809f000c4e08019140e0d0c002814d12ca0e3c02789d304fe0c0c05987e5166241bc1c189ad030e17dc01440b38006270400c8a07029a25941a1804f13a627fc269830304fe0e3c3b287d707221b1c17e865b12fe06943e68f6e800703444e9827d029e281c00280b30006196c4ff810b05de31dc4a440d1829e281c78580b3829e281c0a6896513c60cf40a980b3141213cc027817701a2274c01580f91e6102ce0a6896513c6053c5038153000a11e400689d3005603dc78989ad0cee02ca0a7c14f13c609744ff414f800a05a44a48e5313fd05360a789d3029a2abc504414d800a059c0a6815313c60db40a8415393c60be400c89c0829b00140b389e3029e274c0b28949140e145c4e0814d05fa25fc013899704e600a462e8f4c829b0db40a6415182ca05344a4414f800a059c4f1816512920bcc1b3814d83ae27fa044c14d140e0d0c0068089005505360028387071626b407bc00504ca265c81c80f68143)) (q (ReplayFast.packedGroup 5 0xac00f822d001e034400e4035803a0224042401d803a004c09480ea803b00dc0664013803a35e4044801d1af201640098d7b01ba02b46ba808519c1004e00e8d7900260ffc1fe8d75016e35da009c01d1af201646708013009d007600e8d75012e010401c8005003a35d422280351af6025c03c8d7d0c6200a201cc0c11aed007604b803f007200740144039800a012c01c403f9af602a431b8005005100e667080d30086000c20c8d7d00a23474069806f00ee08ac11c8d6703d600e4238803f1a85014620d800280831114070807b07fa155c0208094809f39646ba404b888a35dc05780c307fa35ea020c04b00a1007622280e10c6a18bc6be8d7f014e007201bc05300a1007e00f8037010a002201bc009028203842f880671ebe010401b40098282013c004808101c210e42068639085e3f4c05f400980ae050400440579cb2013e0a08034809b100c004401f800a0504055801f001100f600c80f0805b0154016803380823d7c0528084805b00b405b8da6805b021c0ea80cf1ade04946a8803d1e6a3d7c0358d351b46364c2bd806500b90096072811a80230dec6eb8e3a801701d409c400781e2011a002ca75000a0044003814302d60e140128c0908de0c2416c800a804b16a422c80050022001c0a1816b011a028c2354011860e0044604855b0175002e2d48459011a03640b0400788b2001c0278944800f16a40058459004a004405085bd0be6001c4a9894b006615cc1748115128100964aa800780de026a002c459004a02d404884c700de001406a816a800b002c002800700220ec44a089531286252c2de834900ad00962d484590056009402780e1014602740728649000e17cc04c8954804b00ac049822308b216a4012802d0262002c0268011014216f42f98033010500b6174805a804b0e3c005802b005a16a422c816b011a028c01282e90431024e01685a900161ac4174809302620394015809d004b0094041409d89262792012c02509262842012c4ef06860094076809c812711bc32d802d0126116401580c701c238dc03d40c78b52002c22c810b0c9200442f985bd013219944ee80c912dd026649c80c91285024e016800b012600ac51389df12e227bc4ba810b0e4a2ecc4aa409388de196c005802b144e277c4b884f1068639c439287d9002216f41e584d31425020e2498a12805b00b422c804e809b289c4ee8b9b12dd00b6005809901ce00b40748a10805b02640738459011a01ec072802d13de25544ef8a130926040401589cd0506004402681f2805b1164046807b098e028c079802d01d2252a016c36d005a275407181d7018e0ba406f402d8a2e) (ReplayFast.packedGroup 4 0xcb2008c09712ae00044af400b803627740008988801304c44a5400581c2028c0028009005a032a003c00701ca0c1c0198007002a002a003c0070022005c01080e100261acc00880b302420112009c011000e004c00bc0e500fe0092009c0210022023c2d780308023042c0088ef101ca001c715800e8023001c007804700d203945e04007802e00440c6810b000d004600986910d62081c00840178216005c0c68087000d005e009801581ca01fa009c097002a004c00280cf005500560728017021602c400a812d042e018c792803b00e1004e07280170026085c010803182162fb402a401381ca005c0858031006e00ac2918035023e004c0454035806a012201bc10b007900d6009802a806303940108017806a005c08e8046802f016405c806d02323ca40968017006e00c412385af0376380c59f4037806a011a00bc0e100da0464794828501ae04fc04b8437023a005c1e1804d086601cc26286bf0d8203d200bc05f0d66158400b4035886e042c73a40098b560022009c0fd002500ce08d802b01de004a018cbc5044d00b60058e59094e1aca004c005010e002200fc231135d002e005801f0066032a00fc1130017007c04b800a803f3cbc04b813c803b0de4018400f803a003c065401d803a021c1078013025600b2007c035017a))) (q (q (ReplayFast.packedGroup 3 0x1f8437d800b0286130465f800113aa042413a8027130100060028029012e000c00682ab0fc61bf413984c104ea09b44c789bb12ee00044d2400d9422002e0028029012e000c0068bf70e421f8c155871b0ece09cc260827500162682006c00d000a00a404b800312a60aac3f186fd0a6209d41398b5d04da24ec49e8943000224fa006c00d002604c400b8015000a00a404b800305561f8c37e834304e62d7413a89590022031200ac0050052025c00182ab0fae1c8c7d88015013d005e098801312de027c2498015803a00aa006c00d02ad004e0028097000600a451382ab0fc61bf413a827304da262c4d189b90002) (ReplayFast.packedGroup 2 0x252c391813112ce318c02c80f9001d0046002800d0052092403e8000801b0004005c0610013010c04f4001871e00041638005001600341a18029012e000c15587d70e461f8c37e8001000a0e3c014896712960dac7d881d116ba00ac00f89c300462752000c00b0012001401480970006003415587e30dfa)) (q (ReplayFast.packedGroup 1 0x2794001894500de0022001c005012e000c003800113ca00a4071802f001627b2000c0e1012e000400c80a7001a000c4e1801114260db40e8840f0eca) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27168 : (runProg 6 (evenMask 217) (s27168,get4 s27168 0) p27168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h64 h72 h76 h80 h99 h103 h106 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3991 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R (R Z4870 u8 8) u72 72),Z1019,Z1019⟩,⟨(R (R Z1865 u99 99) u108 108),Z6378,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,Z2815⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4274,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),Z5359,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R Z6596 u99 99),Z2231,Z2231⟩,(R u124 Z3026 124)⟩,⟨⟨Z524,(R Z4564 u106 106),Z524,Z524⟩,⟨Z1441,(R Z5770 u106 106),Z1441,Z1441⟩,⟨(R u109 Z2421 109),(R Z6850 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z6128,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),Z7490,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z6428,Z1948,Z1948⟩,Z2835⟩,⟨⟨Z282,Z4332,Z282,Z282⟩,⟨Z1331,Z5404,Z1331,Z1331⟩,⟨(R u45 Z2297 45),Z6662,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3080 124)⟩,⟨⟨Z564,(R Z4666 u106 106),Z564,Z564⟩,⟨(R u93 Z1487 93),Z5980,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩,⟨⟨Z927,(R (R Z4811 u8 8) u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6172,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2665 124),(R (R Z7629 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z5148,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6512,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,(R Z2887 u128 128)⟩,⟨⟨Z340,Z4388,Z340,Z340⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4755 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z6026 u64 64) u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z7185,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩,⟨⟨Z970,(R (R Z4829 u8 8) u72 72),Z970,Z970⟩,⟨(R Z1762 u106 106),Z6218,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2748,(R Z7770 u99 99),Z2748,Z2748⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4190,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z5275,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2070,Z6560,Z2070,Z2070⟩,(R Z2969 u60 60)⟩,⟨⟨(R u12 Z471 12),Z4476,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1409,(R Z5689 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2359 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3237⟩,⟨⟨Z776,(R (R Z4773 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1535 93),Z6078,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),Z7290,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3596⟩,⟨⟨(R u24 Z995 24),(R (R Z4849 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z1827 44),Z6270,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2778,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3998 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,(R (R Z4875 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R Z1869 u99 99) u108 108),Z6394,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4280,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1299 93),(R Z5375 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6608,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R u124 Z3031 124)⟩,⟨⟨Z550,Z4588,Z550,Z550⟩,⟨(R u124 Z1448 124),(R Z5800 u106 106),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2435,(R (R Z6862 u64 64) u128 128),Z2435,Z2435⟩,Z3373⟩,⟨⟨Z883,(R (R Z4797 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1593 93),(R Z6136 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2626 u99 99),(R (R (R Z7538 u64 64) u99 99) u128 128),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4027 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z5072,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,Z6436,Z1969,Z1969⟩,(R u24 Z2844 24)⟩,⟨⟨Z293,(R Z4342 u106 106),Z293,Z293⟩,⟨Z1346,Z5434,Z1346,Z1346⟩,⟨(R u109 Z2313 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4686,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1491 93),(R Z5994 u99 99),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7008 u64 64) u99 99) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩,⟨⟨Z932,(R (R Z4815 u8 8) u72 72),Z932,Z932⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R u124 Z2671 124),(R (R Z7711 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1149 24),(R Z5177 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2042,Z6528,Z2042,Z2042⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u103 Z344 103),Z4414,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1370,Z5545,Z1370,Z1370⟩,⟨(R u45 Z2330 45),Z6714,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z696,(R (R Z4759 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1507 29),Z6034,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩,⟨⟨Z980,(R (R Z4834 u8 8) u72 72),Z980,Z980⟩,⟨(R Z1788 u39 39),Z6228,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2757,(R (R (R Z7793 u64 64) u99 99) u128 128),Z2757,Z2757⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4206,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1206 24),(R Z5296 u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2122 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2976 124)⟩,⟨⟨Z491,Z4490,Z491,Z491⟩,⟨Z1413,Z5711,Z1413,Z1413⟩,⟨Z2382,Z6808,Z2382,Z2382⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 Z819 80),(R (R Z4778 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),Z6088,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z7321,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩,⟨⟨(R u24 Z1000 24),(R (R Z4854 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1831,Z6278,Z1831,Z1831⟩,Z2782,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4007 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z4887 u8 8) u72 72) u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1906 109),Z6408,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z244,Z4306,Z244,Z244⟩,⟨Z1321,Z5381,Z1321,Z1321⟩,⟨(R u44 Z2244 44),Z6618,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u124 Z3035 124)⟩,⟨⟨Z556,Z4604,Z556,Z556⟩,⟨(R u124 Z1457 124),(R (R Z5950 u64 64) u128 128),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2490 49),Z6903,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩,⟨⟨Z906,(R (R Z4801 u8 8) u72 72),Z906,Z906⟩,⟨(R u24 Z1617 24),Z6150,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2651,(R (R Z7565 u64 64) u128 128),Z2651,Z2651⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4032 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1107 24),Z5089,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1975,(R (R Z6446 u64 64) u128 128),Z1975,Z1975⟩,Z2852⟩,⟨⟨(R Z297 u72 72),Z4356,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1350,Z5442,Z1350,Z1350⟩,⟨(R u109 Z2317 109),Z6678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4706,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1495 93),Z6006,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩,⟨⟨Z941,(R (R Z4820 u8 8) u72 72),Z941,Z941⟩,⟨Z1735,Z6196,Z1735,Z1735⟩,⟨Z2677,(R (R Z7731 u64 64) u128 128),Z2677,Z2677⟩,Z3813⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,⟨(R u24 Z1158 24),Z5218,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2057 103),(R Z6536 u99 99),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z408 1),Z4432,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5588,Z1381,Z1381⟩,⟨(R u45 Z2334 45),Z6726,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z722,(R (R Z4764 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1527 93),Z6050,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z7238,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3569⟩,⟨⟨Z986,(R (R Z4839 u8 8) u72 72),Z986,Z986⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨Z2769,(R (R Z7848 u64 64) u128 128),Z2769,Z2769⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4230,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1214 24),Z5318,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2151 44),(R Z6580 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4511,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1418,Z5723,Z1418,Z1418⟩,⟨(R u45 Z2395 45),Z6829,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4783 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),Z6096,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),Z7348,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3632⟩,⟨⟨Z1004,(R (R Z4859 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u44 Z1835 44),Z6288,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2786,(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4012 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),(R (R Z4892 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1936,(R Z6416 u99 99),Z1936,Z1936⟩,(R u103 Z2830 103)⟩,⟨⟨Z267,Z4318,Z267,Z267⟩,⟨Z1327,Z5389,Z1327,Z1327⟩,⟨(R u44 Z2253 44),Z6654,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3042⟩,⟨⟨(R Z560 u76 76),(R Z4650 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),Z5962,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2496 49),Z6921,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3451⟩,⟨⟨Z921,(R (R (R Z4806 u8 8) u72 72) u106 106),Z921,Z921⟩,⟨(R (R Z1654 u88 88) u128 128),Z6164,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u124 Z2659 124),(R (R Z7587 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4043 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z6498 u99 99),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,Z2867⟩,⟨⟨(R Z321 u8 8),Z4374,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1356,Z5459,Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z6692,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4751 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z6014,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7144 u64 64) u99 99) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩,⟨⟨Z962,(R (R Z4825 u8 8) u72 72),Z962,Z962⟩,⟨Z1751,Z6204,Z1751,Z1751⟩,⟨(R u113 Z2719 113),Z7742,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4174,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),Z5234,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2062 103),Z6548,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2942⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨Z1396,Z5611,Z1396,Z1396⟩,⟨(R u45 Z2338 45),(R Z6755 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3211⟩,⟨⟨(R Z748 u16 16),(R (R Z4769 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R Z6066 u99 99),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R Z7248 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3589⟩,⟨⟨Z991,(R (R Z4844 u8 8) u72 72),Z991,Z991⟩,⟨(R u44 Z1823 44),Z6256,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2774,Z3874⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4254,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5342,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u44 Z2197 44),(R Z6588 u99 99),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3012⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u12 Z1425 12),Z5739,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2411 109),Z6840,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4787 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z6114,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩,⟨⟨(R u24 Z1008 24),(R (R Z4864 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1856,Z6360,Z1856,Z1856⟩,Z2802,(R (R Z3986 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3992 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z4871 u8 8) u72 72),Z1023,Z1023⟩,⟨(R (R Z1866 u99 99) u108 108),Z6382,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z190 u72 72),Z4276,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1287 93),Z5363,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z6598 u64 64) u99 99) u128 128),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z525,Z4566,Z525,Z525⟩,⟨(R u124 Z1443 124),(R Z5773 u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z6855 u64 64) u99 99) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4793 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z6130,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z6430,Z1962,Z1962⟩,Z2840⟩,⟨⟨Z290,Z4333,Z290,Z290⟩,⟨Z1335,Z5418,Z1335,Z1335⟩,⟨(R u45 Z2300 45),Z6664,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u12 Z567 12),(R Z4670 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),Z5986,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨Z929,(R (R Z4812 u8 8) u72 72),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2667,(R Z7688 u99 99),Z2667,Z2667⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R Z5150 u106 106),Z1146,Z1146⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6514,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u103 Z341 103),(R Z4394 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1362,(R Z5474 u106 106),Z1362,Z1362⟩,⟨(R u109 Z2326 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3158⟩,⟨⟨Z671,(R (R Z4756 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1504 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R (R Z7187 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩,⟨⟨Z971,(R (R (R Z4831 u8 8) u72 72) u106 106),Z971,Z971⟩,⟨(R Z1763 u106 106),Z6220,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2749,(R (R (R Z7775 u64 64) u99 99) u128 128),Z2749,Z2749⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1202 24),Z5281,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2073,Z6562,Z2073,Z2073⟩,(R Z2970 u60 60)⟩,⟨⟨(R u12 Z472 12),Z4478,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1410,Z5701,Z1410,Z1410⟩,⟨(R u109 Z2363 109),Z6795,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 Z806 80),(R (R Z4774 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1536 93),Z6080,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),Z7309,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨(R u24 Z996 24),(R (R Z4850 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1828,Z6272,Z1828,Z1828⟩,Z2779,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4002 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1030,Z1030⟩,⟨(R Z1870 u108 108),(R (R Z6398 u64 64) u128 128),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2820⟩,⟨⟨(R u1 Z195 1),(R Z4286 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,Z5376,Z1304,Z1304⟩,⟨(R (R Z2240 u99 99) u108 108),Z6610,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R u124 Z3032 124)⟩,⟨⟨Z551,(R Z4593 u106 106),Z551,Z551⟩,⟨Z1450,(R Z5848 u106 106),Z1450,Z1450⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3375⟩,⟨⟨Z894,(R (R Z4798 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1594 93),Z6138,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,(R (R Z7545 u64 64) u128 128),Z2628,Z2628⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4028 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5078,Z1095,Z1095⟩,⟨Z1971,Z6438,Z1971,Z1971⟩,Z2846⟩,⟨⟨(R Z294 u72 72),Z4348,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1347,(R Z5436 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4690,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1492 93),(R Z5996 u99 99),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩,⟨⟨Z933,(R (R Z4816 u8 8) u72 72),Z933,Z933⟩,⟨Z1723,Z6190,Z1723,Z1723⟩,⟨(R u124 Z2672 124),(R (R Z7722 u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1153 24),Z5193,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2044,(R (R Z6530 u64 64) u128 128),Z2044,Z2044⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u103 Z345 103),Z4418,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1374,Z5550,Z1374,Z1374⟩,⟨(R u45 Z2331 45),Z6720,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1508 29),Z6035,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z7216,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3563⟩,⟨⟨Z983,(R (R Z4836 u8 8) u72 72),Z983,Z983⟩,⟨Z1789,(R (R Z6232 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2762,(R (R (R Z7795 u64 64) u99 99) u128 128),Z2762,Z2762⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4218,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1208 24),Z5308,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2133 u106 106),(R Z6570 u99 99),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2979⟩,⟨⟨Z502,Z4494,Z502,Z502⟩,⟨Z1414,Z5713,Z1414,Z1414⟩,⟨(R u45 Z2385 45),Z6810,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3263⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4779 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),Z6090,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),Z7330,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3618⟩,⟨⟨(R u24 Z1001 24),(R (R Z4855 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z1832 44),Z6280,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2783,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4009 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z4888 u8 8) u72 72) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6410,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2827 103)⟩,⟨⟨Z247,Z4310,Z247,Z247⟩,⟨Z1322,(R Z5383 u106 106),Z1322,Z1322⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6620,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3037⟩,⟨⟨Z557,Z4608,Z557,Z557⟩,⟨(R Z1460 u76 76),Z5954,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u49 Z2492 49),Z6906,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3385⟩,⟨⟨Z907,(R (R Z4802 u8 8) u72 72),Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z6154,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2652 u60 60),Z7578,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4034 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1108 24),Z5091,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2007 103),(R (R Z6448 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u24 Z2853 24)⟩,⟨⟨Z298,Z4362,Z298,Z298⟩,⟨Z1353,Z5444,Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4714,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1496 93),Z6008,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩,⟨⟨Z958,(R (R Z4821 u8 8) u72 72),Z958,Z958⟩,⟨Z1736,(R Z6198 u99 99),Z1736,Z1736⟩,⟨(R u49 Z2682 49),(R Z7733 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4162 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,Z5220,Z1160,Z1160⟩,⟨(R u103 Z2058 103),Z6538,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z434 65),Z4434,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5598,Z1383,Z1383⟩,⟨(R u45 Z2335 45),Z6748,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z724,(R (R Z4766 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1528 93),Z6052,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z7243,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩,⟨⟨Z988,(R (R Z4840 u8 8) u72 72),Z988,Z988⟩,⟨(R u44 Z1820 44),Z6250,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2770,Z3866⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4234,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1216 24),Z5323,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2152 44),(R Z6582 u99 99),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2990⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4516,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1419 12),(R Z5734 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2398 45),Z6831,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3320⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4784 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z6098 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩,⟨⟨Z1005,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1005,Z1005⟩,⟨(R u44 Z1836 44),(R (R Z6292 u64 64) u128 128),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2787,(R (R Z3979 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4013 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R (R Z4893 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,Z2831⟩,⟨⟨(R Z268 u8 8),Z4319,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1328,(R Z5397 u106 106),Z1328,Z1328⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6656,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3043⟩,⟨⟨(R Z561 u76 76),(R Z4651 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),Z5966,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z6927,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3452⟩,⟨⟨Z922,(R (R Z4807 u8 8) u72 72),Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6166 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2660,(R (R Z7596 u64 64) u128 128),Z2660,Z2660⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4046 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z5126,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z6500 u99 99),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,Z2869⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4381,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1357,Z5462,Z1357,Z1357⟩,⟨(R u109 Z2322 109),Z6694,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4752 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z6018,Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩,⟨⟨Z967,(R (R Z4826 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1759 u106 106),Z6210,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2731,(R (R Z7747 u64 64) u128 128),Z2731,Z2731⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4182,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z5268,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2064 103),Z6550,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2946⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨Z1406,Z5616,Z1406,Z1406⟩,⟨(R u45 Z2339 45),Z6756,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z755 80),(R (R Z4770 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),(R Z6068 u99 99),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z7249,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩,⟨⟨Z992,(R (R Z4845 u8 8) u72 72),Z992,Z992⟩,⟨Z1824,(R Z6258 u99 99),Z1824,Z1824⟩,Z2775,Z3875⟩⟩,⟨⟨⟨Z177,Z4262,Z177,Z177⟩,⟨Z1254,Z5343,Z1254,Z1254⟩,⟨(R u44 Z2198 44),(R Z6590 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3017⟩,⟨⟨(R u12 Z518 12),Z4551,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1427 12),(R Z5754 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2412 109),Z6843,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4788 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z6118,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),(R (R Z7387 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩,⟨⟨Z1009,(R (R Z4866 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1857,Z6362,Z1857,Z1857⟩,Z2805,(R (R Z3987 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3994 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,(R (R Z4872 u8 8) u72 72),Z1024,Z1024⟩,⟨(R Z1867 u99 99),Z6386,(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2817⟩,⟨⟨(R Z191 u76 76),Z4277,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1292 93),Z5369,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R (R Z6600 u64 64) u99 99) u128 128),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨Z529,Z4576,Z529,Z529⟩,⟨Z1444,Z5777,Z1444,Z1444⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6857,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4794 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z6132,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R (R (R Z4024 u8 8) u72 72) u106 106),Z35,Z35⟩,⟨(R u93 Z1077 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z6432,Z1963,Z1963⟩,Z2841⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨Z1337,Z5422,Z1337,Z1337⟩,⟨(R u45 Z2303 45),Z6666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4671 u106 106),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6987,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨Z930,(R (R Z4813 u8 8) u72 72),Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6180,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2668 124),(R (R Z7696 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z5161,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z6516,Z2030,Z2030⟩,(R Z2889 u88 88)⟩,⟨⟨(R u103 Z342 103),Z4402,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,Z5475,Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z4757 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z6030,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z7210,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩,⟨⟨Z972,(R (R Z4832 u8 8) u72 72),Z972,Z972⟩,⟨(R Z1786 u39 39),Z6222,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2750,(R (R (R Z7786 u64 64) u99 99) u128 128),Z2750,Z2750⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1203 24),Z5283,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2082 u72 72),Z6564,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u12 Z475 12),(R Z4486 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1411,Z5708,Z1411,Z1411⟩,⟨(R u109 Z2364 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 Z807 80),(R (R Z4775 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z7318,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨Z998,(R (R (R Z4852 u8 8) u72 72) u106 106),Z998,Z998⟩,⟨(R u44 Z1829 44),Z6274,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2780,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4003 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6400 u64 64) u128 128),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u1 Z206 1),(R Z4288 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨(R Z2241 u99 99),Z6612,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u124 Z3033 124)⟩,⟨⟨Z554,(R Z4594 u106 106),Z554,Z554⟩,⟨(R u124 Z1452 124),(R Z5849 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u80 Z2476 80),(R (R Z6877 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3378⟩,⟨⟨Z904,(R (R Z4799 u8 8) u72 72),Z904,Z904⟩,⟨(R u93 Z1595 93),Z6146,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2649 u60 60),(R (R Z7556 u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4030 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),Z5079,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1972,Z6440,Z1972,Z1972⟩,(R u24 Z2847 24)⟩,⟨⟨(R Z295 u72 72),Z4350,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1348,Z5438,Z1348,Z1348⟩,⟨(R u109 Z2315 109),Z6674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨(R u12 Z579 12),Z4691,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1493 93),Z5998,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩,⟨⟨Z934,(R (R Z4817 u8 8) u72 72),Z934,Z934⟩,⟨Z1733,Z6192,Z1733,Z1733⟩,⟨Z2673,(R (R Z7726 u64 64) u128 128),Z2673,Z2673⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4143,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),Z5213,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2047,(R (R Z6532 u64 64) u128 128),Z2047,Z2047⟩,Z2893⟩,⟨⟨(R u103 Z346 103),Z4422,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1376,(R Z5552 u106 106),Z1376,Z1376⟩,⟨(R u45 Z2332 45),Z6721,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3201⟩,⟨⟨(R u80 Z712 80),(R (R Z4762 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),Z6038,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z7219,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3564⟩,⟨⟨Z984,(R (R Z4837 u8 8) u72 72),Z984,Z984⟩,⟨(R Z1791 u39 39),Z6238,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2764,(R (R Z7807 u64 64) u128 128),Z2764,Z2764⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1210 24),Z5313,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2147 44),(R Z6572 u99 99),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z506 u76 76),Z4506,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1415,Z5715,Z1415,Z1415⟩,⟨(R u45 Z2386 45),Z6812,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4780 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),Z6092,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3619⟩,⟨⟨(R u24 Z1002 24),(R (R Z4857 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z1833 44),Z6282,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2784,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4010 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),(R (R Z4889 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6412,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2828⟩,⟨⟨Z255,Z4314,Z255,Z255⟩,⟨Z1323,Z5386,Z1323,Z1323⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6624,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3038⟩,⟨⟨Z558,Z4618,Z558,Z558⟩,⟨(R u29 Z1473 29),Z5956,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),Z6907,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3390⟩,⟨⟨Z908,(R (R Z4803 u8 8) u72 72),Z908,Z908⟩,⟨(R u80 Z1638 80),Z6156,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2653 u60 60),Z7580,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4036 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),Z5093,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2012 103),Z6494,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z299 u72 72),Z4366,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,Z5454,Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3105⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4718,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1497 93),Z6010,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z7118,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨Z959,(R (R Z4822 u8 8) u72 72),Z959,Z959⟩,⟨Z1737,(R Z6200 u99 99),Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R Z7735 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4163 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,Z5223,Z1186,Z1186⟩,⟨(R u103 Z2059 103),Z6540,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z441 65),(R Z4442 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5608,Z1394,Z1394⟩,⟨(R u45 Z2336 45),Z6753,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z745 u16 16),(R (R Z4767 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z6058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z7245,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3574⟩,⟨⟨Z989,(R (R (R Z4842 u8 8) u72 72) u106 106),Z989,Z989⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,Z2771,Z3868⟩⟩,⟨⟨⟨Z141,Z4246,Z141,Z141⟩,⟨(R u24 Z1219 24),Z5325,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2156,(R Z6584 u99 99),Z2156,Z2156⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z510 u106 106),(R Z4526 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u12 Z1421 12),(R Z5736 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2409 109),Z6833,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3321⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4785 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z6100 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨(R u24 Z1006 24),(R (R Z4862 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,Z6350,Z1837,Z1837⟩,Z2789,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4014 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6420,Z1940,Z1940⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z270 u8 8),Z4322,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1329,(R Z5399 u106 106),Z1329,Z1329⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6658,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3044⟩,⟨⟨(R Z562 u76 76),(R Z4654 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),Z5974,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2499 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3454⟩,⟨⟨Z923,(R (R Z4808 u8 8) u72 72),Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6168 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2662 124),(R (R (R Z7604 u64 64) u99 99) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4047 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z5138,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6504,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,Z2872⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4384,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4753 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z6020,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z7175,Z2522,Z2522⟩,Z3501⟩,⟨⟨Z968,(R (R Z4827 u8 8) u72 72),Z968,Z968⟩,⟨(R Z1760 u106 106),Z6212,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2734,(R (R Z7758 u64 64) u128 128),Z2734,Z2734⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4186,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R Z5270 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2067,Z6554,Z2067,Z2067⟩,Z2964⟩,⟨⟨(R u12 Z460 12),Z4466,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1407,Z5653,Z1407,Z1407⟩,⟨(R u109 Z2357 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z756 80),(R (R Z4771 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),Z6070,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3593⟩,⟨⟨Z993,(R (R Z4847 u8 8) u72 72),Z993,Z993⟩,⟨Z1825,(R Z6260 u99 99),Z1825,Z1825⟩,Z2776,Z3876⟩⟩,⟨⟨⟨Z183,Z4265,Z183,Z183⟩,⟨(R u29 Z1255 29),Z5353,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2199 44),(R Z6592 u99 99),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3018⟩,⟨⟨(R u12 Z519 12),Z4553,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1430 12),Z5757,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4789 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z6120,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩,⟨⟨Z1017,(R (R Z4867 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1860,(R Z6366 u99 99),Z1860,Z1860⟩,(R Z2810 u39 39),(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3996 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R (R Z4874 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z1868 u99 99) u108 108),Z6390,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,Z2818⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4278,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z5373,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2238 u108 108),Z6606,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3030 124)⟩,⟨⟨Z531,Z4584,Z531,Z531⟩,⟨(R u124 Z1446 124),Z5788,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2424 109),Z6858,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4795 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z6134 u99 99),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4026 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z6434,Z1966,Z1966⟩,Z2843⟩,⟨⟨Z292,Z4336,Z292,Z292⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨(R u45 Z2312 45),Z6668,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u12 Z573 12),Z4678,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨Z931,(R (R Z4814 u8 8) u72 72),Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2669 124),(R (R (R Z7704 u64 64) u99 99) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R Z5174 u106 106),Z1148,Z1148⟩,⟨Z2041,Z6518,Z2041,Z2041⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨Z343,Z4408,Z343,Z343⟩,⟨Z1369,(R Z5493 u106 106),Z1369,Z1369⟩,⟨Z2329,(R (R Z6712 u64 64) u128 128),Z2329,Z2329⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z4758 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z6032,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z7212,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3546⟩,⟨⟨Z979,(R (R Z4833 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1787 u39 39),Z6226,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2754,(R (R (R Z7790 u64 64) u99 99) u128 128),Z2754,Z2754⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1205 24),(R Z5294 u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2121 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z2973 124)⟩,⟨⟨Z478,(R Z4487 u106 106),Z478,Z478⟩,⟨Z1412,(R Z5710 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2365 109),Z6807,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),Z6086,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R (R Z7319 u64 64) u128 128),Z2575,Z2575⟩,Z3615⟩,⟨⟨Z999,(R (R Z4853 u8 8) u72 72),Z999,Z999⟩,⟨Z1830,Z6276,Z1830,Z1830⟩,Z2781,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4006 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1035,Z1035⟩,⟨(R u109 Z1905 109),Z6406,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2822⟩,⟨⟨(R u65 Z221 65),Z4294,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z5380,Z1316,Z1316⟩,⟨(R u44 Z2243 44),Z6616,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 Z3034 124)⟩,⟨⟨Z555,Z4602,Z555,Z555⟩,⟨(R u124 Z1454 124),Z5930,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6882 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3382⟩,⟨⟨Z905,(R (R Z4800 u8 8) u72 72),Z905,Z905⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,⟨(R Z2650 u60 60),(R (R Z7560 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4031 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1099 24),Z5087,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1974,Z6444,Z1974,Z1974⟩,(R u24 Z2850 24)⟩,⟨⟨(R Z296 u72 72),Z4354,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,Z5439,Z1349,Z1349⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4702,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1494 93),Z6000,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z7042,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩,⟨⟨Z936,(R (R (R Z4819 u8 8) u72 72) u106 106),Z936,Z936⟩,⟨Z1734,Z6194,Z1734,Z1734⟩,⟨(R u124 Z2674 124),(R (R Z7729 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3811⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,⟨(R u24 Z1155 24),(R Z5215 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6534 u99 99),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z347 u72 72),Z4426,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1380,(R Z5568 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2333 45),Z6723,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z714,(R (R Z4763 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1510 29),Z6046,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),Z7224,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩,⟨⟨Z985,(R (R Z4838 u8 8) u72 72),Z985,Z985⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨Z2768,(R (R Z7847 u64 64) u128 128),Z2768,Z2768⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4226 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1212 24),Z5317,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2150 44),(R Z6578 u99 99),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z2985 124)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4510,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u12 Z1416 12),(R Z5718 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2394 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4782 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),Z6094,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z7343,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨Z1003,(R (R Z4858 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1834,Z6284,Z1834,Z1834⟩,Z2785,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4011 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),(R (R Z4890 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,(R Z6414 u99 99),Z1924,Z1924⟩,(R u103 Z2829 103)⟩,⟨⟨Z256,Z4316,Z256,Z256⟩,⟨Z1324,Z5388,Z1324,Z1324⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z6628 u64 64) u128 128),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3041⟩,⟨⟨(R Z559 u76 76),Z4620,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),Z5958,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2495 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3434⟩,⟨⟨Z920,(R (R Z4804 u8 8) u72 72),Z920,Z920⟩,⟨(R u80 Z1644 80),Z6158,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2654 u60 60),Z7582,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4042 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R u103 Z2013 103),Z6496,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u24 Z2859 24)⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨Z1355,(R Z5457 u106 106),Z1355,Z1355⟩,⟨(R u109 Z2320 109),Z6690,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4730,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z6012,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨Z960,(R (R Z4824 u8 8) u72 72),Z960,Z960⟩,⟨Z1750,Z6202,Z1750,Z1750⟩,⟨(R u113 Z2713 113),(R (R (R Z7740 u64 64) u99 99) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4167,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z5225,Z1193,Z1193⟩,⟨(R u103 Z2061 103),Z6546,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z447 65),Z4446,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z5610 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2337 45),Z6754,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3209⟩,⟨⟨(R Z747 u16 16),(R (R Z4768 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),Z6062,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R u24 Z990 24),(R (R Z4843 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1822,Z6254,Z1822,Z1822⟩,Z2773,Z3873⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4250,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1223 24),Z5330,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2189,(R Z6586 u99 99),Z2189,Z2189⟩,Z2999⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4530,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1424,(R Z5737 u106 106),Z1424,Z1424⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6838 u64 64) u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3326⟩,⟨⟨Z830,(R (R Z4786 u8 8) u72 72),Z830,Z830⟩,⟨(R u29 Z1568 29),Z6106,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),(R (R (R Z7369 u64 64) u99 99) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3637⟩,⟨⟨(R u24 Z1007 24),(R (R Z4863 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1838 44),Z6358,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2796,(R (R Z3983 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4016 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,(R (R Z4896 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,(R u103 Z2833 103)⟩,⟨⟨Z281,Z4326,Z281,Z281⟩,⟨Z1330,(R Z5401 u106 106),Z1330,Z1330⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6660,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3051⟩,⟨⟨(R Z563 u76 76),(R Z4658 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),Z5978,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z6954,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩,⟨⟨Z926,(R (R Z4809 u8 8) u72 72),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6170,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2663 124),(R (R Z7626 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z5139,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2027 103),Z6510,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2878⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4386,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨(R u109 Z2324 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4754 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z6022,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z7177,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩,⟨⟨Z969,(R (R Z4828 u8 8) u72 72),Z969,Z969⟩,⟨Z1761,Z6214,Z1761,Z1761⟩,⟨Z2736,(R (R Z7762 u64 64) u128 128),Z2736,Z2736⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4187,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z5273,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2068,Z6558,Z2068,Z2068⟩,Z2965⟩,⟨⟨Z466,Z4470,Z466,Z466⟩,⟨Z1408,Z5666,Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z6768,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z758 80),(R (R Z4772 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1534 93),Z6072,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R Z7257 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3595⟩,⟨⟨(R u24 Z994 24),(R (R Z4848 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u44 Z1826 44),Z6264,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2777,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4266,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5357,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z6594 u99 99),Z2209,Z2209⟩,(R Z3023 u60 60)⟩,⟨⟨(R u12 Z522 12),Z4556,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1440,(R Z5768 u106 106),Z1440,Z1440⟩,⟨(R u109 Z2420 109),(R Z6848 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4790 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),Z6126,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩,⟨⟨Z1018,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1018,Z1018⟩,⟨Z1863,(R Z6368 u99 99),Z1863,Z1863⟩,(R Z2813 u39 39),(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27168 ok27168)
