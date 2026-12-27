import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s31792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 57349) (lf 57349)) (node (lf 7046750245) (lf 1135012667535679552) (lf 7046750245) (lf 7046750245)) (node (lf 8412670172895966150788) (lf 9298239977124063477814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1130522267685158992) (lf 15638241445) (lf 15638241445))) (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 1135006070465789968) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 1130481581190922252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 5534662810227242549260) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851336) (lf 548880) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772796967) (lf 117659824472116) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 1062934734143586324) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 891809492772634638) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312397) (lf 864776894858919964) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 1008892086894460956) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 9002902910864219226148) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3506477) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1080980466318344259) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564253833) (lf 9298122900026426048596) (lf 14564253833) (lf 14564253833)) (node (lf 7986798631) (lf 1062977065811017832) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275027628) (lf 95667980976156) (lf 131953275027628) (lf 131953275027628)) (node (lf 5436448785) (lf 936833944040112140) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 7674584201973245181964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645553156114) (lf 138549404860432) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1044920335768289302) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 7674584206371291693076) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140077751713934) (lf 918821190502998046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 138004548419692) (lf 1040479) (lf 1040479)) (node (lf 8523849825) (lf 7674674288259443916838) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 131954482593904) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874766020744) (lf 698136016694919176) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16175145191) (lf 1130538762775740532) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 3244397) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1130494775464869902) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268718) (lf 8560226075896518934540) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 47830836371475) (lf 12080930868) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 138552827412566) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 891802894427799588) (lf 761931) (lf 761931)) (node (lf 13798732086116386258998) (lf 936845489583292438) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1368227) (lf 1080958479508570156) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 9298239971626505338924) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1130531062167699512) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 972891880533196880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1543626759) (lf 1543626759)) (node (lf 34637770711055) (lf 1032208) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 1130512367248523272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 7674584199774221926408) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3154370575) (lf 3342711) (lf 3154370575) (lf 3154370575)) (node (lf 134702322573477) (lf 138550008840236) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 1098963530759962638) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 6789140487533087719438) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 15033172035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 8264925057125391384604) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 828753594659684379) (lf 2056395) (lf 2056395)) (node (lf 16443580633) (lf 1044931881579905060) (lf 16443580633) (lf 16443580633))) (node (node (lf 1368103) (lf 1135006073083625524) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 7896125296833490157620) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130537660042870852) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 8707836094666878156880) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548871) (lf 3473695) (lf 548871) (lf 548871)) (node (lf 3825508361) (lf 954875276826345539) (lf 3825508361) (lf 3825508361)) (node (lf 14430036103) (lf 8855401031261475225664) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 1130533262801600592) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188959098322862084) (lf 3408215) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131404458745999) (lf 954868679756480528) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747527) (lf 1130485979237498892) (lf 7449747527) (lf 7449747527)) (node (lf 132507057823917) (lf 792714907673067532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 98966985670672) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 12080627764) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1130537656821645332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1071953477867782158) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414155484147122316) (lf 954848888547205148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 7895990176750040891422) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 138001058758712) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 8707800041680603316260) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 11068316684945203691532) (lf 116561319805012) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027366537) (lf 1135023662786642004) (lf 14027366537) (lf 14027366537)) (node (lf 15638257863) (lf 1130537662458789992) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 3691421747) (lf 112160655638556) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1130522263121756172) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 7305658327697637818380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670547) (lf 8456265744) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 117661435084876) (lf 135801968418983) (lf 135801968418983)) (node (lf 189122443157590) (lf 1130534358420930582) (lf 189122443157590) (lf 189122443157590)) (node (lf 16980549845) (lf 936845489449074708) (lf 16980549845) (lf 16980549845))) (node (node (lf 15101075613) (lf 1134996726899245086) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 138005085290612) (lf 15101321375) (lf 15101321375)) (node (lf 8523620417) (lf 8781587019075087368230) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 10603446288) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 698140414741495816) (lf 15772262603) (lf 15772262603)) (node (lf 1908965) (lf 7674476113383164837896) (lf 1908965) (lf 1908965))) (node (node (lf 918828891447050372) (lf 3408241) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 131951999451166) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1130511268139532302) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 9076861010750892507148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044238822162438) (lf 12885450816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 15033417824) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 936838890701586468) (lf 1827037) (lf 1827037)) (node (lf 16577880279) (lf 9076861016248450646038) (lf 16577880279) (lf 16577880279))) (node (node (lf 3557138469) (lf 918829992434565166) (lf 3557138469) (lf 3557138469)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 942115) (lf 1130534360702631992) (lf 942115) (lf 942115)) (node (lf 3514795) (lf 1071984266475061352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 11142328842320922066958) (lf 1080949679992307728) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939107644646129676) (lf 1130522262853320712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429613) (lf 7674593206973476683784) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206178758790) (lf 3391869) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859493557) (lf 105564793733166) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406084) (lf 1130493676355878932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 7969732108252646506510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286299) (lf 16107724912) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 810733703289798684) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 135256306680024) (lf 1107982276363206692) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 30239724199943) (lf 1008906383028650038) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 963869284760207412) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 972886381565771846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 8781695128555888640080) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1080976073842098252) (lf 1400875) (lf 1400875)) (node (lf 14027382981) (lf 9298239982621621616704) (lf 14027382981) (lf 14027382981)) (node (lf 7449944167) (lf 1044953871208480856) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3277145) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 112158642372624) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449665551) (lf 1130494775330652172) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590605) (lf 8781316788803793485836) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 105557613084688) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 123157516910646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 96767426347030) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329169461) (lf 8560181040999756775438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399830) (lf 1080949679992627228) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 9297969747952281223198) (lf 8389107757) (lf 8389107757)) (node (lf 9298167940976408625308) (lf 138001998282822) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054572732) (lf 8781623046772594769956) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856010252) (lf 1080987068958376032) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638143185) (lf 1080981566769725526) (lf 15638143185) (lf 15638143185)) (node (lf 16040911015) (lf 1099008061853302892) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7717969971) (lf 131951865233436) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078755344) (lf 1130533258238197772) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7449960495) (lf 828759097855115276) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 13691240524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 96768029392923) (lf 14564384981) (lf 14564384981)) (node (lf 16443416757) (lf 9076734914359372414996) (lf 16443416757) (lf 16443416757))) (node (node (lf 123158188507292) (lf 819749701120606252) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523358271) (lf 8265060173910305767468) (lf 8523358271) (lf 8523358271)) (node (lf 6510288977) (lf 1130511270958104632) (lf 6510288977) (lf 6510288977)) (node (lf 7584096321) (lf 1062950678941237304) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 12214255632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 1130494775062216712) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 6124958618387998687240) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 98967589650476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 972862741193359374) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913489) (lf 6051207674188580175886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 13691805772) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 6420178592157042720796) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 16577650871) (lf 7674593222366639472676) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229502117) (lf 95668451393582) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 8265060175009817395246) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 1130517868833275972) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 8781695115361749106744) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510351) (lf 1080950779503951888) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1130533257969762312) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630956) (lf 1044931879700856840) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95668115988614) (lf 3539325) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 123156980039726) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 138000521658388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 792724803412082702) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 7822338307344378200092) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 972868789379727398) (lf 6241820749) (lf 6241820749)) (node (lf 135255501242552) (lf 7305793448880598712356) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 127005338427527) (lf 918839882200670272) (lf 127005338427527) (lf 127005338427527)) (node (lf 55531042086981) (lf 8265006136212335362102) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181)) (node (lf 3277079) (lf 9076861061328427384936) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 112163273293900) (lf 11611234443) (lf 11611234443)) (node (lf 14564335815) (lf 963882478899740748) (lf 14564335815) (lf 14564335815)) (node (lf 7986864231) (lf 1071975468972752984) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849709) (lf 131949851967504) (lf 132503030849709) (lf 132503030849709)) (node (lf 12322920488879004368910) (lf 1130504670935449612) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9298240007368016167116) (lf 8559964867118130970636) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801122323) (lf 116553870237712) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 112163071557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1130511268676403222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781667380) (lf 8781695092272004923406) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12819095703) (lf 89620667678748) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 8855401012569777553438) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 138003206242392) (lf 6510338079) (lf 6510338079)) (node (lf 69826975227999) (lf 936845490657034278) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 123158389571680) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874766020804) (lf 1135039055949430896) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076870068535266164902) (lf 1099009161364930670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093899) (lf 3228009) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 698139315632504846) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 1062946278478807052) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087049461892) (lf 11544059948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 138552693194836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 1130504672546062372) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 7674584207470803320854) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 918841537910636588) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 963864886713696300) (lf 4228243487) (lf 4228243487)) (node (lf 15101272273) (lf 1130517868027969592) (lf 15101272273) (lf 15101272273)) (node (lf 3219847) (lf 1071964475265761348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 14362001424) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1130504670667014152) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 8781316786604770230280) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080514063) (lf 3211639) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025198314593222676) (lf 116559775957036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 1062934733740933134) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 7674521152677973508110) (lf 7584194641) (lf 7584194641))) (node (node (lf 963857191810515078) (lf 14228676692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007679) (lf 711654511487467548) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 1130537657895387172) (lf 1826971) (lf 1826971)) (node (lf 16577896633) (lf 882802294994272292) (lf 16577896633) (lf 16577896633))) (node (node (lf 1026919682631049378) (lf 1008905279020367907) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559217) (lf 9298167915131978907694) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 1062957274601717828) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 8560226107782356140102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 1080959575597105168) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1130537656016338952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 8560117987306438590472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898505) (lf 3473791) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 100067638165556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 1130517865612050452) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085497268139327664) (lf 8560036925811680657422) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10478164980977407000588) (lf 1597566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056363) (lf 9298113862040845713436) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1062940781927301158) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 7969885242734605287460) (lf 1040507) (lf 1040507))) (node (node (lf 1035927981061849222) (lf 1080969474624847936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940565910645915652) (lf 963870384271835190) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 1098987171132375110) (lf 7852564517) (lf 7852564517)) (lf 3391773))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 3825524745) (lf 1135014321366990912) (lf 3825524745) (lf 3825524745)) (node (lf 1630279) (lf 7822338327135587500096) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1044949473161969744) (lf 16443613413) (lf 16443613413))) (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 98964502642704) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 698139315498287116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 6051171644292049518604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250834952) (lf 85766403489808) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772698647) (lf 123157382692916) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1130533258775068692) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662515) (lf 936845489046421518) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684861589) (lf 918823944650850332) (lf 12684861589) (lf 12684861589)) (node (lf 4362575917) (lf 7895981169550786134046) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130538757541249062) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 9076689887159191650340) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3522861) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1080980471888609364) (lf 1417261) (lf 1417261)) (node (lf 15637995657) (lf 963886876946251860) (lf 15637995657) (lf 15637995657)) (node (lf 6912794663) (lf 1130533264412213352) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 131954281685166) (lf 98966515908636) (lf 131954281685166) (lf 131954281685166)) (node (lf 7584096337) (lf 1130517865075179532) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007367613317292) (lf 8707601870102859120652) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182981059645083369476) (lf 138546787147792) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 138551351017536) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1130531059885998102) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662517) (lf 8781388850795878055956) (lf 16443662517) (lf 16443662517))) (node (node (lf 12953313437) (lf 954849988058832926) (lf 12953313437) (lf 12953313437)) (node (lf 12684992669) (lf 8264952087519248678956) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 130853696135278) (lf 778271) (lf 778271)) (node (lf 8523849793) (lf 8560118003799113007142) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 138549404876924) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044953874766004360) (lf 1130481580922486792) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1908967) (lf 6051162634893771505672) (lf 1908967) (lf 1908967))) (node (node (lf 112711552966797) (lf 3162479) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 116558836432926) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 96767426281486) (lf 16309199059) (lf 16309199059)) (node (lf 131957436235950) (lf 8707800028486463782924) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 47832447049751) (lf 12215148598) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 14362329174) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1130512369127571492) (lf 778315) (lf 778315)) (node (lf 13798700558169410289718) (lf 972874286602321942) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1400995) (lf 1080971124496269356) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 1080958477025542188) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1062950677531951160) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 1044949474571255888) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 864776894657298448) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 936833943771676680) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 8560027915313891016712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322573461) (lf 11543756844) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 1107970730014720014) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 7231862345302922264590) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 237595) (lf 15033983072) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 7822230220953321111580) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 828753601303609382) (lf 1663131) (lf 1663131)) (node (lf 16443580601) (lf 1062946280089419812) (lf 16443580601) (lf 16443580601))) (node (node (lf 3691372583) (lf 98966986276916) (lf 3691372583) (lf 3691372583)) (node (lf 614467) (lf 8855392017465150701620) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1107993268392067099) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 8781623070961850581072) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 155659) (lf 155659)) (node (lf 7046897701) (lf 1008918479804039244) (lf 7046897701) (lf 7046897701)) (node (lf 15503777927) (lf 963875881829974080) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1130534362313244752) (lf 16443547813) (lf 16443547813))) (node (node (lf 9195012228) (lf 3424599) (lf 9195012228) (lf 9195012228)) (node (lf 7010555477762724118670) (lf 954875276826345488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436399631) (lf 738667307118845964) (lf 5436399631) (lf 5436399631)) (node (lf 139104396091597) (lf 6789068428839538032652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5570207763) (lf 98960543219728) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 112162400469046) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 1130538756333289492) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 8560117990604973473806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 963856087936163868) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 8264925058224903012382) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 107763951951940) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 8781587017975575740452) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 117656200593475) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638143173) (lf 8855446079352376918102) (lf 15638143173) (lf 15638143173)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 3557187603) (lf 116558702215196) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395921) (lf 1044920335097200652) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 7674593209172499939340) (lf 8523751535) (lf 8523751535))) (node (node (lf 99516339626117) (lf 13087260688) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 123158993305676) (lf 135801968418967) (lf 135801968418967)) (node (lf 189122443157588) (lf 1130537656955863062) (lf 189122443157588) (lf 189122443157588)) (node (lf 16980549813) (lf 1071953478270435348) (lf 16980549813) (lf 16980549813))) (node (node (lf 12886196380) (lf 1134993975838007326) (lf 12886196380) (lf 12886196380)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 135251742646390) (lf 14967038111) (lf 14967038111)) (node (lf 8389533793) (lf 8781695105466144456742) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 11543085072) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1130485978969063432) (lf 13758980235) (lf 13758980235)) (node (lf 1974505) (lf 8559919828922833928200) (lf 1974505) (lf 1974505))) (node (node (lf 918828892453707914) (lf 3457393) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 138549069316126) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1130512367651176462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211053) (lf 6051198666989325418510) (lf 7584211053) (lf 7584211053))) (node (node (lf 10256777044239291965446) (lf 13087801408) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 138554572243056) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1130517866685792292) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 792724804888477732) (lf 16577880247) (lf 16577880247))) (node (node (lf 6778363941) (lf 1008901984982138926) (lf 6778363941) (lf 6778363941)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 1099005864239333480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 1134992876326060048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114897932) (lf 1044920334828765192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930162339885) (lf 8560036922513145774088) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 86871016292486) (lf 3416479) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973625493) (lf 112161863598126) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 747682760227078164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 8560027918612425900046) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302683) (lf 16912449571) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 8264961085922410414108) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 891803996086911014) (lf 6510321741) (lf 6510321741)) (node (lf 135256306679992) (lf 7305739405685070168100) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 8855446060660679245876) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8781713142954398154832) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1135019267223158860) (lf 3154485291) (lf 3154485291)) (node (lf 14564253893) (lf 8265096220299510841420) (lf 14564253893) (lf 14564253893)) (node (lf 7986815079) (lf 1130531064315183192) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033287691) (lf 3293529) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 116556688949264) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407054918) (lf 96767426265100) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127590573) (lf 6124994649384040972300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 112161125400592) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 131953610063926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 138000521674774) (lf 135804116066455) (lf 135804116066455)) (node (lf 64328208916533) (lf 8560226076996030562318) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10551960982613777399822) (lf 1080971123422527516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 8264961087021922041886) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 114361021718608) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 8781695104366632828964) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1135030262339436640) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335753) (lf 1135024762298269782) (lf 14564335753) (lf 14564335753)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 3342691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 138548935098396) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1071941932861472780) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 891809492638416908) (lf 8523735087) (lf 8523735087))) (node (node (lf 810733704834072708) (lf 13087506460) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 117661971955796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 96768030367780) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461493) (lf 9076861015148939018260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15033958558) (lf 864785697394393132) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 891813891691561016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 1071957878195994680) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 12885426192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 96767426232328) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 792711608869699592) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204107) (lf 3277173) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593337380) (lf 100067101294636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1130522263255973902) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211025) (lf 6124994650483552600078) (lf 7584211025) (lf 7584211025))) (node (node (lf 118208171532423) (lf 14227767331) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 6641539521041959993372) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 8560036937906308562980) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692565637) (lf 819754099167117364) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575601) (lf 918829989951537198) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1130522266879852612) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 9076861034940148318264) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221931) (lf 1134993975837704208) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960662733) (lf 1071941932593037320) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 1071953477465128968) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 3359103) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 131953073193006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 828747553519894548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587504) (lf 6789149494732342476814) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537050976269) (lf 1032227) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466523) (lf 8265060165114212745244) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1130522264866586662) (lf 8389369941) (lf 8389369941)) (node (lf 134155989614776) (lf 7674728330355460833316) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 819750800901554310) (lf 954868679756505152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565911115702338) (lf 7896125297933001785398) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117)) (node (lf 3293463) (lf 9076870070726705397868) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 963886874261880867) (lf 15772000427) (lf 15772000427)) (node (lf 15638077639) (lf 8855446073854818779212) (lf 15638077639) (lf 15638077639)) (node (lf 7449927751) (lf 1130534362850115672) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607919) (lf 138546921832464) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 1130511268005314572) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 792723703766220812) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 123156241842192) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 116561118134336) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 891797948437413910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724904574675183108148) (lf 9076861011850404134926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14966579351) (lf 85770363232284) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 9298167906335885885470) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 127555161251944) (lf 778327) (lf 778327)) (node (lf 69826975227967) (lf 1044931881714122790) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 1135039058432458864) (lf 103915728511141) (lf 103915728511141)) (node (lf 972891882010476680) (lf 138002668584987) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1908841) (lf 1130537662861443182) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 3260777) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 98966650126366) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430988) (lf 698140415144149006) (lf 131956429430988) (lf 131956429430988)) (node (lf 131957436268774) (lf 7674674273965792755724) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7822230220957683957892) (lf 11543273516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 14228111444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 882795697320525860) (lf 15101272277) (lf 15101272277)) (node (lf 69826975031351) (lf 792724803948953622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 352291) (lf 954857684640227372) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 8855446056262632734764) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976714764496) (lf 972878684984377400) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260675) (lf 936857585956028486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 15033171984) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 882790748243132424) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 6125057697579801018376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3252619) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 1130533258372415502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 8559964868217642598414) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870386419851410) (lf 14362632278) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 8264916049926136627228) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 96768164585510) (lf 1728715) (lf 1728715)) (node (lf 16577798361) (lf 891809494249029668) (lf 16577798361) (lf 16577798361))) (node (node (lf 1026915284114751620) (lf 1008905283517022260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953526449) (lf 1008901982499110958) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 8781623065464292442182) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 105015240155279) (lf 1135002771930857488) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1107970729612066824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 8560226073697495678984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 105565196386356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 1130522263658627092) (lf 52232775720983) (lf 52232775720983)) (node (lf 1990771) (lf 8781397854696597929998) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 774708756574732316) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056347) (lf 963856090620674076) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1130533259983028262) (lf 8389369885) (lf 8389369885)) (node (lf 1007731) (lf 8560181053094384680996) (lf 1007731) (lf 1007731))) (node (node (lf 8486322024707295297670) (lf 1080969471201927232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295867589) (lf 8855446061760190873654) (lf 14295867589) (lf 14295867589)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549)) (lf 3440925))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 286725) (lf 286725)) (node (lf 7046897703) (lf 105564056043584) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504384708614) (lf 8265060184905422045248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 1130531063778312272) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140924423) (lf 3473749) (lf 1140924423) (lf 1140924423)) (node (lf 131403384971407) (lf 963870381587218448) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449747531) (lf 666609718919331852) (lf 7449747531) (lf 7449747531)) (node (lf 139104396091621) (lf 792711609138135052) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 86865915133968) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 131953475846196) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1071941933398343700) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 972874286065451022) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832345237) (lf 918820090991370268) (lf 14832345237) (lf 14832345237)) (node (lf 4362575901) (lf 8264916051025648255006) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 101166881374235) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 7969930278730879074340) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 1135023667417153620) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564335813) (lf 8855446078252865290324) (lf 14564335813) (lf 14564335813)) (node (lf 16040927463) (lf 1071984265065775208) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740152582155) (lf 3408225) (lf 24740152582155) (lf 24740152582155)) (node (lf 131954281685164) (lf 100066027552796) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510223377) (lf 972854491231772684) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 792724803277864972) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553156100) (lf 138551552344080) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802102669463) (lf 12885934144) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977364) (lf 1062934734277804054) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139104664576181) (lf 6789149498030877360148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15100797085) (lf 1080950779504255006) (lf 15100797085) (lf 15100797085)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 138004682637422) (lf 8523603999) (lf 8523603999)) (node (lf 8523751521) (lf 7674737338654227218470) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 138551552360572) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 698139315229851656) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 6124949611188743929864) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907278172292) (lf 3285391) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 29140480991253) (lf 117658348077086) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 828747553117241358) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 8781587004781436207116) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256632915856606773254) (lf 12214362166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362543157) (lf 131956428636256) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 936838887815544859) (lf 680011) (lf 680011)) (node (lf 13798732086115580952630) (lf 1107982275423682582) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 1135001672554086444) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 1130533261190987832) (lf 843811) (lf 843811)) (node (lf 3449251) (lf 1071975470382039128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 918820090991050768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827885064449117683724) (lf 1130517864806744072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 792724803009429512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 98967723868206) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1130485979774369812) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 7305649321597894688782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253979) (lf 16107462768) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 8264952078723155656732) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130504672680280102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443449529) (lf 1071953479344177188) (lf 16443449529) (lf 16443449529))) (node (node (lf 3154436103) (lf 963870386754863158) (lf 3154436103) (lf 3154436103)) (node (lf 680003) (lf 9298113875234985246772) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130538759554515012) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 9076770976141740277840) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 1080976071694614604) (lf 7046733833) (lf 7046733833)) (node (lf 127008023044231) (lf 8855446067257749012544) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3178841) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1080976068271767568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005647) (lf 738675560435449868) (lf 6376005647) (lf 6376005647)) (node (lf 139104396091565) (lf 7231790286609372577804) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 100066497314832) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 738675561106538518) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 8781478919489890746382) (lf 2007157) (lf 2007157))) (node (node (lf 10551816850382935736334) (lf 1008892084880957468) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 9297942726354516951070) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 138001864065092) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703836) (lf 9002947946860493013028) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1089541) (lf 3522863) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 117660831432790) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564237449) (lf 1008923972731666518) (lf 14564237449) (lf 14564237449)) (node (lf 16577847527) (lf 1071986464089030764) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 7717953587) (lf 117658213859356) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418129) (lf 1130531059214909452) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 7969741114352389636108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670533) (lf 10469269532) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 131955086458956) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 747687708499165220) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547861) (lf 8781478922788425629716) (lf 16443547861) (lf 16443547861))) (node (node (lf 15033680028) (lf 89620801896478) (lf 15033680028) (lf 15033680028)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 123160269340830) (lf 138005219508342) (lf 123160269340830) (lf 123160269340830)) (node (lf 8389533761) (lf 9076861025044543668262) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 11677319184) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 738675560167014408) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 5534662808028219293704) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 10604232734) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 936833944174329870) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 792714907807285262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84023517546408279781031942) (lf 13691543628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 16107159664) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 972867689868099620) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 6789149506826970382372) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414894044026257412) (lf 1080959579020197934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 7822338317239982850094) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1130538758749208632) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 1108015262517346412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 85770362912784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871693) (lf 1130531058946473992) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 828759097586679816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 3441021) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025317) (lf 116559910174766) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1130494775867523092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 8781388847497343172622) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 16912769148) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 7896071240443822080028) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1130512369261789222) (lf 8389402717) (lf 8389402717)) (node (lf 135256306548920) (lf 7674674287159932289060) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 100617059360903) (lf 100066497904694) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 9076861048134287851600) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 7181017131) (lf 1135019269370642508) (lf 7181017131) (lf 7181017131)) (node (lf 15637995717) (lf 9298113888429124780108) (lf 15637995717) (lf 15637995717)) (node (lf 7047274567) (lf 1062968269717995608) (lf 7047274567) (lf 7047274567))) (node (node (lf 80396297311661228071944203) (lf 3342681) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 1135030259721961488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423588385046542) (lf 138000521592844) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 130307497500845) (lf 792716007184711692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161436819) (lf 112155286855696) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 828747553654112278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798484) (lf 8781587005880947834894) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86441664369572064459407374) (lf 1134996726765027356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 9297978755151535980574) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 138002669371472) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 9076861023945032040484) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1135030264486920288) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077577) (lf 9298240000213807661152) (lf 15638077577) (lf 15638077577)) (node (lf 16577781927) (lf 1108015261108060268) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 10470015004) (lf 12148170899) (lf 12148170899)) (node (lf 16174948557) (lf 1130534357749841932) (lf 16174948557) (lf 16174948557)) (node (lf 110621361578709332567834670) (lf 936845488912203788) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954848892909928580) (lf 10940039198) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 123159530176596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 138000521789476) (lf 15101272279) (lf 15101272279)) (node (lf 139104664330421) (lf 792723704437309462) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033958556) (lf 918828892922937388) (lf 15033958556) (lf 15033958556)) (node (lf 4228309023) (lf 9298113870836938735660) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 1130512370469748792) (lf 15101321425) (lf 15101321425)) (node (lf 3187075) (lf 1098979475960266808) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 13690830864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 138000521560072) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 6789041405042750504968) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204103) (lf 3309941) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593337364) (lf 105564659515436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 1044920335231418382) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194665) (lf 792716007318929422) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782210711) (lf 14228414548) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 6715326497336932417564) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019)) (node (lf 16577896681) (lf 8781397866791225835556) (lf 16577896681) (lf 16577896681))) (node (node (lf 125906229436549) (lf 954862082686738484) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 8265096203806836424750) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 1044942876092203076) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8781587035567761784900) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155303) (lf 86869874556944) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 1130534357481406472) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630434348) (lf 1098975075229401096) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 138550143057966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130504671472320532) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 7305658328797149446158) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 51129237020685) (lf 1335422) (lf 51129237020685) (lf 51129237020685)) (node (lf 2056371) (lf 9298077833243826683932) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 8781532974780047196196) (lf 2056315) (lf 2056315))) (node (node (lf 1035927981531652258) (lf 1008911880586788928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953868503918561476612) (lf 8265096208204882935862) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315693637) (lf 1071965573368102982) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 9076897092324469669996) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 963886881576763476) (lf 11745452171) (lf 11745452171)) (node (lf 14027382921) (lf 9298239989218691383372) (lf 14027382921) (lf 14027382921)) (node (lf 7449927719) (lf 1130537661385048152) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 86871887822876) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223437) (lf 1130512367516958732) (lf 6510223437) (lf 6510223437)) (node (lf 8855504637150434525356) (lf 6789140486433576091660) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801122309) (lf 131948912074768) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 1130517865746268182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101521842143284) (lf 792723704303091732) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12819095695) (lf 783715955963707422) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 1008893186406088734) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 138004279984232) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 1062946280223637542) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1135039060579942512) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476048404616) (lf 698134917183275016) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1621357445551800420) (lf 1108016360619688046) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 100066161770526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 8707691942095406694412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519248516) (lf 13087637548) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 891802890870751259) (lf 1777877) (lf 1777877)) (node (lf 13798732086116386390102) (lf 828759098526203926) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 417827) (lf 963877534184423468) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 9298167914032467279916) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1130522266074546232) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 972886382975057990) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 16107044880) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468997) (lf 1130511267736879112) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 792723703497785352) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 1071941932995690510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 6125057700878335901710) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870385950048390) (lf 15033172003) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 9297933718055750565916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 96768164323366) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 936845490522816548) (lf 16577798329) (lf 16577798329))) (node (node (lf 1026919682161262724) (lf 1008905279020490804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 8264961099116549947444) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1071964473856475204) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 9076861042636729712710) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 95665967710224) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 1130538755527983112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 9076861008551869251592) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1224988445433233416) (lf 3539327) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 1044920335634071572) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 828759097989333006) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 774704902311346204) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 8855446047466539712540) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1071947981182058534) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 8707755005684329529380) (lf 2072827) (lf 2072827))) (node (node (lf 3825524773) (lf 1080971125838446656) (lf 3825524773) (lf 3825524773)) (node (lf 15369609413) (lf 9298167919530025418806) (lf 15369609413) (lf 15369609413)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733)) (lf 3473693))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 7046750217) (lf 107215269642304) (lf 7046750217) (lf 7046750217)) (node (lf 15503909063) (lf 8265105220901695832128) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 1062963871671484496) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140924421) (lf 3539285) (lf 1140924421) (lf 1140924421)) (node (lf 131403384938639) (lf 100064014286864) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436432399) (lf 1130484879725854732) (lf 5436432399) (lf 5436432399)) (node (lf 132507057823949) (lf 6051198665889813790732) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1543675923) (lf 94562496643088) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 138550545711156) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 1130534358286712852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1044931880103510030) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684861581) (lf 918841536836894748) (lf 12684861581) (lf 12684861581)) (node (lf 8389140541) (lf 9297933719155262193694) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 101166882185272) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366077) (lf 8560226089090658467876) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335443) (lf 3408175) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 116556688949315) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077637) (lf 9298167936022699835476) (lf 15638077637) (lf 15638077637)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740152582149) (lf 3473761) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 972862741059141644) (lf 7583965201) (lf 7583965201)) (node (lf 7584211051) (lf 6789149493632830849036) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516339626131) (lf 10939777040) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 116561923440716) (lf 100617327796375) (lf 100617327796375)) (node (lf 189121973370964) (lf 1130533258909286422) (lf 189121973370964) (lf 189121973370964)) (node (lf 16980549861) (lf 8781397857995132813332) (lf 16980549861) (lf 16980549861))) (node (node (lf 15101075615) (lf 1080971123556745246) (lf 15101075615) (lf 15101075615)) (node (lf 16980091037) (lf 810742499382820908) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 134152231018612) (lf 15101321431) (lf 15101321431)) (node (lf 8523751489) (lf 8560226090190170095654) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 10469212176) (lf 103915460010125) (lf 103915460010125)) (node (lf 630859) (lf 1130484879457419272) (lf 630859) (lf 630859)) (node (lf 16175145189) (lf 792710509358055432) (lf 16175145189) (lf 16175145189))) (node (node (lf 918820095354028164) (lf 3342703) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412517) (lf 123155906297886) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 1130504671069667342) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 8560262104693537964044) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 12886237248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 936838892849070116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213249465437307715638) (lf 8560226081394077073430) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1351717) (lf 94568939765804) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 8264952088618760306734) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1071957876786708536) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 1108004267401068632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 954848888546885648) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947084) (lf 972862740790706184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 6789149491433807593480) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 100067235512366) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 7674584203072756809742) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 221195) (lf 16107044931) (lf 221195) (lf 221195)) (node (lf 2056381) (lf 9297969746852769595420) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525)) (node (lf 15638143161) (lf 1098975077108449316) (lf 15638143161) (lf 15638143161))) (node (node (lf 6912598055) (lf 963877534855512118) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 954862085505450036) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1130517868967493702) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 8707908152260916215888) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 7046897673) (lf 1080976068271767619) (lf 7046897673) (lf 7046897673)) (node (lf 1035945575395639430) (lf 9298167925027583557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3211609) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1135019264605519888) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449747471) (lf 1130493675819008012) (lf 7449747471) (lf 7449747471)) (node (lf 132507057627309) (lf 7969660049559096819724) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 105564055535632) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 117659958689846) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1130494776001740822) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 7969885230639977381902) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960965571011592206) (lf 1080953531236483100) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 8264952079822667284510) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 108863463579718) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 9076734923155465437220) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059404) (lf 1080987066810892384) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15637979273) (lf 9298239994716249522262) (lf 15637979273) (lf 15637979273)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691405331) (lf 123155772080156) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192721) (lf 1062934733606715404) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 8781397853597086302220) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136348821) (lf 10940022812) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1130494776941264932) (lf 14564384981) (lf 14564384981)) (node (lf 16443547829) (lf 8781587009179482718228) (lf 16443547829) (lf 16443547829))) (node (node (lf 123158188507292) (lf 86869874860062) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 7822338316140471222316) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 882806692436803640) (lf 1843297) (lf 1843297)) (node (lf 8389402689) (lf 1044936280431722552) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 12080021520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 747682759421771784) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 6051171642093026263048) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707908) (lf 3359091) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 1130517865209397262) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211049) (lf 8781316789903305113614) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 16912466044) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 1044925283906158628) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 7305658340891777351716) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517413499013) (lf 1135002774548742190) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 7896125293534955274286) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 8560226100085774745656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510375) (lf 864777994168942608) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 1062934733338279944) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630988) (lf 936845488643768328) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95668115988618) (lf 3506557) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025301) (lf 117659421818926) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 96767426330644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 9076536752677232869390) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269899) (lf 16912449603) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 8265006121918684200988) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1130517866820010022) (lf 6510321693) (lf 6510321693)) (node (lf 1108019664322756792) (lf 8560118002699601379364) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 127005875364007) (lf 918839888039215168) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1008905281033994292) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (node (lf 3162391) (lf 9076861052532334362712) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 112161125810252) (lf 11745468587) (lf 11745468587)) (node (lf 13356277897) (lf 954875279644983372) (lf 13356277897) (lf 13356277897)) (node (lf 7047274535) (lf 1130533263338471512) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 106114751783085) (lf 1135039055815114768) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407054862) (lf 828747552983023628) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104127393965) (lf 7674521151578461880332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 112163272884240) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 12214845494) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1130504671606538262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781798452) (lf 8781623034677966864398) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671546511) (lf 1134992876326379548) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 7896125284738862252062) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 118759068229720) (lf 8523620447) (lf 8523620447)) (node (lf 8523800687) (lf 828759099599945766) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 123156242088032) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638143113) (lf 1135030259856408672) (lf 15638143113) (lf 15638143113)) (node (lf 15503777959) (lf 1130538762238869612) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 3211625) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16308936883) (lf 94568603549726) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 1130538755796418572) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 972874285931233292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519248530) (lf 10603749406) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 131955623329876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777879) (lf 828752501791981604) (lf 1777879) (lf 1777879)) (node (lf 9298262528114529304756) (lf 7305649325995941199894) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 918828887084392492) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 954857687458938924) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 936849887965347896) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 1107986675215024184) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 14227767312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 828747552714588168) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 8559928836122088685576) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 3162487) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025196665124454420) (lf 112161729380396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327672045637) (lf 1130531059349127182) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129722695761) (lf 6789077437138304417806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 819742003734659206) (lf 14227767363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 7895918118056491204636) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130534359360454692) (lf 2056415) (lf 2056415)) (node (lf 16577896665) (lf 828759099465728036) (lf 16577896665) (lf 16577896665))) (node (node (lf 810742502000967812) (lf 963877534721294388) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559225) (lf 963865986225324078) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 1130531062973005892) (lf 1925351) (lf 1925351)) (node (lf 3358987) (lf 9076861041537218084932) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 864786790262095888) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1098963530357309448) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623227781164) (lf 7674674271766769500168) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44531361898509) (lf 3441023) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 11677974574) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 1130512368053829652) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367650955440) (lf 7674593210272011567118) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478020865789331144716) (lf 1032259) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 8265096193911231774748) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 1130531060959739942) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 7674737337554715590692) (lf 1024123) (lf 1024123))) (node (node (lf 1035923583015338118) (lf 1008913531800387648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940561512599404548) (lf 8855401025763917086774) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549)) (lf 3375389)))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 1008922877850550356) (lf 15772016811) (lf 15772016811)) (node (lf 15638143175) (lf 1135019264740130892) (lf 15638143175) (lf 15638143175)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 105564995961004) (lf 94568469331996) (lf 105564995961004) (lf 105564995961004)) (node (lf 7583965261) (lf 936825693675937804) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 7305649320498383061004) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981046450943836164) (lf 131954482479120) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 123158187999296) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1130522263792844822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 7305649324896429572116) (lf 16980549875) (lf 16980549875))) (node (node (lf 14966579343) (lf 864777994370547742) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 1134993975972691998) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 129754184507500) (lf 6376054815) (lf 6376054815)) (node (lf 8523849841) (lf 1107982276497424422) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 131952335110256) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874094915720) (lf 1130480481410842632) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175145191) (lf 1130538762373087342) (lf 16175145191) (lf 16175145191))) (node (node (lf 112710479093893) (lf 3195245) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130493675953225742) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 8560181039900245147660) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 131955757547606) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843417) (lf 891802896575283236) (lf 1843417) (lf 1843417)) (node (lf 13798732086116386390070) (lf 891809493309505558) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1351843) (lf 1008900885470511148) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1008900882987483180) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1044936279022436408) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 1107994371796418630) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 16912449552) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 891797947497889800) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 6789140484234552836104) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080497675) (lf 3309943) (lf 2080497675) (lf 2080497675)) (node (lf 134702591025331) (lf 131952938975276) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 1130534357884059662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 792723703900438542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419851398) (lf 15033720928) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 774704906270769180) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 138000521805862) (lf 1728667) (lf 1728667)) (node (lf 16577667257) (lf 972874287541846052) (lf 16577667257) (lf 16577667257))) (node (node (lf 8412526040113556504708) (lf 1080962874132160564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 8560262142076933308496) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 954862082686615568) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 5460875833932270125068) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023080250851340) (lf 1335312) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130531059751780372) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395719213236274) (lf 882802293517877262) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 85837127663780156267462668) (lf 864780749122306076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 9298167905236374257692) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 8781541981979301953572) (lf 2056435) (lf 2056435))) (node (node (lf 2617548809) (lf 1135012670153392192) (lf 2617548809) (lf 2617548809)) (node (lf 13758931077) (lf 1008906380545622070) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p31792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c01a851ca2930c8c0fc514787be00d41fc51458ca21afa8a1c7971f16450636f905ea27f0bfc0fc513d8fce201289dc21f06f9432620a8f728e8b432442b47418e8a170c3a051398eaa3e3420a8f73226f00d48865135a22244ce13b91319f161244773512f8c56427a895d12b1ea144b647588a50b6544ae315909aa23b060402490b0a2370f8430f84fd0809444613c9096a1d3446c7c4805722223984039806f00e23ddc79c90e907c210b47c284ff223a1012894c6d50c7944467c48057041e081c7b68f5d1ea20f6c03d807f1e723ddc89491110c2a0f8431e88b511ca21843e9875f1f1d444603f8f770c2a0f8403d8f3900ae3e1427f9111080944a636386c9054609e47c551278302003c00d84e302694496120823506f9446e88d8e61224a01fc1038f50a24b446c891c63b0879448681e8862a23f003c00d84e505de04e288dc0711ea208147b6911b1eb9447636a911190ce444431e511b87b601c47a881b91ee601cc7bb806f1e7243a41ef805722363e3c18787d310ce228440a88bd03d618f412c86c70545446e039863b0ebe10e21fbc2450192113c23b8f73006a0fda88cc00f003217b488c5117848a445a88ccf890be209147b9911788ee032288ac62d0ea6444e2ef86c4a223228445e510f864a3e3a886c3df0bee147626883f88a37146c2a9851ca217134c1fc51098fa6440e8818148a20f0f6c0d55105806600bc750510385fa21923e9c61f0a0a101219cc8a10fa50cde19b836906714406030808f001943fe009800f02ad43f6007815885fb23143f842f985fa0d8417c503b80fe40ea87dc5cb0e7a22bc47388d882bf010404580190191056e0af801b02b543e630985ef0dfa18f445a88e511ae1cfa87bc1bf0096075a351c10d02651a7e35185cf0d3d207e466881e9047214c41150f5842609aa879c60d03bd43c604b80c4a1df0f1419850ed821a056278ac4a71e2943ae3d28acc9e2b036c3578f1496e702b45b950e98c2a185c7d250e7821a04e2872c12f05ed438e32886a0a1c3025c064446b878211aa86fc3e70afa15fc20048fd91fa0d74429884891ef23dc41ec8e31079437604b80c6a1b705bc0b480c68987130c38550d990c6435e47388d0a1ab025c07550d385ba04ca868c01d0bd1433e1f0806b0809433646288d2a197070431885e8a193239c3e750c790c223943e6509180364242862c2170515430e6e582c91a11220e47188828e0b17a43bf87050ac9430647287b2a17f0f7c1fb50bd91ca218285dc5510ac611ea85cca5914a2050c52450b787be17c41fb50b5846e0df2859c7350f2142c60868134819f111c2b584628197032c00880cea15f12ac07f50ad8b0a0fec23d50ab82ca0ee40708192a153192c853c4b50df111ae10b829705211196232854108d5142628487c5100d42965a28b470f3e2d22851cb45168e1eb458f47938b161e4a850c77d0f221e4c38086030bd104de14d86f2816704dc009813c8017002c0018459016541b60df80450c160bb40ee47b9801a1ee43db451380fa144a000c009000241b2289c3e90a2618cc207509f83820c840fc47ed838218dc0fb47c18f821fb284ec7970d69426e0e081f8a13318d43b85097838218ac0fb5095873206b2849c19702b2424601080eaa11f06cc2c181aaa11b0aec1be508b8e621dba844c2b30665421e02881389123143420747bd8f7a22442935085838207da841c10d02b9420613b9070a0ff0f9c0df8053005541f659287a5164140ae003800120551fa647387e891872394461507b8f82235283cccdf19ba159283bc6ef054541d60e081f2a057048c8158526a0e71ee4207888f09ea149a838c19701dd41be3d38ae2a0c3065c83040a182de0282137c27504de0df2836c527205a0fe2835c8c5112141a604e80eaa0cf18bc31b828c97831e943d08bc0a0af0f041ee4803a0ae200a832c49520c71f1c404506181d600840ab505f8ca21aea82ec63503f107ee0e081faa0b704340ab5059957e0694553505791ea228a82ac12d025200aa829c58509d541465a687ab169d413e1f4840ea09b069c0d48a9ca0970fa431b840ea093070431b81faa08f15fc259847aa08b0e5c1ee5033a0662b323eec8db0fb921d647a8874a08723143f548c191b62302820c57f08f540ae81587e8a07f1df43c9503d91ce215a81dc63703f140e646088db10b121e63f388a48f8f1f1c43c488b914a206e475881a8f8b1f144455037959a40d6592903383462ad2818c397202d40be293902d90ae40ae473888ea05320cc47187fa9fff172c7ff8854a04f215c47388b6a04b05ac0b780eaa04718b435d5021842e0a3280fc5d90bbe1aea80ec5cd0b9e1aea80dcffd11dd232e3e388caa033070c0e2837ca02f085c12950158efa0e9434b8794a027004407550118f8e1f9407f47f9909e1f9e47587f88f931f243f3500f909e20c64758830a01b0fac1f68564915b12fc284482d8566204610b839d06f91b0e0b1857b02f51b06472881081e31b042eb86c281df03bc00c80f08f971f2c41647b58f6a22b42e548f984d623e4414c8cd1051209647a8824a01704340155009898213b2474c8eb11d1401e03680eaa00b2134801c8f51005400647d880b9156202a479c8f511e53ffe47288ac9ffb1f243ff4ffb82c602a40be8ff981fe3fde3fc88eb0fc5) (ReplayFast.packedGroup 6 0x3b9c7bb8d4b1a8e08d42488f8a8a3b3ddc7c28e610876192c28e8031220a3c843dbc1810b8b04d41fd80c68a3b13fc04487d5109621a428e8f5c86533db4194807b063d0ca67b683e100ae3ce43ad87611f1e3e3430f8505060e1f4c37e819a846b18ac372827905460a840fa83d9046a0ca206fc7cd11ca1fbc3ea884b10d21f3c47387b707c210140a385c501be0032389c505060e442228ec3e1080a186c7c5827901e1061606b814a810b3e1c0428e6108460612279c3df112506160428e611f0e3ddc1f084f3086e022c7c28013030a44bc3898f5100d6188c202886311ce215c28e87631f1906160428e611f0e13cc045842f1ee600b47bb8f3900d21d8c8ab818489e73ddc7b688d109e63ce2468c069011644ac21b842f00863e147b98f2109fe2342895c2ff060644aa887c1c12075439e3a88336a1931e84292451d805a011c8868f7289e7190c21b842f1f0a3dcc28e8f510a223dcc7c28f6d1e42134c8648f8f0eaa3e3417c82cd15fe13be277854b09e5432631183e109fa0c14449451d87c207040fc82ff065e3e3c30f84fd0a3a224e269803d0a4e223c44988e71142215c46f83f90b821d0a84ec02d008e010c7b98f210bee0b3426c83f920f61c6a84bc8d10a3923663a08a5891a70e5c12648d1820e134c463c1490a4e1fd442588948e831d4428d471389ea13f4887815c8a3b3c84288c04301150c9e020808a84eb23943f740859f0e231c193808504ea1d8c7c685f721910c9e7bb805f010a17042de83271f0a14443ae87631f1e3e3488d84fd10ce218445088e511be223439e85290a4e1ea43d287130c962c841a68b048a233db47bb82031ea244d47ae4327810a1d847c685f708563dca18fc2031ea1066e43390e70e85021e17382dd06f90216042808704ea1d9c3ae87631f0a3e3c7c681851eee3d741938f510e823ce40cd8ea101ea3b9c1ed85108337021c13a87671f0a1d8c7c68085030a3ddc28e875d1f1e3d741938f510e823ce437e831f1f0a0f6c1a7819b057e3c8426a871a8a3b234c462885b0a391d063108501061e236218fc75d1f1e1d9c7c287631f1a0c9c7a886211a96351c17f834b11b2140479c864b063e0c6c89282a4864f18a40e0909f222207e479c8f8b05fe140430c88d8830b1d747c787631f1a1bf43b38f851a96446c30f84fd10c6219c43088e71142239442b88d111be2234886873d0a4e14a47b984cd09aa1ea43d087a51e421c5c02882bf0c962c8409e8b4b07ae06143c842759a96351c7b682031ea23d740e0862b213a425c0fc8ea104ea1d04193915d04dd1d067b68f5d04063d448888f8b1f123b9c04291351eee454c7c7862b038207e420f8f8505fe3ce428087970e82238442587f501b2052a46cc6fd0e86236447388570a3944d689a9096a2bb44941ec864b054914460cb90930366423c28885ba833701240c090b1035606d42be819b0b75456e3cb8740a2b33b9c07a8ea0a2a3215c26988e7111e14aa8a5c64f0ce53ffe3278ffea287041c0a45139830206aa85ac19701d5427607a8f5d1dce3e2613b9096918f3e1c84e85bd0b8242d47c788c71f1244e47b687670ec6452c7c28f8d1ea217dc02e8f73228618a43128f771f16446c27e879722b1450e02e841522863dda463d0b50be63e343b18f6d04063d4431588c722a23dda8acc86721ce1cf28abc5f71f19453602f911a865b1c0c1be432986520cb41be509d9f0e42742fe90b51f1e44e47b687670ec63e147c686fd22963d440dc86211eba1bac8a68f7322ae10547bb5157a16a3e3c89c8f6d22963d44310805d0ec63e3437e87671f0a446c27e915710ce18944508f8b11be1e5c39e514d9a96351c1ef8035221a13448aa914d10ba1e0c79c88a1116223542e5871b0c9a0afc34d8243046e0f6c1a7831b063e0df28abd09d216a44e47b6914b1ea23e3c310805d0ec63e3437e87671f0a450e88d84fd10ce228446f91430e79452e3b18f8d0ece3e147c781c10c5607e484f82ff1e72452c7bb90c9229b016c8a6514b8c3e452a89cd0b51f1e080c7a88f5d038218ac0fc81f722220bfc13b8f8b1dce01648a88f7707d210547b9803501121f5442588e10f2e1d0427a840ea16b189c3ad875d1f0a3db410191511ea23ddc0e081f9065e44e479c885700b610544738f730f9e00d404448af91ce22bc2e5478b8d321a743c590b48e8f187c1f087d30a0a219c3a390e79142237a84ecf8921ce454c7c7909d1ea2080c7b687670ec63e147c686fd0f0a43248aac03509a2443438a907ba0f6217246bc8e511ad427687391531f12231e31481c103ee09647c78f5d222209dc7c58ee700b2432430c864f006a02243ea884b118e1b2c84e51538c520fa43ae8f6d04063d440e081f90ea2103a8a6c035221a1d163a28088a1cf3e247bb83e121ce183c31586250c4e3d447c58f8f0372080c3278f6d0ece1d8c7c28f8d09fa1e5c37e90faa1cf017c8a98f8522a23db43ae8763229a3e3c7c68f510c3e446c27e86fd0f0a218c43388e71142234446f87150e2e1d0c26684d109aa0afc1878f731e423ce402890e6a2a71d9c7b6915184063d447ae81c1226a07da8a5c05f07c213fc8a58404a29f025c076514d80be0f840e0862b213e07e479c82ff06463e3c3e985052297218443288e5118a1f343f880890006052228ec4151ee6)) (q (ReplayFast.packedGroup 6 0xdf20cdc0df00860fe47a884e31eda066c79c806f021a14dc29e915d21050fe606f80710a210b9e037808a83f30fe40fc8f5105ce3c847bb87f111aa3ce23f8c0850c2a0f8427f840510c2219447288c5111a1fc4293914309aa0c3c7c687591f1d235604283f90a42037c31d806f0e7f10e4023808a8e7b022c00880ec87f30b9c7c281f91ea23ddc1fc8f390337021430a83e10ebe1d947c78f8d0dfa14140cd87d287f33ddc79082e701be021430a83e11cc23e342f7842d1ee600f426c83f910aa2394430840509ea1cf417f83251f1e1bf42f7861507c200f426c83f910ba228445e88d511be18f438a879f0e7d39863b282e68e7b01bc46341f985ce3c840428f770c2a037c03888d11f1e39847c284fd2236219c43288a1118a22f446f87f103f20bfc19091431e7107e606f807111a23e3c0e0808503f218c47c586cf0f2e18f42e0873c9cc30b9c7908f7701be01c44688f8f0382021430a83e11cc23ce408385050fa6219c43288a1118a22f43f8814905fe07e431890131f15398606f80710382021430a83e1064207e43188f8b1cc213d42028867114222f4809c7651f1a17bc367863c9cc3037c463c15d0026022a173cf7705ce3e147b68085225a0214790861507c2037c0e08071118e3e3c31a8e611e7213fc2028865118a1fc489f91429cc33c844638f8f01be01c43fa48e18e021d4a463c4fd22362184472888d0a4e134c7b980df008e037c389c07101150b9e7b68085225a0b9c79c87131eed1fd60e0832f20b91c4e7ae853701be01bc045801302b2065c77381c121d212440fb86311f150fde037909285cf3db47908f7701be041c1738f8f09c63d4403883f71eb9138e102808487ef3ddc0e0863521d207da173c3e10e2507ce809808a83071ee443140df810a39841078f6d01be017c8818f7681bf021473082071ea207041078f6d1eba18ec6a58d4701be42d403f863720763ce4468915f05fe3e3c0f98f850a020fdc790818300a2110a0c1c2e7030604f409984cd020a231a1fbce61010a083c7b682071ea2037c03f88d11f1e07cc7c290b51e7214047ae81c10c6e07dc13c8f8b20760bfc8a187f5109623848ad41f39eba021473082071ea2070406f807f0c6e07dc13c8f8b041e3db44688f8f20760bfc3b28f8d0d9e1e5c87c40df81be021431d844081bf021473082071ea207041078f6d1eba07cc06f8f21010a3ddc30a83e11cc2138c27a840510c223943e6886311ce215c8ab83f7011200d488291271ee50fde0428e61040e0fdc7a840df9cc202141038f510382083c7b68f5d01be07ce79c832100f6427c0f9863104ee3e2c77384911eed0fde007807707ee4562271c0851cc23ddc1038f510382083c7b68f5d09c60c8403d913289c7021431d8441010a3ce406f8f211cc2083c7b69161223e3e342f7801b1eee18541f082071ea23d746a58d472246138c84382dd05ce09bc8b18f8f0fa6141437e8867114214fc45e88df167a452431e516383820c8c31a81f4a247448c04251619e72021431d91570881457e0e081f903ee0c64137413d85ce060c09e51579cc202141078f6d01be3c847bb83e1040e3d444688f8f0fa6219446287f10a0a070431d843d09c601448ab81f305fe0524082915d869204e28abcf77010a39841038f5121d23d7206fc0851eee18ec8ab80df1f1e457422040df810a39841038f5100ee3b9c00783e10fa6141443180df11ce03d442b83f71d4145760428e61041e1d7c7b651579cc2041c0428f7707c2081c7a881c1041e3db47ae88d11f1e1f4c2828865118a1fc40a482ff226707e40f98631226523460e088d0a2a72294440c8eb1101442e1ef85f1221545263d2873ca26b1fe41e6512b87c244aa898c4d922330f7c1fc50e984ee09e489843f79eba3984042801922320fdc874512d840a3d4285ac1c1216944ae27f8404a207017488181c11ea144260e083232075440e02e805b1ea23ce485ac32120753e1e03c904e91b344b444048d18c6a4522448c3e90c6e224245fc07f209520fe47388be902717dc26c871a8fbf23943ef431f832e056211ac0112169052e47a883f06b902167c3808500ae08d403f807d00e601e47a88f391cc23b9c0dc831f0ece1d743b18f851f1e3e3418786210a021bf43a188dd11c2231442588130fa21fd40f581490296000c06b80888b8b0f6c152431f80fe3d440398e6104063db211ac08500ae3e1c7bb8235063e01bc0388f391ea2188c3b3875d0ec63e147c78f8d09fe446c37e819b861e066a28ec1070653134c01e8122863f3e1c04282351eee352c6a38e61063e3d4431187670eba1d8c7c28f8f1f1a453427e86fd10ce218445088e511be22343a1873d05fe1e5c7c58f5d0dca0ca479083db069e0b7417382a304fa09cc1be432989aa149a18fce61046a3ddc03d8f39063e3e1427f875d0ec63e3c28d8f8d229a187c37e886710c2192c45088e5167e237c446873d0f4a14a218fc7670469037e018810701be022211acf7707c2015c7b6823500de01c40368f391ea23b9c18181b90c4610dc7c284ff080a219c43288a1118a20543f881eb0296035c46c8a50846b3db4730831f1cc23ddc1948f8500ae0074007801b003201ec03b8f391dce147407a8f5d1d4208d40c085c5087508d67bb84ff1eda3c8408382351f1e45341839102846b) (ReplayFast.packedGroup 6 0x185c2f883271d06226c81e88b70c7a1b4477688b18c5e413a3dcc073084200043dc88b08283050452c48b1891e413c3178f908f7300043dc80730a2222c2459c2ef09d122c6039848f1166413c30b85f10c5e3c8c82e903d116e18f425188dc8f73105c0008073116105ce81e88b711510376083803d09a605cc1ef80630372223c446903d0f7209d43609119028a16f406e81ea91c700f4047845911b523768a8905c91b70f7c08384d30f2221541fa48d589aa14aa467c4ff14b123360c084cd0165231e2bf8478918b123c827862f1ea922ce247904f0c5e3e4a458c48f209e18bc7ba489b8076226a455c5f7223122a636d863c91433d7c2808f68913f17cc3c2871c913b185c3118f7a90fb154c2dd47ef90fa3d5a246c07110e1121e27f85011f0509863f7885884b720342a34175891e122c7bf41738b6214aa085cd3f1a861592084c0f71d35002e2458487091a3dec69e8d411d3e3dc478f8f4f011e0f7c44d81b900c6215442c87910fbe1f7408581090016038c0ba817304b6098440b489b88b242da44cc7730e021dc244bc75b0ec2138c2f4489389161224776487d9ec208147a5487184f221be31890848f17180c3c5486d8c5a2382433c38f1ff5218602490128e8f01a43a3485d80ea418242bc06d01151f4e1f087d290a7043c869484b8efa42ca067c49d019d2126826905882f7058c0bd418d82ca06320c9c16503251e263bb8788839b06dc0e6417d82c605f20bfc16302fd05de0b1817682f3058c0bc43f387be0fca1fac3df07e906560b28194832305940c8418f82ca063a0f5c1b903d510161f084048f3b1de43ce480d90a62032400c85310011efe45587be908f22ac4544845915621c23c6c84b0f191f5642587d48f1f22843c748439142219a3f9c8a10fe52106466886e8fcb23343f2483391c620ca3ddc8eb0f751e4e4758792907323ac43646ff91ea1bfa3e1c8f50f85025647a80948feb23d441c47f1918a23723f7c8db10f91f6e47387da8f2323943c846ff919e1bfa2e5c8b30b951fae45885ca8a8f227c2a347d79136151a3e1c8970a8d1efe44e85468f7722642a3435d908e0d723d9c84306b91e56422835c8f2721041ae40958fae0252006c7bb00191e463d9800c8f1f1efc006478d8f860032385c06f064d196e0df90f289871dfc26145c98efa1e4a27dc5a3215513e603d909e89c71dfc3854221838608820fac1c103e911361f5844c831305a40c441df837e077a0eec1bf03b907660df81d883b706fc0ed440187ce1002265c7810cb5103e3be8790861b1df43c743098efa1e3215ec1c505790a061f684ca83af06fc0eb41a182d6068212bc77d0f29094603d87f4846b01ec89741f780ee3e220cdc07f2091037e2c5901480cb01940358edc810b0dc41b58332800302147bb819b01be000403780651dce08d4045413d89821452046c6c70d75021606f813d01be10847c2808d1ea218dc04284171ee60fa4000806f1e42134c82e907310ad02360fb80010a263e3c0428617011a037c20b8f730be20f7c2108f8507d201bc790905d1126217427a88a1081e22f4317863d11aa3e2a046c08d1e4207de06f813d89c60002046c2ff0002037c2108f85082e3dcc042806f09a6417442b88e7111e149c27a88c68003037c0468f390002018477380691eee18dc7ae811f80e2070413b81f6800300042e4409384a20d8c12b40098ea21dba000c0df00023e1443080df00023e1479c806908423dda000c0851e72024c0308ee7011a037c0e0807100d23ddc31b81f71a96351c81d8319063a0a041be82ff00120b747c78501082e047c7b98f210be2000402184cd0279047e042861301be105c4498f728127023406f81c100e2066c81d82ff05ba3e3c79c8501082e425c7b9408d81be3ce47a887f1011a3c84021806703360246039808a811b019c0cd80df082e3dcc1ef89531f0a021430b81b91a92351408384d320ba00f442e885510ae216c45088e511ce231440a87b30fde223c3f5800d0a3a047c0468ee70126024418481eb01ba0512184c38b06120c341ae884910a6227c293852b09f613e42b78546811b019c0cd80df082e3dcc1ef8107007a06e404289531f0a417442a88e50f66003404687ef10ba228440a80730c2e3a840f5814504b2062c0744ea180ce066c06f84171ee6254c7c2808520ba216c46287eb0a3a0afc17f8f5d07b60d3a4b5c6c90c79205e2a3835d102e22724a9c0df00ce21823f8c7f11ea117260428f6d0b9244b246ac6cf0109172606f819b0b92105c7b945c99eba07040cd863701be01cc0fb82771dce3db4045808507be23547c28f3901be00b40218ea11e421724269910b213a254c42b8f8d0e52239c4b5888f12e61e842954ea187be037c042802d008601047908ea1020e442c88090c110a9417601e910aa027060409988df8042031246ac0df10c310840cd482d878a20b23ffc7ff06ba205e455884685bb01c446841f99096205a0cdc0851eee066c7c280df03f2010c30a83e11a96351c46a88df1e7213fc202886710c2228447288bd111a149c29484cd0b5e3d74045801b02720bbc16e834d1f1a17bc31e86c7054a0a8c4088e61879206ca46fc0df09c607e246ac8d50fe31fc404248d59ea2037c038851103f1066e0fc819b1eed1fc61028f6c89c7010c17343f98632))) (q (q (ReplayFast.packedGroup 6 0x88418e837c9dd3431c044424785ca091a773c04503b53b9630581dc9dc701c42414ed185660f1419a4ecb8a921462750c60103b53a7e26991189d0701141734247848e075a437c04110ad02c60588fcc8e7b18340ee40b181623eb42468ff30e7a3c6c4378d4b89223f726a4c60d03b521be20e80b11f5a12347f9873d1e3606162478fec81631cf478d80b11fe210d4211818483f308f40ed40b183f23fbc0588f330c2e08141008fd31f2a41b40228ff509aa21bc7ee82e71e9223d63f884ff0f7b1ef44324183820e023c01b818290df01cc437418387c2060c3f841f98e7a3c6c2108433030b3f742458fec829b01140eb40b1829a3f7405884211fdd05360588fef08663fb439e848b1e3502c602180b105ce3d22058c0430e263eb40588fdd00e6108c4378ff08163010c3898fad0c461fc4432906b09fe02c42d785288163010c3898fad0c4635243f88843117a21a40fc886505fa218c3ed83db09fe1cf478d81b3036a062c0c2817103021b1c76480b105fe0d3c32582ef1fe223d47fa40b1811e01840a681eb00060964131829f1fe6088c37380b101ee3fb26a4c521027e100c28d84ff1f5a3f4c19b8303161d0616290813f0806146c02187131f5a188c27f873d1e36018471b8e350a22006c3f8886510d20bf40fc81851fa60f6c15181b5054a09641e48217074606040f5829504aa0df417f901f05d60af239ec06d01161cf47d6806d002201147ca82011fe2108c21a8fdd1fda1224076827f1fe51cf603682770e79351e03684829a8b09fc076486f84023e54241c045011511f623e854d0905038e01e80e282eb0a1c437400b801601c40ba8d4520963b926a2c175001601c40008edf10e2224a6a1c5f10d7e226a3f8c06922551e4638f85e88e7f1bf488687430fe2216a0bac79100161cfc0388423000205d48888f5a82e7134c2d881729a83113c34c4a85877e0f72475c81f0f29238e3688f648e7f1e4439f48db85660bca467c63521091cfe39f8421001601c40008175091a3d6a454c21f0bd105d68258174913b14043a147b9916e18f239fc00b00e21ee439f47df8e621cbc20047d989ce10023dcc00b00e2412a3dbd05d0d7f409c31e400b8d7e002c76f46bf8d7e1e4624580008d7f002c7a5800100163d6c2118073082e0c9c0398f611eb23a6c30b8f61113640f445b85f10c7a1b444588f64890f06ac847818880cb0914378406388ae42da005c001001610dc211842f00c63b747748ee51dc6019431184871da213fc202886520d614a452c84af0c962cfa28ec4d30a4d121e311806f0e160b9c7418013005a010c22c815d1d960bfc26983f510aa1b040f582591126189437286bf228a0a8c150865907b209520b9c52b028340b41fa40638016108c00087b70002122c03140e389a60fd206ec2590541018e0058423085e3dc421b8f790002038c020870b1e6e0c9c00c801f003600740a080dd1ed6233c03141458b5216ea031c3db1ee23de403181731e3d018e08384d3007a018c0dc88db07ea034c42a885b04ea410c0a2851d05fe0afc1a740dd9ef23dc4000817301ba3c7a0b9c181018a04cc09a80c7048a161423c855b028f1cc427441419e6e00040a08a590eba121a0a0cf371ed60c0c52881470c4e192c324874b14ba17a436986d91efe19447be40dd86060372071c00b084610bc7b883df086e3de403181b900023a7c07b808f007611640b98f3711c63c7c021808b003e00743dc83db02ea1b9415282a30446096405a87d90fbe1e440a080e28f733cdc0008e9f08b23dac1818a51028e295431386490eaa1d2c7c085e909a211248568a5682e7116401d808f01ee018c03782e70026010c0ac8f1f0316134c1fa885510b205d43ef87dd0dca038c05a825904460a820a3c337090e2a12005c0010f72051c0058edd1dd63ba4772889d085a019477185f102e6226c741870b11523b4445a90bd040a1f4c770875f1ddd002e0a387b9000223ac21c848b0015254e2d781ac80173dec7a78f710c2e018c10285f11ed60f6c00580f71d3e1c2c19388a91a863cda005cf4f1ef6185c7b882051ed60f6c2f8806300163cdc4a98d411d3e0c9c4548d43916e22d441f903d0d82350c0f58259053e0a8c11182450d8e3df422b8677216e1e1401e8f81223e3c7a6a1c30f0ebe3e0a6a0c08f113600ec22c885510b21f7c3ee80e3016a0964111829e92a7062c29f81b280173dc41ef8f4f1ef6185c037870b05ce3a7c0168043011e254c00548eb885a122c7bc48cf889e115c0af82451ef9051e3dc80010a4210e402381471dba3b9444e806505ce3b4427f840510ca41ac46784a50a51233e4678ee491cf41ac43248c5a23613f446248bba03e1d4a0a3c7b90002051c3dbc48b1e9d051e3dc85210872000444e88e711d6018c02380010116006400d806f091605d479b8d4101ee129406c8e9f0f6e445c0838f7d11ca22d445d827520d6051c295848709aa1d647c04d4194b2121c3ac86db0b623e0452e8a5b0dc63df43c28a5f1a7b160418447b79d3e1edc78f495380c606e40c580e102b2056c08282ff0f1e20540f548f58bde18f2473c7b90002239c475c48b1ef506161818a59030a07aa473c7b90002122c1028f6a91cb17b436b863c918b219483585288f73000403987b9118a3b723dcc41700e600043dc8eeb1dc6) (ReplayFast.packedGroup 6 0x5f2343c67b0d0e17a27c6c49d0ad602bc0be8f8d22a1457e2d5875102aa14628aec3a70b1e44b481f871f229d456e0e181c1051504c6098873109dd054e0a78153005545662cb877902c615bc3dd445185e211428abc21d052145462b58466a29f1a1433c85e88e4b1c9439985e8a293164c2cb8c0aa27f110c21d8629209d44ce2b79130846302fc0c4422d84620d4c1165131871e02a40be512f8b121ca4896c3a7081d421e2c790868a8b0e0c84e44dd8c061a6c2ef873688a3182c0ef42938a8a114426e428f85260dac147512b81c2449e359826aa2473ed47bc8f56a23f160481f48f98d6623e43ce51178c6a07d2882c71105a9440e1cd903ea203152c28c41958b4a0ef439d8194a1e701dc83a50e990660b4a800c60703b51f2e13587cb092d3e461c78f910e2220044789092832b050c3ce90010329434e0a588190455431e859826aa1070e24154834103920b448418230a183181c0ec50b3901620aa857c1e304c942ae1ad82d2a13f182c3038256a13b084c11750978552072416950938cda15dc3c45087874e40fa841c8331039119e2238466a0ef1cac207507383da43ba830c78f0fd54126344867d0bd1404e1d29012a087100c28a503b87de13a2222c4450f85409e2aa847ea02b20f440350138b023f4a805c63103e93fee03b82909feb07fc7cd48879002221a7f9c5a301c206527f8c24d1fdf181c0ee4fed8982145a189c1e306253f7622384969faf01dc0154fd38d1a40fa7e6d063092d22ee31688ba9f5b0aa40f187958f2a20a413348fd8ef21cec15488fc91db0e34388811b05aa20dc4198ffd11da05fc3c480a30cba094a7cac36b049d150e2a184668f7f1efc47d48fd91fa1e727c9cf8d08c53e461c48571015e3e3e08d817e8f971f2c43d4f8d90821ff2477c84511dd3e2e22685649f1321042334f85809e075a7c1c7c709293e0630081d89eff02b406b8193215e3df63f288089ef70f141fc82949cfb134c01e902f223138de52680e1149122ae3008ee6902f01d48054111822200aa2e7c4bf102d0f3e13588290f29061626c88aa81630f3c0c280b11cfa05d47d681ff0b9e3e520bac07702e9173e1e78185016239f410182071fa63fc47e6860104fe1b942e781dd069a0a8a2e7c3cf030a00440078d44879f02c473e8e371f5a173c0ff83cf009e3e521e7c5cf1c6e3eb40588e7d03fe080c1038f951fa60f3c7f845cf816239f42e78fd31c6e080c7d64f798c160762799c60d00a6076a78dc04b03b53b2612c82a28b9f02c473e8f331c6e3eb42e782071fe1173e71b8fad016239f42e781ff1f29173e0588e7d00623c6c02c8fcd0ece1d8c7f78ff509aa173c04487cf0fa240f4835910d0a563f5c2d884271fd9173e0588e7d01ea03e47648fed047a173a71bce371f993dde02783ce9eeb0df47b9c70305793dc624e8b449edb183402984009ddf08841be4e37830a18c40588e7d1c6e38d413c908503ea00640078f6d0dca3fc4107820d1fa63e5418e83191dde0df411986598cb208827b6c18504f203c40c24f6b84ee0a82086c10d05d604e27aec25920e13d5602782f11dc93d4617681dc9e9f409c85f4f4984ee453a79cc5b91e6f0f6c0da4f21897e352e23388d590821f5a1eac4f5209d0f3e300824785d60772120c449099508ee1598334839f065c03a90d4830b3fcc0588e7d1c6e38d40c2800f005a08ec7f881cf1d92013402580491fae3e5479981ff041217ec7d68fcd1fa618ac0fb915f1e360f541208059048e3fb407c80890f9e40f488c8e9f09b23fbc3b08ff4848f1bbc15241cf9f9a08ec7f8802d016239f41238fad03fe18741018f951fa6014c7eb81cf048e3eb40588e7d00ba1d9c7f780890f9e40f488687631fe9073e0588e7d03fe3e540298fd704063f4c01680fb1fda0f6c3779077054a09640e780b11cfa017421887631fde3fd488688550d8207ac17f834e848f07dc78d849111aa3f7211dc02d001e00440588e7d040e08347d68fcd1f2a014c027804b1fae3ccc764823b1fba124478d827701d908ee2f880b11cfa08347ca8fcd041e3f4c1038fad1c6e38d46a586371e36457c02c80f504760b9404481d90f9e182c81e91311fe906167f981851d9202c473e8e371c6a0f3c7ee82471e3623547f88207041e08347d68fd31f9a3e5403f863722be3bbe11d82e503ad2356247841b1fd9091e0588e7d005e352c7f882471f9a3fb40fb80fb1f5a07fc02e82031f2a02247e986010fa2077483582eb05da3ccc7fa87671fde16c446a4d4b80f202c473e82071f5a3f3413b87ec879f02c473e8e371c6a12247f684911e36091c7f88207041e08347d68fd31f9a3e5403b827720ea421418c831d0b9a07740ed82e504f708cc1be4247816239f471b8e351f9a07dc7d681ff04063e547e9860103ba076c11d823305b60df413d83cf20ed06167f980b11cfa38dc71a82471f2a08340ff82091fe23eb47e68fd303ee18ac78d81850482352c8af4185816239f41238f9503fe3eb47e6820d1fe208247e981f71e363fcc77783d5054a1bbc0c24f1f8b5e06d2777c62b1c6e38d48af8ff303ee3c6c6a5c07f1a95173e37785c4848f02c473e8eef1fa6091c7d682070b9d3bbe0588e7d041e173e7e68ff1047a3a82123ce371c6a3f34123823d03b643dc2e685cf05b6457c137801903ea)) (q (ReplayFast.packedGroup 6 0x46c675091a4a35f098485f40f382de05ac03b80f2a35b01b481251ab851a03ba8d4c48f091637d2666c07f0fd932864688518987b333461e80f501ee318a61ecc3d01f23282666cc4118fe03ec66651a782d205ac0d551a59ab6081c6cd51a38eca103a8cbc16902d606b28b6c01d003e18948c951698ca218c41b683730bfa465c865874b06692e2601c83770ab20db42af816b192645a466180f501ee314c6c9806f00e201cc8c08d110516363c6cb851709fe45b406d8b88a2db035c577516980da01e403a8c5301f6364c6888d8f02d215642af816b035a45a46cb851709fe2ab4259916ca343036463f51418c6245028cfc16d02de0f9c023802aa33b16ec0d6519b9bba46646e3818522ca38e28cccd551b8e3ddc68251978382464a8cac5bb035f05a40b581aea32717f41b9855f0ca217a43b1875d09c5464638f840ea2d70d941b98f8122d6013c17b518f86ca0dcc3158f8122d6426c395804f231b0d2417b518b806600bc6464451809e11428c4c0170bd145fe31286baa2f714540ac83348bbf177c350515580be10126c5c16d02d2013c09a4a0b8ca2432a01cc03912b30d940b4836d02d60f740d5432587ce0fa421f4039941600e46cd816d02d625640ac815706420c946ad917b0abe14842ac851507d205b40b7802b037e08046994959941645548bf852102da15442af816f1b1622cc67784eb09a625644aa802a916705b40b485510abe04d44598132a2ff4554649837702da0d940b4816f07ce41fc015824d127224bc05488fea2ab282c01c8d9b192645546ad917b8402081c699804518a545568aa8d8f0c6e14842ac855f11a214648275155805a34442908d9b02d215642af84030c2a13fc3f880690a2e218c434903d0faa45546298aad011210fc1ff916d81562ca28aac0470086362c82e8cee941700e46cd8c9302d6365c50591551b1e18548b68c53008e01146c58d33041608048c08d871ab6364c16e889b22ea36ac42a8d11217a01a42828404a2db083c1038d871ab623446d5805f005a05ac8b491751a223ba43e95155941600b46cb80391b36324c8b6915518a545b62108d96a2ab05b40b7820d041e34cc6c3907f22aa362c20c8d93113603ec3a2516982d205ac07d917f1b25455602f805d00b6363c6ad90b51a21282e50591811b2d282e01c8d9b02da05bc505802b037e0704545cd330402356a505c03907ce0fa437dc08b087900e664988910ac605b42a8816f0df600e401583e707d2362c6c78a8b1b2611ec22c8a0b22aa1b7c8bd51559b2e17842fe83650aa2455434c4a0b8a42364c2ac85510b7616c45054a8b992605bc0b686fb007200ac21883e91b1e10d4629805f07ce362c6cb803b02de05ac545808901ea03ac66149c99b2e0fa46c783e71b1615642a8855f0ec61d746d384e91b56145426884fd143900e644885fd06ee0d942a881bf0bc6093401c8d9713921ba434d91558ec2103a4e4c0391b2e0d941bb81bf049a178c0e088910bfa324c2b1836d0aa2364c2158d8b08f6116434e86df1b460a344e486b3142d225e394840e8073225c62980390846363a01cc89718a6324c0df8d33007207046ad915510aa07f46c3842f1b1644343b18da6a2ab07046ad806b0c4606fc699816d02d642f43f8911b080a34446d584f502c20c940fe8d86912f06fc69981c103fe356a37dc891112e1bea545c7cf0f9a40f485e9137229a369c3aa8daa912f1ba444b841b1b1e409482f8cc30922368a44bc37706da189431586291b460a346c7916d0922330a37dd1691b162a2c62988971b2e005400b88910bfa324c6c990bb08b246248c586df0ca217a434c86fb0f061c7c6d385f722a9462e6d1864b1b26365c2ac85510b7616c43698c1aa313225c5459169230f18a421d4897802a005c44884311b26107c6c788970c4a45ee2448da2912f17f41b9855f0912368c3288896951745a454584371b2d45c62eb86a09517362c022804319de0d941bb824d192605a42a8855f0a42134c27584351b2642ec22c8ad716e202a4545516980a6011c0288d3318a633bc10481ff1b0e356c46882350c56426c6d58d1105fe016c3b38d970a02450c17e8865229a10546c7489186ee0d9412991691b3e324c4488d8b00a6011c6998c5322e208341048d9b0ece361a8b8c04718a6365c0298d33044e15642af820d041207fc6cd8d871ab6234411a8dab0a3245ec68848919926367c8b485630aa2157c1f785f508be12048b882271a66013c67788911b2e13ac2698b2691230114629802d217e217c3ea8169155202a4044805f00ba016c6c78d5b112234428b8c5510ac60fbc2408c931b3e0d941bb825322e146168128cd8a307381c8c0c16902d645fe2dc81aca2fb117c85f517b8a022b6a8bccc73008a35528bbd17700a6011c626517798b6011469d5175864243fa8b9c05b228545c622f8ad6a2db05bc0b580f2a2d30d941bb82530ac605b42a8816f1b3e324c8b68d3322d211fc8b88480a2d334cc113816d02de45a422d845f1b26362c8b8c3e7005607046ad842922df07fc629516d9926367c1b2837704a6158c0b681690aa205bc0df907f005612046c5845f1372261c0548916a2d705b40b781db037e174c015516982da05bc4da89b90055212e2c383a110951ef627e87bd2235459e097834ea2cb0bb40ec5161815e) (ReplayFast.packedGroup 6 0x184037818302da05a42ac855102d61c2c01c8159143606b429985bb151609440e6406183060184021832918dd018619480608fdb13fc58747c182da05bc4f289e700550ca621b81690ab215440b58435233901860c18caf008a01840e6c1cd1b7e353c0fe8d74839b073410582051a59073669b82011ac50186007804100720114023802d091a07341948d1519e6371c0308dbb230246b42fdcdb7091e3312030c00f008200e42468dc70c22011c6d7802d2216215485e82750fe236cc3f6910f209609dc17f84f5198a01848a14329801e010401c848d008a020c1058d0d19ce45dc8bc85f10652353473e84f509fe412c69f4329a30246b4000848f197907361b2837305e6348467e8dbf1a9e32ac7128107059207348c091ad1c06123c66a41cd9baa17ec67e81690aa2157c2758e110652134c3e08a7f16c6203c05481cc995f060c637cc6f1b7e366c50d8d4f03fa1c4c6ba4c6f830632bc6378d5b040a361a637c07118dd32be0c18a1b195e082c10087131ac532be69b82050e2634b20c1c183236e32bc0378d10995f46dc637c32700712a2e2ac855f083a10cc28a4a1b808a2242178c6eb0bfa1a720c1c1830082003c8d383db0071060e8db82f10306022c036807100e6286c8b68d932352330a50dca8b1b350bc60c186071122076c125803900da01cc6c98cc30916363a0c1c429027e15642a8855f011610cc21a841d00ae01b40388517116613ac3e68a1b0c0e22440ed824b0306375467e8ded05e238420c1c1b90c2e330c6498d971b1e060c6774a1b8abe15442758559027e145c50d8c6f195e0bc46a682011c2132be6f682011a7d31be69d82011ba9286e67e820119cd224611f90008f9b157c2a884eb0ab204fc28b8d711ad6359c67582f189fe134c599417382d605cc7038a1b1bb20bc46a8803f0bf61f346378433086a107470a8e211be21854100820b1af2370c4488d250fe2218c81e8e9f1a02010c4594891a2ea0b9a3e6c2f11aa205a40b582091b86441c6cf42f1943637640b98e0705e2003c016804b008a013c4488c6f1a021f346f8841908363854710905d195e217c3ea8207011235e402c87ed04ee33623e6c2f1009e34040228c6f005a286c6ec805f20fe38548c281851c62467c3e690bd22aa1f4c3ab8e34a2ab0bc40b98e0720fe38542188e21008a31bc30a919f0f9a42f48aa84f5001e05b40b59182a33f32bc178804518de017c0168088a30b32bc178804518de017c0168744a30705646924caf85e20114637800f0096460c657507f85e20114637805f001e012c657802d20fe02248c1c0f5230941fe17880450806286c290843f1bb2013c68084d318de017c01687cf207a06148c18e3085e341fc7aa82f11c4205cc70384311c2a106c6f8843518de017c83f8d011436376426991838eaa1ef4058507f82e6381c1788e21086a31bc20d8df1143637642188e150c020d941b98e31226e215485e914d1c6a41fc0ee875d05ed41fe0b98e070862286c2af855109d2362a178ca1b02e6381c2a8855f20fe31bc21982f109d2362c0b98e0720fe31bc2198e1505e2286c6ec841d1be218542f881bf02da0d941b9816f02d6340401e8e9f10aa42f43f88d2500de00ac2e981dd05ee0d240ab42f182e6381c83f8c6f083a37c42198e15143637642f8906d1b860bc46808e7d040a13f427f8d791c6a094469242f182da05a41788132a0ff18ec83f8df107d235248d94f518c163d4283fc0830c76286c2019183087d286e0b98e07233e05cc70384111be210a4637805f084e388430a84251c2a05b42ac85510abe05bc8de8d5120fe014c30691bf1a0246cc107807700f6370c66c8d250a2e3d4427f81831c6213b426a8a1aa37f46f46a8860d00a605cc703842918de109c710820f03ba0bac6e151bd82e6381c2148c6f084e46fa8cfd19f195d46de0b58169220d460e0b99182a33f013423890da9c5b0ddc1b2816902de031c065804b049d244e14a82a082e738b40b989131aa210bc71091bd233e01c48db51bd9c5a05cc2178e21122635440e091b7840235e2716cc6f236e38b48de8cd89a9305b40b781c100fe00aa0b9c91302e632bc24d837706ca352424d85510ac611e40b98caf02d205bc8e08041018d47060b4816b18de47048838dc2a383244c8e051b7922635440ff820d041235e471091bb1b8538b64898d51204a01b463780771c593526127856302d215440b780cb018a013423c491382e632bc24d8913047a367a489c04b0ac605a42a8816f019a352423c4173814605cc66c8913236e35e2489c91318de01740f0802f01f605cc66c82032366370c8e1807900ea37c469280890f9a42f43e9875d1c69470e0b99184a37f083471051b782de05ac03b889104ee03a2079c27701e538b60ff8d78922705cc8d68cd882e7126c2b18551014611fc0b6816f01ee05cc6378e2d1af2122c6f883e900e6105c6ec842308b238848db8913005546de02291b69c5b05cc63780a300e222442468e2c82e7028c0b991bf007201fc8de51bfa37e38b62478e2ca38308246a851bf82e609e466691bd891637c28ddc2350c5615642af807f11a2413c20f8518a3733d440ee82eb09d905ce6bc8203236607fc6e18d511eee3404017848b1be2107c20a8e151bb211640b951b7840235428dac5a5032546ce6bc82071c41)))) (q (q (q (ReplayFast.packedGroup 6 0x1bac1bb836d204a244a01fc06700c21d7453f87551122013c194402d8dd600b4328917e805b019c01f85fd1afa31bc71e81ff0406224411f84f31b8e466401681d91bba459415f8e3923361bf45b14067807e158c2a880670bf6042c07983e900fe105420d8d492376371c1048d55009611ec449410b8bf6019c01f87390eba1d5409d8891047e003c8b540f380ce17ec6fa8061083e073470c856301e615442ac855f20f200fc085918b02c117ee315887104f2007c03d916903e9058602c8cb31c7a03d4774911a821703cc2b185590aa2157c448804f09e6003c88890791c3237d471e8d051bba016426987bc80cf17f4315841f02da15641b683730abe05ac0338891047e012c279800f03b2426c4498349217645ac20d875522f5019e31580f3007e019c3ae810b00fe443c3a8904e8217158c2ac85510abe1882033c0f30ac615642a8855f00ce32f40858cbd0836123c00040678ab218ac079803f083e157c0b5820900ce0fa403f841b209e352428c91750bf5019e20f816d0ab2157c0b5851500ce01ec0ac4067883e157c2ac851500ce37a46fe8d1b0a021e5c5a14067807e03cc10481610ec6019c2488ce3197633843cb86fd0e8d07360b48245039a032c02684750875019e31580f3007e0bfc887909b03ea003c13c889100ce04ec3538ce3092237f2353c03f0c560bfc0fa82792136003c4488067027615642af910f01e6158c2a8875d0c4305841048cbd021712440854161998a12446d9413b9aaa38f4104875d1b8d019e07985630ab20bfc887862b03ea09e484d800f1122015c01f86eb083e15442af806720f238646aa8df5229a00cc43487d5011203d40e68cb280cf18ac17f909b00f6015c88787970ab2157c28b8161060e019c6f48db30a021d8c61886a70275019e18383650aa2019c20784910ec633120b0ccbb0922346a09dc55106ca103c30c80671bd237e469f85010dfa06dc2fc8a2b21f5019e2828c31186612443d588c519a100fe030803f01e618ac620806702760bfc887909b18be45b40b0413b80c2019c3ae8c7b007e1d8c63b86fd0ab208d4624841f0abe1464079813b00fe45b462f8c730f2e1d1a033c03f00c203cc620841f0ab2157c0338c4900f609448888c730276145420d848f18c504ee620862b209e4444639849118bd019e030803f0c5603cc620806705fe1882033c03f0c5601840798c41083e019c09d8621a21e07d462f827902c31244639413b80c21d14626813f18ae1bac20f8c6702da0d940b4836d0aa20dcc19a875518ee0bd420782cb02c204ec0288c5b09a22f9c5f2879f17c5058601f8061083e15442af84e9082a109c8a08c5f18c61224639406798ae319c09f836506da15441b9855f188a019c19a875518ee13b417b84d5059a2bfa033c13f18ce15642af910f18be145c3f6403f80c2107c63386eb06da15441b9855f189e00fc6248161188a019c62b8a7f066207f4181889109e645dc27584d31619019e6248c45020e319c62780670eba31ec310830f0a0205243f983db102a3b240f5416180c200fc6248c4f083e319c375855906da0dcc2af874514fe1d7428c833b18f61884187850117ee05843e0916d18e61aac5fc416180c21d7463d841f18ce00b4028881318b500fe0308c4f02c200fc53f8745809e224201fc061083e319c0b6816b0eba3ddc63d8c4d0c421d1417f880f18b622cc01f800f02b213d4409c7630e7e31da407c16d02d201441a481328e8b15642af816b20b6056c03e851482c3018420f8c670dd60d942a883730abe31140b084f314fe31343b182fb18ee13b426a82cf17c6103c5f3879f17c913ce029889082c30184622841f18ce316c3a2876314fe2244007875518ae313c0b6836d06e605ac1998c7b02c20c1431084f509e51d16030841f18ce3114269803d07be313c0dc86eb0bfa31dc2fb910d10aa216c86683290eba31ec31086fd10261c543da82cf0f0619344f38c4c865301841b2837314fe0bdc11f8f8081c705cc8db806101c61d141948a1a8e8b315c4078c6a81c701844f2841f038e181c448823f009e012c007802d00a607644388a8b0dda3dac0719177188231146398c6b18ce17c473e84f50922412c62f40e3995e01643a28e111956375467e80f501121f5442f80e3089e335434f474580b2083c6798c971b5e36ec82e80f50e8933561b283730e560bda545c9e5001e21c40798a8a883f01841b28373236e107c3038891047e013c0ec82f70ec227940798cd493cb27946358c4f040a315a66ac5632302154420f889100a6012c23d800f236e0184438889315172a2c66c8cd51b6e083c7014cd99b8e083c7124cd5891e32be66a820f19892a2e6318c41091e31ca449c23f0dd6463c34f441fa36e46040308a7f01e6224c6318c4118ae203c635841f0916317a449d18100c246dc53f80f31126286c6628db7083e122c6d94893a30201848db8a7f01e6158c2ac85510abe082419480010dd6107c0858a8b112529fe53f8c4d189e07f462b41cd82d205bc0e64c6f9afa07fc6aa4b63a0f6204a545c63104f245124f3c23f0d3527964f289e694ff29fc10482031a5929fe6b181ff1a6d286e6df820d1a6d0ca6107832893cf36fc1038d6293cb083c1018d74901f082c1078c4c865331ac1048d4e839b091406241838c0e092c0ed40618652) (ReplayFast.packedGroup 6 0x2861be85610141375687f82e69b7f36fc5fd4dc78f3e28e26e1cdbb1b6d36fe3cf8bfe9b770a748524db79b4e2c7a686c0d718261ab4686880880df01bc03681a09b67055428d4daf85220a2c3188dab80e2426a408c3c91021369e6cf8b469b2f1acc6cb4da38ea2055419a4c4f8b12313a6cfc7a31691366e00790748337445c0cd907500f6146a6cbc0db04d9361e15981d1105a1dfc6c34677822e19da092c12517f9364e40f88089b1f1ab48634d8b8d1a1a9a33bc0a302ed19d689e8c128b7f19dc2df86749b0f0acc41683c50f022f8a613c7d9184d35f632584409af31cac4494d758cba08ba6b8c68f012535ae2538c5f1acf03644774d638d1a421a6add13d0bf535560e382f497eb2ea43ec8bf49aa32eec3ec8c249a9b162c2c38d4c9a9f129c07f4d4d870a2ddc2fd87d91761352634585c89a830e142fd412583c62f62090c3af18bd000e0928003024134fe0e382f89a7715248134d338f02086c1be41d1873a074439782f4982716946094d2d977e2f9c5c04d2597762f9c5be4d0d905209b265ec0c319793366370824e91df404440446b197422f9c5b0461d9a1a2ea2242d00503210c5e153814a85630ee40c942af82da0ad4408426b84ca0d6c18b40e781ce3362118c8ef189907a60958230812b3bf48798f968067036c1d9821307221ddc0b1857b0152219c5f387f70ffa20940a587e5103e099413582af056203f411782290c3a07a435884850cd200cc04a90609a43035c1dc8c409a37151468ac81f0ff9344625a868f0de134365f38b6a9a033ebc1008f9699fb3ec43c28fb499e701ec8424cbb99762012677d0390ce533ae79982f299cf0e7c8724c4d8aee19b46264ce3842e32aa670c0a30c410ff61fe8c6691530dc41b1837711513366072802a99ab1104237843e89c70adc2714b6396c60612518c2f505ee013c0ed4a2f945e28c42f44cd18e5e1daa662c4fb0772431a661c213072215dc33680ad145620844228c48997b16340c44cbb8fce2f9a657cc67001e011c827844099570a34653829088931124225822091534064454837c9953012c7504ca780ee426a64bc64b0ded324e15b837c9827035c0c9418d828606325bbcb770bf6304a63dc37d2032086c2f44c5b873a316a63bc0db01b22e2a637c2e706750b6e80283cc84f70e7416d827a98d701342004c67888610e4039904e98c701c483a4c5f81b2168c0c94c5b849e315e16d837c989f04bc0c44c4d815a31262508466945719b45154c4584360902620c59f032530ce1d180c304a507e602581f897ef050c2cf819097cf15ec8984be58af6406c8984be38bd228b40f783328e1f1c3c4574a8b8126095410b82a2945b1d2c3a785e8945702b41174a1b84d6209442646b78d6e1ae42f449e787723dfa149c541052527261c78f8c901f1cc440747cf8b121f3a3a2c5930e8906de30881b68ef712748a8431f80ea0c7a37fc03d1d3d059e3bd86fe812b059c04a496b871e2052353c3a10d4d18861c9862092b301dc7a449138c1645920c2c03d030922ce1c890928fa701a43e9424b8c0e092a194c2e30651073630481cc915b0e6c88f48938b1e44b232dc0530cb521a68558228902b15e48b048138af244d48b0412d825a0622407c2b3025e46323f9c74b0e9e1a1a3f6c57f096e16ea3edc38307991f662ba91308bf715e42fd47cf825e1f3639884ec8f83153c0c447479952329c2b245098a120642080c1931efa04023a2c52311591ad622385710a8d1a9e395830c8c9b0a3414880971fad18862bd817c8c331a5c2e445fd8b5e06ca2fdc0ab02f917e61d58213079a0d74180c30104c9092e025824b03bd107e32786b4831f168c832818e8653043c7b942358be21afc89b41cd80a21f620dbc5ed12d5060e7298f07040e3bc20b0cedf1de207fc729413b877609aa018c16d02de00c2085c6510c5e1aea079c5370ee1020603b90d480cf007c8684057949e046c5234031837e012c015402d82e600b403380f3234a042c071803900fe019c07991a50216038c01c80770c0e003c0ed82230102077417682eb00ae2e241b285511b1e330c6778c93011e124424580311b46364c04486510dc21f3c3ed840f1a8202d2085cd9b041a34ca079c06118a502066cd820f1b0d019e4ac875d00ce02046d5406780c2019c0718c53007201ec03e8075021645b46d18cc30922363a040cd1100ce038c01c806106ee0db40b580f30c5218ac31291ab010103ce03380e30072003c75085fd03ba007c03081bf0ab215441b9855f01e6146409d8f7722da0bb427684e30bd21a0c7b68349069a05846d18797030601e43e6830f1b1e14145fc4183807215642a88081083646520b0c37706da01dc14881f4827717f403380e30072003c0ee801f00c2314c0df837706da0dcc2af8335021601dc0fa82910ca217a439184e28217356c1018d8681e7019c0718039001e17f40ee876706ca0dcc3b082f70a7a362a071c04b0305019e0308c5300c200fc69982091b0e038c033837706da458c7fd88d080cf15640718da3046a34440db862b038217f41b9855f1b5646ec3b186190f2e363c28f8da709c60f8428286fd0bf2019a071c62b0382464c3b389c880cf43ec516864d0bd100fe6ad916f1a6500b60b980e300ce00b403091b714fd00b601f802d0d4a019c11f8891001e)) (q (ReplayFast.packedGroup 6 0x7a20a8c15120e507a61e2837d05163a840f6808b1be907560ea9135214507565a38a39226a45ac8a881e903e204ec0d982b722de04ec35c82b5056e071435b864503aa039c83f41d58256075417c41f183d228e41b8916b02760a347818caa83d304ec51c9135056e1cbc51b8a390e1a04ec1b89135036645ac8a882e3052207a4239813b05c607c42eb8caa83d30ad40e28bad13ee039c0f48c05046222ca781c63f1e0528e65a3913522a204ec51c915722da17948b7c5d3146d45b6171913522a206cc8b58a39073e0bdc8ab813b024e04ac17a81bf01ce1ae451885d10c8a41fe668907f0ee5455e1cf82f505ee04ac17190d11d421bca51cd13502761cbc3919157146f28dc51c86b6946f27d43d18a36a2af454489a81b302760e7c8b5816922760b8c0f88a3993ee11ce3d18a3883e345a4391872f073e17a431f86f30dee1a8423a847303d2062409380e722ae0a3c0f8802aa2d744d4730813aa2d3070c0e0828ca2cb400c8935163a02a0c42040c29101020a328b0c2f31ca6076a8aac6070d35454689a81b4a28b1cec3ce514385661cbc3918be2a2771e0489d452f898214bc2c283fb09d1450606c84a711de449a89ac13b225b0e5482b5127876a317a649c77f19253ad675a8290a23f43c40628019043a455c75ac28b0c62426a6fccd5116f92ec61d0907696e72dcc5ad80ab176119663d18b6e8137026c32c4df1864e010400c80c497a337c46fc80f501f23ad209dc13b1af206d41a68bd096e702a45b941e98b1a0e7c0f4413b82762d1a888c511064e062209dc13b2222068c6cfcd9f163d2efe5df87a3175944465e8834d0365443626485649b470f1c6d14ce78e62339a097c7310b1204ba78dce531e360bca6aac70d1aa9394e179860b05ed2f467298d7917a1442e3d18b469ca72d247298b46a1f70eec06d86b30b42128422387ca9ca7394c3d18b1ea1cb43946095009842640026c7c0d71b1d04be09790089b1f363c60950e590160d72868c2f50c0e28c247cc5a111f1431e056866d0459412e47d879ca02331245d8444988920df27fac64b096a1bc2729cbd115e2068c1718add16922b1c10980d70d6633125e8cbd1155d34fe1ee8bd5878606b25e8c1b517a234fc1d0904b10960c34207865d0b163fd25e8c2e317422f440548d3f0742412c425830d17aa19743ec87fd103e08b40e382f506d2394a5e8cd3f0742412c425830d1a9219745e88ff5a0220e3c05482131fea42ae68a822e97a3412c69f83a1081e159c186865d1a92212c1718ba117a202a47fa90938ffa2104624502783c20cca69fcaaf036a2bc41ca816320960b8c8498bbd1cce0e3c10990ab054e34fc8138bbd04260ecc0a58779186d34fe1c787f7103205dc69f8228a1570e3c17a82f7038e045c855509395e20e548258393202202a41098be70ffa207c11481c705ea0acc84950bb842608a2804c531201142ae7ca8176a127058c3bb8393202202a41098be70fee1ff440f8229038e0bd41538bff029534fe08b8d3ea0ff1d4c28785ab034141ee3258772984f2f9c61350618776036c893504b8e5604ea81cc1ff04c9409e1598bfc9ca70a841ee413b955e2bc48088e53168e084c5f387f7104a2d24359813aa03716ac0aa81a0a0230b8c56e43018ef20c025ffc3b307762ffa800c6af19893fee32e85c89feb0e3c3ec8b769faf2e043cf8b7c9f672efc3cf8bba86030c046094f959a2a08a2180c80510121e4c41483009f1b082c7cd4dfd900237f233ac67517cd2e761dc83bb173939ae85982649ccf2ef40548b7e9cb7399c72d820b1cd53dfe2ae854f09d51ac65ec8b6117421ac40548f7d8ffa207c1164f4f88be3d3a7b5c7f70776400c6094dc38ffa02a4109881f04510b8e6e182e311261cac6e14f498942036c07f42e385c606d2781c6350ed5142625f859f0a11395672a8f611fea39c272ace55040e08347a54ee983fe3aaa45cc8c111713b26036807105153abe07a8e6c9d3f1a347ca83dc85c70d341714e559cba08047324e5381b62bc2171c39d05c638d61e08e25852e0f72399c5db0bc21aea171c2e3078638d414e8dc303461ccc1598e249c7b1444021801b02691cce6e18733073a1864425877d02d6406439586a71c4a1a0411f8245056e0ad417c8135002e003c2f4907515e2394c3128e3c9ca71dac3168e3d96922c445a28b2b155e1ab40f180ab1d5d0b8e71a829d1b861df41ce861907a606b40b4858f1126421c34082450f160b8c0c44e35873a38d41e183dc9c7318c435e4e359b8638c66bc81ac8e670e743998693061938961ce872b0d4e08fc17a4e2183ea402c631862b1ce63ecc1078fc89c33006483a4e158d1a1bca6f6c1e31a1905e605581789b87370c6f683c11cc138461c985fa8d870e4c3614ded9bda36da703c63f0ee137b66e183d11b860efc70881e11c0e07d48798c630c560efc1e18c771bd938466e183bf1622381c7088e1515e2036c77844e3898e1d2439184e29c2b078c5784e119b860f0c0774e0787a6370a701c2b30661370e6d38b1f069a370a6fec8f10f11370e6d38b1f1b860e741ee4df99ca63a1407d8f029beb31546c4820f1b3937c67298e4701ee39ba6f6ce53012a083c7834de99b12357c1018c549bbb1f9c31047c1918219ca13dc39d04f608f417587c09bb3393c72a820b1cad) (ReplayFast.packedGroup 6 0xb5a5bbc38b13ba2dda5fbc59d22892fc61d286188ff31fe44ee4bef86960f7244bc587112d125e22384a1092d2fb608d8eae97bf1a2c18447b3a1d21eca5eec023002a0312348c58b0d212f6e5ef87a717d52f563a786a8978f206c6ba4bbf8cba440a3c8c39b081d1a46348872706111aa62c585c9081e19fc34887908b970ee46c741678d521e5c0b385ca8c5318a42f44bbd8e520c22475c65d06110f1e1e3901a8ceb19d45be42c385920b0c475822896d70e245b54ba382362cd240ad09d1a2a20525cecbff17920edc5ed4b7f85522c425b7c3ab0fb5026e142809a96d71fdc3fe814b103e21a61ad82c1045109b629e877282571c343b5403384da04ac5a38aaf0066196485288690ffa210456e8c4d03922cac12f865d215100ce1368033077e0e5c71241ed83da0a2a5b2c24f16c3012c1bfc60103b90d7615d8721098509b61ae90a484d309b41ab826886bb2d1c1ae829d06fe2aba4ecc2091dd51876093855b21590d765a38aaf06ba0dfe1c9865910d22bc46e18adc86bb00cc1df9044806700cc0da409582364412019c03301420e5c1ec835d00660f641cb80a1012a2d945b58b5b068207247ab8f79218233f204acb1100660d7c1b18095072e0f6430e837f06820aa443487fb10662b740e4825f0f0a0b4a30ec0a1174602a477e8eb121ee447c7ab800f00823ad4736820d03fe3ebc7cb862b194d02560da803301420e5c1ec809506bb2fb45fe834113b10256019839707b2028404a8b6516c22dac5ad83b30682084c6c2835c812b00cc1cb8efd02c60f641bf8bc7012a2f245d48dc30c39025657883b3012927761c58575023605ea4eccbed177a399c0e48eb121ee3d5a434cbe715b91cf61da8bf68d6308441294033806606d233ac7a716dd00ce01988372149097e0548f7d17cd00ce01981b4824b014c39e4033968e02845ea803317ba2ea45e4861d16d60e346e1403397aa049412f8efd00662bc4150886903c60ecc6b08bee86031fec41982d084bf0f741d483c3060219d47da8d850f0a1ac404ac1e306ba02547cb825f1c411ac65d081c90d610c560a1859f062a40540c848699e0607d232cc0a1160504960928ebb0e1a028432c8bdd17522ff430e8b6b071a072405487fd0ff637f440f88330cca21a45fd8bf1106f0a6c82b465981423aec7bc81250e1a20dc5f8865917da2ef460782a903920e241d583cd201e0b4a32cc0a117e21c344ec8659071a0aa44ee8bbe93b302846dd48378e1a02841e083dd053627641548341173a2ef47338b7f186a07241c482d31d3a34dc69c8835106e032c40f8ffd045a08a461381770db21b54108811700023dbc1be842708623dcc08a9052973b1c341e083dd053627641c6834105523f5c7d989dd83922e745f349d981422fb45b28beb174602a43328dfc824b04940da403381422fb44ec89dd00662d92092cebb1a7e0f4c77e80a1035a2f1c61b8125071a34b45d48bc90c3a2dac6e1c1c91b8504965de8e67024a072475390f71e9934b65788bff03c634b46b08b5b04260d7261bc1f520ea30dc2eb8019044134b60b18bff17df0d741098adc978f02845f689d913ba2d945ee803380662f1a1aec38d0eee0aa43d9835d1f5a20f47fe83130f2e34b25ced0e90ff519d60508bed16ca2f1c5c78ba317de2e7433a4efd81423b12019c03317453b16588834116050c06050834116ca2f1c5c78ba317de058c1c780d704260c0275dcbd503692e0613f81a08cb319645c04dbb97de1e8c5ef4bf19b762f741a28bf09b770d041a18bde97ab2f546dd83dc9d5f40a416a4c3782d643cc83a807b0342006c2ab8f7497b3004c00d808a8e5b1cb42f44b9b97b230dc1dd8b9a9bfb15ec1c98dfd0c412e6e5ec8125186e2e6c6868c349d2f094c1278e3d80963b92392c023002a031a38ec3ed07ce13a238cc04b00920bca2e0c71d0b821c62239c38304550b8e7588eaf1df904ee1c1822e814304ec6bc80a0827706d41a6847305660284171813b0e4a163c3958c058742434412b47258782465c1d0877d056644ec80c8c0504de212c701833318361d3c3924c1ba1624582602c3a120ad1c961d080170e4a2eb617b804f05e922460c08f1a88e711cc09d83c101420e84171884b07ba30141b88bad081e224c186858b16e6032c25d8c1b1d762d14448869d05e2407476086cf1d89306e25384a11835224625d81ad168a129c448800105f238f41048e48912319442eb8891001e426c14a81971d563a5c1818b109b3f006400780c8980b02841d082e3175a43441864bad8e56028251cc0a9228128de0128017018927de2d283bd032127d686a8eb491670ef48da447382760f0405083a105360ad61a683dc84631614240855b09e108768b0804505e507c663c878518e102860508b4683d312b4056810283ab03240c440a19b3e04ec050812b85364292050cb471b3e0d34050412787f6414a050c13b05c645440b4839f226a075415983c52276049c5198a350366450c0504127a2a244d40ea813b05c607a40d98231014307c41598151078a0e7c0b482f70256049c0c080a10ba628c2050c02b01ce0874050423183e211cc159839f078a05a489d914283e30f140e0915b032e380a0f4d151226a075409d82e303660acc0a889f513ee0e7c1e281692276450c17b82f50256049c073802b043a))) (q (q (ReplayFast.packedGroup 6 0x18dc2f44b7d88ee2df2635c2510a29315e10681ff1f4d313e1b4835f05e93096010801301912f6e0df8bda9827163c12b4c0f8a7a1102606ce5505ca367462a8c03840e357a5ffc71921e12ff62b6856f14d52fde1cf8c4e94cb15bc2b58a6497eb15bc4334bdb8386093a5eac56b0ad2300a5e6c56b0ad22f325dfc6070d412ef632e802c8bff17fc30082f497772c6c2918b1c97672ce42918b4096e315bc2b5856916e1204e1c78812975304d48b045df8ba2177a5d1c58d08f12e862ea85e30d412e763038ee6973717348b84b758ada15bc2b58b749727004400780e896ff0e7463d4b798ada15bc2b48b7896fb18146354b7790060642172c2e518ad2dce5b98b7d16ee08041068e5a96fb2dcc10782051cb52dde72f82071e992dce5b98b7703fa082472d4b779f4607fc73c4b739ede3d4c1018e6296d72d6c7cb8f9b041e39925adcb5b1ce208147364b5b840e080c7d7407580ea01dc701431387660c4a283c5930a0d2d164ee913d0e791cb6390872c93eb161c5de49d9815e199c7be896a902b02bc333881492bb3ccc86090f708f923de2a88bbf005923ae1548e9c91970b6c62f431986fa0c64145478d9ac21e342f448c989fe3c02422c58909d507ce03681f2906b3b940ee860706192076008800f01d51f26010801b01d11e36033802501d11e2e6ec820f13b11b767708f0b041a376233acf510c16462232dc2bd06f919663498727061918667bc90c106110c561da834105520c522e5c70705790fc615482fd876a0c5216cc5a101b6399a169c3b70e762fdc47b831285870e2c2ba8f8e84cf058c5b582c302fd097e1d18cbc801b2d24050800d160504b62c483a3017a04b2006cebb168a003458f423183123d541264167840239ea042c3b717ed00360b38169001a0e5c050808503463ca4852877d0b1e224c118821707820df41948f730312006c4fa423183462ffc5784085801a0a5c0b38169072e02143be86190b1e224c843870d0d0209140d183d30f160624153811704622bc456383bb182634342e5880506a620c40ff82d684632cac5788ac7095a0eec2d281e981ae04020b3c00d214a07a41cb8619112e02840598167094e33f20f4c00d03d2429210ac3bb182507a61cb8897052e186405080b302ce08540f483db16222bc435681e31e5a402c79241e9872e186414b8897042a0efc1a581e8842b059c5578af116560e2c5bb86ad077602ac25687f70ffa1fec41287e5119620cc08182090406083c1338bfd0db907a68cb889702ce028405986190efa2abc5958b3501563a2c1229125061a0a9c3868bec82cf2e8c55740d5a0c6125a006c0a1001a0f2c06a8bda823b3de486090f70cb63e1411840d5801a0e041d883cb0f4e428c5dd81c9068a0f3442787e7103620c406a8893210e1c3432e811985a60d6c23940d58f4e2eec1e586751bf202a46a6872911d608b2019cf7921820c32006c0a1160600cc5a2800d163d034e2888043003604e2006c79f04be0f040068add073205a40508389010a1df42c78893210e1c3432e81c91d8a034c0518189022e0ca416c837d106a084440f822a81a7028476281c9071208b440e883316fd02163cf8b46801b2b741cc834b03463ca43cf825f078205a4050838903922d1c3be858f1126421c44b90190e1a1c9c38f865d010a0a9c15c800d014602b40c4811702720b5c00b882f106a400c40f822b06ae2b1c59585a5032204fc5ea400d83920e2417f8779045a206440e88211036400c41988450f92232416b82d312ba25844b18ac7166a05941de85a51166064408c811d21a60354069813f042a1e340068bd505fa2cac0a484ad03d212fc232820f07e2059c36e4085a03244ec1be826f17c60214877801f0052159e3a8815884bf0e6405082a103463ca45ce8b9b1126421c7bc865d04be2e845d48ded1709097e5c98b9d0ef20e240e48d3121a6084c57840338cb2097c3cf8033168e06d41cd88970ace2d6c5d48bb305520d042ba89dd17da1ff43868841061a103c32e858b16e640422b3caaf071207241cd8897014202a4606865d045a207441088331ffa05f45fa856705520d04207870d05a500ce12f803316fa06d25eac39b06962f5435481ef066d30361cd85c9061a032c7bc8ea30db22fae25d800096fb0e6c44b8add03922abc59a80a90fb21ff440f822d0cba199c2e48b2a8067097c3cf8033181d097e0508b7d17d630345dd838b0392309461a80331a4a36fc12f87fb05520d043c290e8984b2eec05480a117d60e2c1cd8897184a354408d87fd0ff6207c419822d04522ff632e835b17f900ce1a580329f670e6c794c3bf17dd3c6e1548bec9e070e6c44b4efd82aa439a75dc7a716893a9e3a48ea69d5f1d243a690489d4f1d3434347058c661c1274ec21307121e4a619c68f1865399e359849697930e343c44b9386b60aa45c985cb179138962d68564858f206c3c982c70455388640288090f2620a4153902704c9356e6ad8c5e9b870e948c84dbb874a0df26c7cff71e911ac605186b09b0b181c34c4bed87162fb44ee4d75a27a34826b0c023003a03a2696c021003603b267ec4bb1e512dfe5bf82d2812b0e2c4ee90290129329e38484c9057931de3468e97061930de15d8332984f0aa416948e18ee223843b94bff8d5a31dc07780f11e112ff61868bfb8e1a) (ReplayFast.packedGroup 6 0x3ed2190c1eb0a3e09643b28067064238a467f85f70dfa061426c885b219a1c543c28e7886431d9430f85f10eb622dc45a903d217a1f4c10388c3030a34ac6c08da909f20c8403d86311ede173483a8e3b083e38ca461c20719ca33b467884f9064201ec3188f6f0b9a41d46838d03083f07e413b84911f1e320212cc4330eca1b1c30f80671bae3174796863d116a42f446187d31a32081c6b48d8d09f20c8403d86311ede41d46ef8ddb04b21e5c20f475b8d8e18f232fc5cd0c0e13e432f875b18f1197e2f886fd0c7a22dc81e90d71f5e44641f987150cbe31c254ac8b7036d1d1e70b81f90e8d147e0f586c70c3e019c2018a950a3e384c2f8863d116a42f43e98d1f1d0610fa28fc1eb1802019c6ce86e71c4e019c6e087970a3e10cc6368df5040630446bb451f9b821ce4201855706de0dd42ae8d230a3e0cd4282830717f1304603384912102335a600ca9503d61b1c30f80670be23004608863d116e22d481e90bd11861f4c68b843318b237d401a82071ede1b9c85b8d651b8a372422f841f1932096473d4c118d8e187c033820f0c7a22d485e88c30fa610cc6fa8c4b16b61b9c63a8491083e3d746214c019802083c2198df50dce414a600c7971b921b9c2198df4952b019c6eb8dd31b62083c2198c5c943b08146cc8c1f1ae504360228dd30be2187c2a7855d20da13a470e863d116e22d481e90bd030a1f4c67d810d1a3d07ae50e80670efa07ac7098e271bd2388c6ce8c1f1aee10cc6368a951c721d947148785187214fc29b8c35185e1ea439d8c110696300271cd01b1aed2a562198c6d152a1e14714876520352a563be8b4f0f4a14fc54a41eb943a07ac70d8ddf1c7238bc7b78da49c7317c430f86d50c7a22dc81e843318ea00d47c790bf196a3694227823d09760a940d480ca983f1e0413c8e3883d7187c3c080f1203a1aec12c863103d622d460f8d690be218f480ac6d51af63dbc6af4c1f8c3e1b0431e86d5040e2d6c60f84331b31307e7b784331c2d2d6e8228c708d8317c42f6901483d7019c0f585f10bda3cb46e98d691bb61d942198f6f16b507ae85e87d30d82187c825806b040a081c0f58e630e76307c022843305ce347a60fc5610a9e1df46348c5d18aa31647b781f90eca31c42408c3f03e2117c60f504b9ae635a42198c511abe3dbc0fc8d7b19221b5435f8f8e943b2874367904a848f013c123504b8f2e2d327fecdc5041e31c250ec067143939e67118de99ede367250ec7971b3a3dbc71186cb16991d6e1038d8082231e5c3658a4080cf10c47fe875b0aae100c2ae87390a2a18043c0877f0a9e06fc32185e900ce009400b837f022236346cc84fd143a134c2688cf11eaa36a23adcffd08621d6c30087810efe06fc32185e9002e0dfc6c682bf010636b43aa875d1cf209446f44e799b3236a468985f709a239e27fece670dde3dbc21886010f021dfc2a7877d037e190c2f48067004a005c1bf811112d2412c3558ffd20ae1e7c50a50578efa198c4b84d4588be03d46ef8d45199124964928663122d3ff63c08ffca0971df450c8a451452198c6ed8e1709a613446818f551c651d1e22f8746996f3794058845f196d1d6e21a875b208b3dbc62a475b886a31c462e85f5208a31e462e86010f021dfc2a7877d0aba06fc8258c7d0c4e1d6c2f484e918d207c42688a24a09731e462e86fd2096311c7bb873908621db2829c79718e9412e63c818509b2216c86681f10e29411662e8f550ec2311c634875518fa13f473e4e6788f215842a78f6f1cce120223cc5610a9e11ec0718478a05318a46ce50278ac2153c2798e6f08fd406e1018dc08ce7193c3648672a02b376c7b78d8ca023081462c500f98e213cc62a4629837e180431450098dce1aea800c2031aed3ff635d8e2e9faf00d40314c7b8f021dfc1f48c7a8e1f20fc387866e8a1f143c7eb465f8cbe00144574fd78efe18d419787529f6b013c0864faf8be2451a7d6d091063d18a63c0877f07d218a27d1c04b047a43827b7c6ed1edd3e6e1028d7a9f1f00bc2f6917c9edf1e043be8f6e9efb1e043be86c70d9231c47b7c23f22a93d4e6b7806b1bcd3d463c0877f037e0f9c30685e88be717cc268845707e53d3630a86171ad93cb62f885ef1bc13c962598f6c9e17115c2fa91af09613b9e1a688369dc30bac87b4ec58b4a0eec27d86b31016412a75dc68f0de93a8e07090089d3b0e842c090769cf7012c11e81db0b9a33ca71ec2ed1c7939e647a84ff0b86149c38d90d7111d39c63a881569cdf08f47994e67847a32a2731c623219d2a560068a949cbf07244ec47f98ff20f3272dc1fd1cd1385608b84ee9c07156c2a684e8989f0e5462783dc9bf32cb456f80af156137b643c85b297fb0e6c18645838b060622534c6c3227a0642533c39b1a9129962b7856914ce2ff45328a691e061ec45314a658ade2ff42b48a6714ca1a2c4fa4dd98a7a190c21c4dbf81c23f323c5c0e1200105ee1c5817a8dbb1e2c36e48fd853a38520bcc57902f119661d28658831b0ed40c6480f873e203a476c377005a19741b282528bf320ac2fc471d8ae623b2326c3b31f59051e8b4864c82630edc47e41118e621c740988147022213ba6a8c38f02f935361d4837c9a6339bc0ff8f989a4b18242004d0d80f618e267ec07b21d90ac606b82b0997b006400780c498f7)) (q (ReplayFast.packedGroup 6 0x6e42fa83e1021a215485e87b522361bf470087611c1917ae05a803d1c1209fc705864f0a0617d43008479002e3a8411185eb03f2328c22f810d1432216435587c08bd702d401e8d9484ff02d401e827f0dca365226bc785144909fe3c0917e816b1e0405a827f0c4a192c35d427f816a135c2f58d9d0cbe09fc07845eb807a100c21e804510ae135c36d80b50dfe40740fc848b0bd6320237fc4d7016a1bfc360c78106f20dbc35d80f10c620a2a26bc0b5007a11e426b86c101c6143c656848b19021bfe0ba8d5f040e351c62a46c189ae02d401e84790f021be413c86c109161bfc7d18c91040e351c61f46ff99823204103841f18851b06656804b047a438432fc48b19ad135e363803d0806122c2f584d719ad17ae30f850284f309e431886c4816b140c24480b50d8e17ac71780e3196a192c713861f8c2a350a2f5c0b50912140c2fa84570b7e31d401a90bf207a22dc2f5848b19be369430080350d8e07e465a80fb03ee3c2c6bf85b10406386c3b38dc88bd7389c30a88e48b7f122424585be816b122401e850308f217ac7138da50c0216f471784570bea07e465a803b021a216442f87dd0faa02d463a805f0bef03ec04440b58c0207e465a85610aae153c2ae88ab0446351c83c80f7011e02d22f5c489007a100c31d848b087a16fe6a38cde8b7b1e043be8d848a3f116464a4503807a11e43c0877d0a06375c300851f1bb6192c34c451f8a06375c01e8dd10f02147c36386cd22fe377a28fc03d1ba2147c2448dde8a3f19742818dd70c0200f46e884790f020de43bf8367037e18942f4801703b6147c64d825308b61b94508451f8a06375c30081f91b19140e01e8dd10a06122c664451d840e35a2287c7810efa181c11f86a08a0718ec01e840309af351c21e441f847a057a086c03b22f9019e22b84591a06038c643403d807a14840338403021a10fa08fc2ed1efe1cda086c03d00ce0114086860b1eaa41b40ed841f09ae17c408f8cf5040a33b46788f6f091a08f46818d07190e06dc01d8f4e89af019c01e8045021a3d54836841f1b6208143898d68823f019c01e8045021a3d54836841f0c2a17c482e903d116e18f408f86d509ae362208fc067007a01140868f550c163b9415f841f0be2185482e903d116e18f43638855217a1fc426981db0ac2153c12c88dd0b5e047c6d68f6f047a120425d411f840a047c80a441f9bae33fc26982e71a4613fc47a85bd1cf9096627e902b0f79043601e852100ce153c2ae84e9021a375c71482591d06348a12cc4d10a42100c2ab855d027e13fc28b8b32821b00f4290855d0a9e13a402286151e5a04346f082590fe20b9c695425990c6210c81e88bd0dfe34240f58dcb040a36046d48f6f091a38cc0db8e3a821b185401e85210aba153c27484030aae3b8c12c810d027e13fc3f8851710ca41ac20f85030efa36342688c2321923082281cf2d0c2a00f43f88843117a18f4432906b09fe14842ae854f09d23dbc0f586d51bb61474681441f807a18543f88843117a157420185570a4204fc28b877f06de0dd419887530c5a107c1028dc91b1206dc26bcf6f1b89107e6b484d111e9043612c8ee3007a3cb4290855d0a9e13a4022810d05ce343c1028d16821b1854022803d0f02107c741810d03d6339482e903d116e18f40db86c7204634a220fc2e71a31096601e852100ce1da208fc251021a344c364848d1a5104366898f6f1a4d00f60868259083e00f46de8e1f041e08146348d731b3218d4246811f1c361244669403d886600f420f85ef0c2a09640338df51ede3ff43c286d50c7a22dc41f903d21ae135c62c8c5d040a06146288c47009e140c33785bf0b8e088c38b82bf03ad140e227845f187e08f44ac8d9f188621c42488c7489af00f420f85ef04b2083c1038db11aca00d47c790bf1932113c11e89591b3e331c43884911b91107e01e8259021a019c6eb8e131b8238ac2198c6d083e143c800441f9c260d9c3be8d230a7a14dc29f841f09ae36747b78e230f0a2d045a78b470a061e943d48b4b164612d441b8b2f15ea126c52f85b3114621d416c441f8efa147a190c6e7183d00f60868067007a384c71487571c5500f63608259083e22dc81e83211ba638743058f5519f600f485f8d990ac2155c2a7855d1ede1d1a20fc61504b2107c6de863d0d8e1b3c50e8e1a883f0964190c32104b2043420f87571b99107e10784330eae31f2190cdcb041e10cc63c4259821a09643b283210ebe3902190c259021a0c840338e2b0c2a37943b2854f0efa15742dc841f1a1613c426c851f96762ce43d08b34883f10cc63e87651e5a091c1758f850c0e088c05886d5016237943c2863d116e20fc81e85bf228e233465b43218ebe096608680670806384c70f86150eb238742ae854f09d2374c70985f104b233ec0c2903d116e18f436a8e171ede366212cc43f03d701141758bd902710436033840303d61b1c28f82591c26043421f42598a3e07ac363861f00ce0f843b2843304b20c846368c790be218f445b88b5207a42f40c287d3188e312c1238fb5099a197a190c1eb0a3e096430f80670642091c17585eb0c0e107c3ad88b7116a40f485e91470fa613347da80b31a4e3e3c0c08c88883f091c30385eb05d600d4711841f1a461f4c431903d228e42fc266845f01660604656441f8a7a) (q (ReplayFast.packedGroup 6 0x31e40fb8c3f05ba239445b88b5207a235c03185f3030a0fcc0028c69188e1c3c2e3832118a2315411e90f705d64042190c62f221e01fc17f904f09ea142c3a18c7c85bb31b430b861318a231f403f887111a237d20fbc6d70bda226c81e88b70c7a185c628807f10e231520ddc0b5012231b462e861118aa06ec61f81eb913640f445b88e4837702d424d84791f46123c6214091808a024205bc4d10f0a305205ac03d016a07ac05b81f7037637ba0fbc629086a318205bc1eb016a02dc01e87810efe153c3be855d037e0b746e78def07be17d430081f71eee047c67b84f11bf6061426c88550372135c2f441b98c1e1894313862b1bee37fc6b6864f0dfa06e43da41f7807a36d4190803d1b6a02dc0df877f0f0218042f4803d1b9e080c6c88d6d1cce07dc0fc8ccb193a117c07a8916864318ac1018d6c85bb07ac05a86291bae0b746e082031aee0c8431481bf18f6182c714807f0c6e44dc268885b20d60f5429342dd816a02dc31481eb05ba389c3278dd70bea047c71484191c2644dc268885910b6230486686cb0f0a19bc33885c108be088c15f90f719590c8620c8e1285bb07ac31480b508ba36720f5c0b5007a0dd40f58dcf1bbe11746c641eb86ea02d419180b70daa18ec01e81eb05ba37dc6da820506410b7620e8c7508ba37d20f5c1eb083a31d422e8c5483d702dc2f6803d18c207ac81e88b70c7a184c7a682dd1bfd0c8e1ba80b5007a0c8c6fb8207064336441908d6c86470dd405a80b708a6047c2468e3b0daa0c8c1038d7e8647443c1918e3f0c2608d420c8e1a891b11742f5445386ea02d4229845d041e372222ec7810c5e4022229c08304fd0dd605a863b091a11746fa80b5016e170c22e86c90c2212342298a95207a083c05b85ed06ce0dd46d88035021a42dc2818c9888a702dc2f687b918ba02dc2f6865d207a435c0868c3f047a07e487b860b08a60afc63c84d103e2170222ec5c3091a184405b86c90bda173c45b903d0c36047c22e867518ba31e40868185187e19cc6234675823e40f405b85ed040e35a46c0810d030a32446768673847a3b8208fc77f0efa182c7aa811e8c3731542f5c45d1805173e05b85ed0c79170e2468611016e1b242f6803d1b9e364463085c30d7e043464e823d1c7a43dc6fd82eb030a33da2e1c20f1b69140e227823d0196224487b448d816e17b401e841d1b9e36442198deb036e22dc81e90d7021a417464e8cf7047a3d5487b8dfb057e134444f445d8aae157431b910f00fe42d4191904f08321462229c41918d109fe31d8df483d700f46e7854f0aba41b46fd818519ee07ac21984e8816f00f405b8df31ede36420e9c857199506f68bf8df6816f18a405b8e788377107463640b787d21e043bf81bf016e18bc2f486bb0c0e1b9c6d040b7816e3dbc6ed8e2f0c223dbc20e8c71006a1e043bf81bf1ffa081c6bd8637221e13e433a82ff0646349c71980b10832385c280873e816f06fc05b8c7b0c0e368205bcd5f040e10745ad40b588f202d42f58e08816b02d46e8803d1bce18a470285f10376382c0db88b7207a043405b41bb837636e401e8de70c52123470241bb807a379c3148e0504fe383405a82231ba230ec3ba81d31ade443c03f82ff0646383c0dd8e0b10e236520ddc6130dfa17c41ef864f0d9206dc87c88b7116a1e6c3cc883f207a22bc46b86730ce206ec00281bd0e86114c22e87870b9e44620e9c03d1bce09fc70680b51ba2140c0e986291c0a081c0488c648a0718a47028617037217c41ef83e90f0215843bf837b0aae153c0df8705048e17a47078cf90c5e1bf40c28fff1c1509fe01e8de70c5238143bf877d037e182c7aa8c7b04fe047e3b2811e84ff35bc1028db8816b00f46f386291c0a11e405a8ca30b86382413f87151c1909fe6e8845f0a0636e43c2827e891b083c1028d9518ca12346b7427f84fe083c2108c648b871e043be8bbe8a0737442f8845f021a40f445b878504fe1d7c7078613225109fe3868dd10a9e1df42ae8e0109d2134460a40b5807a379c3148e051ba2038c02590f71c12076c15f860b1c1a02d41758cf90daa023a05ac03d1bce18a470284790e2d023e2f8818516c640f42e187b8807b00f423c8503016a09fc70285f10c3638342f5808f0dfe328c02590f703b61c5c1758cf9030a40f445b8d950c2a3e8c66784911c161d6c80e47179b72083c632841f1b291bfe01e84790a0602d413f8e050c3617ac0478e090be218543c0810d207a22dc37f8f8505d636e41028d6f1b2a06dc13c8e0a8dff17c4086903d116e117c706854f0efa157467c84f109b22ebc60a86650c79023e1118503007a02d413f8e050be238240478e0b0c9e1b2437f8ca308be33bc08646ff816a00f437f408f816a00f404780b78dfe328a047c0b5007a3824111850304fe38142f8878106f20d9c2ab836f014600ec22f810d04a6216413c87dd1ade081c1028c651b7201146a38ccf011e02dc0b882e70342441a30dc5f10f02182c6ca850f03f23824651845f021a21644608715044619cc70582791ade081c102861a8e2b182c0ed8913008a36e432fc20f18c9186e632906d1b7109fe01e80b508f209fc2f5c50f1b2909fe30080b50a0600f420187810efe06fc704827f1c16186c32785eb0bd2189c3158e0f1ade3d4c32f8ca319521bfe11e8d948cbf) (ReplayFast.packedGroup 6 0x22dc86b871b011f1334038cf6d204e3652033c4250009018e0028f51008a18ac01e84251c09011601e8005008a10946ca4045800a1d9c03184250089018e002812506f60dbc799827b007a3ce47024045800a00f46b7842d040e319201ec005007a10b40228067000a3d4403880630c6a023a031c063000a0494022863b00e2422a047c08f09e60242047cd7b040a3712038c063007a0014306854f0aba41b40384063800a1834031849b1eda409c3c083e70efe432c6d2803d0912047a031c49b000a3db4813803d082e018c24d80051eda409c01e842d1b3200143068f510c5a126c7b69027008a023c05b8cf1048e0242047c005007a105c2168f510c5a126c7b69027008a18ec09282bf0162023a05bc005007a10b424d8f6d204e011431d84d51b5202c68368770812336241028d5e811f36a42f78d911abe36b4035808d8dfa446c86c871a808b00f40338005085e388c2798d9c807b019c002803d008a0234314902909e6388a046c08d00090116002803d00ce0114046cdf309e63642022c045093600140469027082602c47b6408d837e00143068c7b0c7602440028067201d0116022803d011a40a46c8408d84fe011601e8067000a18340df84f31be637143148c7b1f36388a01ec067000a3d4401e84f318e201146e28ffd0406388c3158d7a808b019c00284f30936409c7b68f51016210ac71184891c5e18c4022403d8f0200141f3877f0c1a0234865803c811b00147a8808d1b3a189401e408d8c760014046812480cf023c0338c5503721974047810d0936351c05b41b98b7e023c00284171b21047e002841700a6123c0e9410d800a023c033842f18a902d6245848919bd023e03380051ea2023c21786290c4a31842448c74811f023c00281251cde126c8138f6d00ce02d405887310ee502d632e877d085a138461f8c6d08b61b5c0f88c1c811f00140928e6f0936409c7b68bf71e660a7404785390369023e24d80050cba3d44047862d0de1023e002849b204e3db4058908b0249019e0338083093600147a8808f016a40a4220862500c502d603380050936409c7b680b1011e3d4430681bf0c86020c2208c7b1c71023e31d80670106126c00281250c1a06fc2208c7b016a39bc04740b58aae00141f381bf0c1a153c3c0856106f6020c24d863b00ce1104382865d024a11fc7b6908b0163001430680530a9e15748dc4071848e13b2033c08309360014215841300e200140338f510c6210ac048c125011f020c046c37906f60dbc6068df480cf0014209842b0106126c0338071a04e303c7b64067800a104c031cd91007b12246d24009834206b2002c0b50936001404180090c5200f431b807f209e14dc221403d800a0024314803d1806367201ec03d001218a400280b5093611e40318dd71aee115c03382031b82047c714877d0f0a2a3a033c0090c52001405a849b08f203e407d8cd71f4632b2031c0050a3a02d401e8005093611e422b8fd7207a22dc103820f1aca047c47286131b061d7c031403d801218a400280711c4600f4022c2071af500f60388009008a38bc03f88710079011601e80711bb602d400486291c461b443088005037e02346bd8c7b0c1638cc11a8e1700fe443c31b8ccd008a1164658804b047a075c82782bf0a1a142c76882eb00cd023603880090c52388c103800480e3011405a849b08f2038c287851f016a126c23c81f6808b02d424d847905ba002431480b5093611e40488005006a020c0048629016a126c22185f1216e40f445b8009000a02d424d8479007a083c103850f1b8a35ec3af807f10e202c471786130da218f201ec0090c5200140df8d9d1b42081c3038c7b1abd002605a849b08f200f402280091be5011601e8dcf008a37bc05a80050f023f5c81e8207116e36446b68279036e37da022c005007a373c01a80b5093611e40df8601008a37cc2fa8457217e2164460808d0446023c6fb86d900e1023e366914a811b00f46e780b5008a37cc22b8005006a17d485f88550c020f7c3c0877f037e3e0475080170bd218ac0dc8d6d1bf6080c1768db480e31e043bf86250bd2192c5084045816a126c23c864b0b79001601e80050c523644002803d0c52318445582231b9e180405a849b08f21e040df850f03f237cc64e85f508ae043442c88c1008a1b1c36681bc808b1e043bf914b1bee18943728a110bd1001601e800518c237bc022808d193a022c01e808f1be601c47a681ea811b02340dd41eb816a00f40f58dce837700f46c84185891e332a05bc6f90d81023e01e80b5093611e4004c50f1b21001605a849b08f2001405b800918e2143c62a400980e606ec19180090309023605a849b08f2107a033c08f00cd00260dd832108420c8c3c08e2f0c5e17c405a889b207a22dc04680730c7a185c0048d7a86470fa405a849b08f21e043bf81bf0c0e143c2f4862f1b490c861f487810efe06fc6ed8ddf0c0e18bc2f441bb816a126c23c81bb05bb376c0fbc50f1b1906ee30880b50da217c431e88b7207a226c039849b08f20614071850f192906161938cb0816f001405a849b08f20246711850f1b3900160488004801306fc63d860b221e18dc82780090aae157485a8ca080c736042a7877d0aba13a405b8d72800b06ec1f480b50f021dfc0df8c6d18ea31742f686d70c5e0f7c22b85e90c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7de2f085d30a3a1a74033810d0ec22ff20dbc06708ae258a05ac1b7016a07da0dbc64b0efa0616033810c816b1df4033810d0bc21df42e981850d4202d40db800908621bca0dbc0b50006176c00f829b0dde4214219845c830b02d43be8067096a043205ac00907d202d47058de7030a12446674185836e0f9c2a783eb08f6007c0128184816b153c1f383eb036e11ec00f8025016a06162878a36816b002405a8184836f00241f4877d00ce258c2f085d30d4206dc6f98e2f091238220dbc017004a032400183e708ae00046e881b71945140e1bc8502830b00241f48df7030a379a2abcd3100010026004896300cf14fc033452785261f0a0eac029002e00941d3858f1af2358c44b813903a9147e4eb81c91379002600487330a3b0fa400f801707ce192c37d450f834603aa175c39505d50026004894b0f5225e2004c5e10bb61b1408f87330dc2440c2a8854907362ff42d783210efa1b9c1f48029003e17941f683c1106e2fbc35387590eca0af428a837d02ba0a14004450d83923a6a08fc11f12e106f60de8a450f5e281a0dec7a9037913662f085d309b21a72285c5950b6514164c9838f0ade37b40be45038006093a279c38f10291396001837906ce0a5c12744e191de064a0ddc297037513662c5869a89af0e5415a44d585664582246c841114d11e641c877a88bf1a94249445d87b62dca22dc8030b65115e24e84a5122d0c962b7856b130d07a61dc81e88643421c1d3858f0642062400f84570a220c9222bc893074e163c19081890052005c27284539af204e2192c3e907ce10ec374832488571a2c843441f874a1a341864413874a3f4a1fcc9dd110e137a1f9c64b06490f5642787da86eb084c1b7c0e119890ce62c383238d1a440a190c017004a299c6b180c8863b0f9c1f6884485ef0e9c0c442eb868e2a1213fc39504fd0b762c58bb084ff0acc1a382f684f70acc1a38279877e0cc212cc64b0df107e624b88750fed07c639c851a812319b44e4406780ce07e40f8858101220d945de903e81231df4048423d847a12442448ef6847b3ea42458efa846b0a5c81841f983ee07e40f8c3e907ce07c421d41f98bc2174c0fc84b30d3107e62f085db0d76007c00b81f9012205ac0b4902502e612cc86d8435046a247c50889a7132602ac8d04235802e436c00f9025124a1b2c6598cdd01ea31ca0fcc4b3086a07e42f085db0d7608d451e8a41047a1e8c4fe423d9422007c00b8025034e06a407589a7018e264c06c80ab190108d61f4801f004a08d45228a190cc637cc71784910f5a336c50381a701d508d600f801707ce00943558c751c5e1e9c3cf8da5142a280c6a281a9018e32d20fcc4b30bc2176c35d891f125624943558e2e83ef0f9c1f4843f03e3007c00b808a83d7169c28a41d78e6e1dca029c0531f79074e2d38516837b1e8450141bb878243120dbc22708be26e2091c9790f4a25a205bc0b713fa1ea452040b78f6202da08fc7a112f104362f085db0ba617940868a2f1b8e28d2086c10d0f4a1e8451e410d94821eac52240b78f4a281a058ca23143e1e94514409187d60fb42db85b50ac9023e0da808d872a3b9a038c0d91165019e1f4801f002e0f9c25c808b0875018e0558f9280a73f1c2828f42808b184c2f887b6807b0c741fc40378ca2195414840078b9a175c34e40058b021e42001c005007a019c0478067007a011470080051ea2000c70286290c4e18ac003400380ce00f40228e01000a3d440018e0b0c5e18c431680079bce3d4c3de8e0e800700f40338d95007a019c0318f5519f2001409282bf1e66088c0298e6f09e6328c70480370bda1b240db88b7117a20fc3f483392296000c09180ab000e041c0448d1d05ce3192031c067007a011470080051ea2049415f8e0d0bde02347058071036e018c7044071807a019c0028f51024a0afc70685ef00e236e445b90d70e361bf47078635040a35ba038c045007a019c00281250c1a153c2ae82ed048e13b4038408d8c5e18c43168de71ea602347074067800a0244208806681230244086863b000a049405882ed09e637d2033c091021a019c05b8005024a02c41768f551ea23ccc111860d07ce1e041bc877f06ce047c7b6844f08e2094c7fe820f040a17b462890cb18ea3df40db88b9229506e63a68514823f0afc266820f040a311c6308c5104b218d463e410d800a10a40338005024a02c417680451ea2109c08690991aed04361018c6c80cf001409280b105da024403384271b810246214800480cf001409280b105da18340df8c59012236d463d8066812302c4002812505da316405b860d07ce1e043bf805f012237348a687bd1086133445e8f6d040e11bc6b28ffd219606dc6e440918162001409282ed01223d4205bc045000a049405882ed1b7a10a42138c69041e384a058c0051e660114058860d048e153c2ae84ed1e4a3db412f847108de0de41b38f3704a502c602280051ea210a421380b11b8231b405b9000816300142138429008a3d440588c59040a314405bc6350edd02c60028f51008a109c107876f012318d4033c2071ac90116002842500ce00f40228e0480cf10ac0024045808a00f46dc8005085a197a031c4f31b29011601e8005024a0bb40338e0d00c63d4402286351c1e17bc37e878107ce1dfc30690cb1c16183c15f86cf0c7a) (ReplayFast.packedGroup 6 0x4f40ac82790662250a307c17f0be717cc4b6460d81b2353a2f9c46f128d0bf639d82fc8bdf400c62f44eb8972325a13cc1c1038a09e209ec53b0afa169c260813d0b761044275413d8a6a169c00e80271fda39c409e45eb8f4e28ea2f0c2a9012915d63d6896488df1e8c4ba436d8afa14ec2dd417f8a7e05fc2f2912f074e160400a8027027206940c4836d126a028c1d488ff1ad625921b6c0150046404c6a480c882ff250400a8027026605fc1b6892f12aa17d408d818b0efa007401188ff13ba1fdc80180eb08de03641d285e11cfd11be0e181c501b2317c65c8d4c86db160439484ed06da21f20bfc17f125d11164bd80ad130505fe0bf88fe86db11bc2f9417f804e005409989410baa17d40bf833d0bd61834200893506da02ac4a6436d837e25040138015026617bc19e85eb02c616043be85e7038a16a40d3836d12aa250c08d857513ba368c6428e8f1d1a1fdc4ba828112b6133c2b2859d08890d5625985ba82ff17d41c585d5002a18342f98401126a25544a68571023602ac747817f1d1a069c3f384d1128e213c5f68355079917ce2c0872909da17cc2a984b90b7518362fa858117e224d42d485bb08de17840df893912aa182e08d860183923a1a237c9f50e5211bc27745f5802a008c0628bf10e4917ce2f185d5112e27d41d2869c8bdf320c1648c8c8bdb224c00281aa8bd71604394853b09de1dcc276842710f90cc62f4894104bb25d412e8947075624bc1c583310f4625b444b87f912a90976497838b05520cc4013801d0bd60ea41e183c102ae25d449a85a5127e070447f8d61021a0ac406b880b1de63b5c47d825d061e1e722f5c06120321df44b68975002a24bc011879f07ba259414e80c5127223fc0548c9886db250419f894686630d042f4894080c305a42f48331128625040e081bf14fe01840e1801d068234dc0e48939064e0952198c36d02d6070400e8027038a0cc22f4c015004e07140df82f505e61cc409a45e582d21df41d3901886630cc42b3c5670665178649780a9127115362a684ca8bb70cfc78d45d7893e3f721f6c5af09463dc4596429185220fb414540c79d6a006600c800f018d156e2be83fb208e14e42ad84ea83f307e42fd45bf8b7e1fda2e9cc5f094a359a0a7c4c9029e14622e7c0ef1d090b1e1638bc88b8f166415845c3815242ac89945c18a4612fc2d9915309bd019e10b828b202e019c12645bfa00613ea1fccdbf09f509262ba811b07f108e611c824906f90c0e18383031f3d0c167a283051e7516f6006891a8013025c02480088b6f175c1a482b30bb217341f445ad9e662e7423e451f874a370c32c903f0d020aba165c62d207e1944165451d8a7e192c3b4450f87fe02fc23d418f81b2111c250818e827b169c09e42578b322ddc2d9404d809a2df4200860904ad026632980990899002600488168a0b00245bf44d980121cb2248c0091d4d123e0048eae88bb002435444578012450a073c00901cd114e00488a8886300246c341478012051a1f9c0090fe50fb60048a0a87d7002482443e980122f8a1f3c0090d6d0c960048a2c82a700240a943218012457218ec009229d0c5e0048686859f002482a42cd8012432a165c00921410abe00485e88057002401541fb83f63c5c2458fda83f712242478f0e83ef233c19a907483db000c0fb81ed1a7107de001820b040a34ba0f6c20b040235920eac00303aa34e46ac82cd19d1075686182cb059e33d20dec0031a6a32541138da080bf017c46241b78006357c69a81ff18a9048e260852d09d1047e3be80b791ee0df203ac009078a085c159882d055e05bc4768719005601d40f640b5839208b2033c0090c0e282a018c009006200e2014c01321f900260338963001206f405b81b5074e35240ea40258cba421a004c0090245007e1df80b4802f0d1c8444009802e174c014834d03ba007c04585db004a0e5c14e8f29001207ec3258e548053009414e839700ce258c69f8d63023d002601283971e5200242ed83c119c5009601489330052019c4b181b70246299c012849b003e005c04583170b2a0c942d988a50fce07dc49e43178a420fca091c0670246258a0fbc96b12a102d61a3823a805306dc2c78321016a0e6401285e10ba600a400b903f0d3a11d42298188836f019c08f8962816b06dc0338169016a16248068025034612ec2d6801f002e14c404583f2836f3c0c0db85890bc2174c1f583e70d3612040c0853d063906de25a8024830b1fbc68081fd1f1904463258770821b05943bc83bd21c902c618b837c804b0f9c05883e9004a043423e801f002e061437586fa804b00941f4801f07ce192c193843c804b02c400b8025018a0fac1f38ba30bc2174c088869a830b002464b411187d2007c1f38893064e10ec3b0843c821b0fac1f3847b09b211f2058c5d3002e06dc05881db000102c605885e10ba6147434e81b70012005c012810d210e03340888feb1fce3b0c3678a11138602bc4c94111821a17842e9851d0d3a421c0db83e707d202c421c852100ce258c08886d51482270c2cb82270a0904460048fe902221b2c4e14111802e009411380c91d81043628e818481631474033810d00ce258c0db851d03ee0f9c1f4843b115600042f085d30d3a00241f68f0322061a9c5fe85490eaa02c428a851f0a463f847f181111fc9)) (q (ReplayFast.packedGroup 6 0x8c062861b0bba179c0b581730f1a18c403080cd001a19940f6c7a1147d03b600a829f07b20f4c1ed81c1003a06fc0769019011629fa076c29f002a008c06283d307b2153c05b83db0ca6186c2f185dd038200742b080ed0d8a07b437586ef08fe0ea464883e903fa32620f6c1ed088a35dc1318cd68a9f153c2a8901880c30a7c1ed83d900c1194e4e789d10f4217a44e54631939e27144ca89a90152035c63f46298a7e1fb230dc0b71242186c48787a3124d186e05b892107b60f6449387a1123617a60d480618bd20182222c4451b9207f46bf40b7816e23fa2f5c1c1037e17aa307d10f18d511761cd845c85db1bdc32886f884970bb412545f98aaa154c8568677024d130e2c3872913ea1a1433c840f0ed20d8431f84c3055d17d62bb84470a8d17962d481aa8acf0e9c609452d8026003c0ae4107820e0c1c0a4450f8f52142e3d08b22860b0d2418241b1894a06c211cc0030471140e2c6850e88db05ac40842f78afa0bda0a7c5ab029d115e1cb8e34802f0efc00b41238afa048a0eac36b03a90266236809886cf0d9c28144538d063112222c0031aad10c60018cbe87d3000c6474267871e099a1bcc8510bf10c661e2831884d70ecc1354351878a0fa2118c3a304610c161e284568263167409842e586a221a2171c39114550b161dd8d9684f30d24218425d877623e212ac00305c907561bc8452835f0e9c06f86970186097c7aa8a8a830f333419b417f842e30ca099c77d1b75047e0bf813281eb09e401c40c981b603644ce40b78ace1df405b83a5019240640d7811f04f1032605b83a50ace06fc06481d507a20f4c74f852d04ba003428580a301ea25943d28435135903d61e089d10f4a2732064c0b7074a159c0e181bf058a1a3412a90870be902de00a8023016e03142f280f50192061c2b38d49058b0b1400640f587a600e205bc0b701ea159c18282e30b790c1605b80f50ace0b14171c2e31a9106c606d8bf481eb1df42f185d501ea15d40d8839b03aa0f4c80c855122061a74376829b1ac230f2171c3a703690b161628a050f4a27e20d8c60f0aea03d42b3861b036211141d4830505c627ba182c29f07920a940e081c30ad612ac31486e7052a0344433830512fd18a60e081bf1c923ba4000461b81ea0a7c2b38e610bc907161c481c9068a08a41ab8812823f070c0e2839b07a6047a307c56712bd11164d987a9138d0b8e3d48a16833b16644f34161871617ea07ac015003a022c01c8567038206fc0da81b30bca067430d8e5502c203d47328e5d03fa0b8c3b18892816f1df40e181c5073614b41e980b687530ea422245679d3a0182296c1c3037e0e6c126803883ab05ac3be81d48a1712ac2578a0c886b171c06b88ee87af44042dd43a9815202ac4da43319aea2f9a124c4bf04910c163d489988607162c5ef42f78b4e14b42dd42c58f621ea451f4177815205da0dec4a50a1503a62c782f6807300e41e183bf01d20d7c0e281bf069a0bd417982c5037a070415a875503090b1600e905a856b0ad416283051e790b1618783031f2d0ad67db83031e8906f601c83bf128503a60de80e8844f27b43d089e881d300e41e1893512ea00e41138039003a0f0c1e0802301d2005415a808b127207040df81e302c23d2c06b81c912110ad601c83c1003a008c1e180e9077e005401381bf136227ac4e9890d04263c0c1c480d7021a3b7c09c82c51d99089e1e0893e832b1acc0708194837b06f401c83c1077e0ea43bb822702ca0ad44f189c713da27441c6821305521e4c40285c7124d0ad63d081bc844f06f401c83c30f4226b20dec06112bd00e615a80390efa0184307803903820074113865d037a0c9c0db422780720ad40308331044e1d746d6877d037e10d45218a3313c21e943cb81c907ae28ea21ac039056a018419882270eba36b40df843513c6072469a44358bc617742ea85e7037e1e843cf879713b628bc0e483d79aa61b7c6ab433180720d9c1ee42b580720d9c15a4227838206fc6ce8d350402357a066c9c5137e1eac4e04039802a070c00e81c50046089c1cd85e506fa00b401c865d0b920332113c227038600740e283d70c51089e49c82270662159c0e081bf030a0e6432e8bdd085e10d4325847d0c6228ec3338a128c6319b43328a0c8c530df40b48bdd0071089e2b3833107ae0e5403082270c1f27144df87a1138d089e1cc80150046089c062861a844f07040df82270c1d186e0e081bf0c2f3a9472381ff1d350cc60e181c506620df22b3c56711fd183e72e8f5704063d2a2f5cf571cda07fc7cb4567805a40642f185d50ace1a6c5d084b50732005401180c5038206fc2ba83d70bd63a6c75281fd1d6117ae0e081bf0aae03ec7368e5d03fa39922bac015003a022a2b3c1c1037e3d8c7ce83d703fa3ec2198c015003a008c0b480c5007109e60e181c5072e2f6c5de837c84bb1a5c1d28bda83ab0f0c1cd901882ff15d42f58a42827b26544c7879f133104ce4ff89f90f3e2812030c13308de0182099c17f12d9018603089470382005400e81bf07a20f5c1ed808b007e06dc80c406180c2183c00a8027035204ca030c9410c1e06a40d38061027a070400e8027038a0efc2b38278827b06fc4a1825d06820e5c7ab81c91271018630781a7035225040bf85d5003a009c2f383d907a6018480c81d50e6e) (ReplayFast.packedGroup 6 0x12741f2c44709f603843598fcc82bb14ec3f64113822601ec0ae43e3869a44b21f0c1110c961be444c86f70c5a06da094c129024d0f7e14e8f28865b191c37c406380c611744bb87a112dd018e196880112ee018c22e856f02c60f941f187790b2e151a196c32d1e06018c22e83df144e1e945108a67141225ac4dd8d8b13aa058448c43df92ee018c4ee845d0ade058c1ef83e507c61de42cb87a50f8621ac1f089df0d4e2ec432e858b141e1184255891c87c3018c22e856f07c60f942cb81630ef21f0c43589dd065a0f7c53383e10b62253c1f484610cba1a9c48543e194ce018c22e856f07c60f942cb81630ef21f0c43f9159114a0f7c2d984db0e1a107c1f089b7226224521f0c45d00c625ac2558906865b0cb44a4435d84c61dac322835d00710cb622e87a912ed0b2e4fa853105961a1433c80bf8e9a1d2401c405181ae0142031c063017e25820a2c5ab027a068205fc931028a25dc480832d126e068c05f432d92ae15a42cb87790316059419683e6817f1ea44a440b9817202fc0154145828a111212dce0308f5051612d84c30ada16c448081650289096e4bb845d0f42096a1acca670365096e4bb845d07c20d6412d81a309b20fcc78189a287e70f2c2cb83df07ca15a4449870d09b6220445285b3086212ac1f944d989b2299c3d2896689b3253c0b285970ef20f7c1f283e30ad61f0c43f88a3112616cc38684ab09b63c0c48c425b87c20d644bb845d034626ac1de825a86b325dc22e835912ee11743d4845d07c20f7c1f283e309b227c42b58893210e1c3432e912f13e6136c442884108c212ac48844d992ee11741f0842b0f4a27ea12dc25b12451176031896087c3018c4c683e113021ea44cd43e19336018c4c6859507c2262c1ef83e507c61de43d087a5132e2644781839b14ce26245b88985093a240c22e84db0e1a107c186897d019619740568d4b0a6e329222ec06311b2263212dc4a504b50f86498806312c20f842b489570ada1116897896e87c3018c4b0859307ca0f841f184450e72141c444845d12de1ddc3dd8165098724dc3d781a3129111761d3806312c20f841f284450e72141c444888107be224c38684db112e255a222c06312c2164c1ef83e507c20f8c2228507111225dc3bc87a90f761e843d289491bc625bc4b38a671e060132222c44512de0e9c031896107be421c4bb87a90e761e943cb8949128a259c5338f031e52253c02686e30dda24042558fd4888b018c4b087a112ed10c64d0899f14ce241425789a480a3084c1a8404d874e163c02680e900a2073420086050acd0fce0d1890486b31ea4500414587ca0f841f1814501b2168c1ac83f287d30f7c1f283e302c602ac1f443eb8e3e055a1f3c80500e224da12dc9ab028b03641f34063828a12e422283cb00c61174494406388620fac22281450936018c0a284b3129d051612d89370b5214fc248814512dd12462c085ba891f17942dd43eb834a24c20a2c53f088a1e8c48083eb028a11144a784a100c5051612d857f028a26ba231c2b31b4511164a481a7086324dc12dc25b12ed018e1ef83e31a8215e403143e787c20f8c2d190650325096e22285a507c20f8c12d849b0966245406c843084b711144a784631202096c5f885a5077a0f841f1893b01b2317c40288090fce1f1c3ec84951262129c1d383e688c7096c2c0853f0b7615542a9848f08c6255a247c445129d11be6a483a70355118e5f8884b024e21848564445888a240222ec9110f4e2472222c0d90b4a22cc40487c707c20f8c25084948863125443d880d11650fa646a846284b725bc1f48977077a16944a4877702ca0f941f181a9126224042bd825b18bd0d562bf835487e73e0c3eb43eb926206a44a483e98f4625da1f3cd4912cd0f46054866713b225ac75c87fd07b61f9475e820902050ea607381a086eb085c14c8e9686a30ecc857432d87c60f943dd43258c9612d422143218d1e08d218ec21321f50c5e2bc8866860b0d3478180b2859f1bf444e4015802a1172165c0150985002600a8008856b005416542af802a147a13cc0150b6d01d600a807484c7005426c4227802a12420f6c015091d070e00a830481cf005407341c1802a09e20dfc01507e506de00a83ea82e700541a84157802a0f9a0a9c015064904f600a8152823f005419040f5802a0c72064c015062d02de00a82ce80730054157402b802a00aa013c32d081d00763598374802b02dc00a85f300720e5c07a85e901ea00542f980c9003a0c9c2f58039072e0f741e18027077e055c0e081bf030a047c15a83410eaa313c4a0411f844e27aa07ac0150be607042ba81b707a203d2076c7631ecd03362d3904e819300540e181bf11a600e2062c345102501860578d1b12d5008e2d385350fd9005600a846f00c1005600a80230536251a030c0b712d9008e01185bd016e047c1ed83d90bd1005600a806107b60f6406285e90b79031600a8023816e008a030c015016e047a00ac015053a02dc2f940158bc617742ea81c10bce186c14f83db07a60f6400a8169034640643c680c9198210c40fe8cc6804705cc52187a51475005605b829f07b60f6432983d30c36178c2ee801500460314076813d0d7a033480c8061138a290c51d80a90d5a32d2030c0ed0c36018400681738f5607b2066c0b70baa178c076869b002a))) (q (q (ReplayFast.packedGroup 6 0x3b2420484410d263362096c50b05e214dc14e81a3072e04b41a684d907c204441b5849b03da094c051870f086a1312096c50b05e2192c29b829d072e04b41ee81110ee60dac0f68e96825b142c17881a301de192c29b829d07be066c2148589025a060c260864b0a6e0b9c04580730a3607b43ac84510df11c662b6856b165d10a629b819b01de192c27a86c90306034c38b841d08521c3c06d8ecd1e0e3c0477f8f051de241748908e628e2f1bdc17686c48307060c06d870e88b7166422d85c683af22640eb4715962a1e8458b470f95ee1e8457a45eb87820e5c23581bb0bd6407c80e913b059917ae1e082171d6a11ac00d85ea881b103429b86771a1a146a382c0bf0ee1091e1268607048d1bfe3e48b9302711bf676483268c0f094c303824c8df70f6c285455d8aba329c1be44c7898e329c69980388ddf2bcc57b8ab901aa2baa2e5c0bf0b9634ca285c6d70dde142a318c6b30c61142e2fe8f1f0df6142c0b890348df71b5c37386ef9ac63c7a373c7a90f5e2d3a36bd07d0f521ec45a646d58872011c22046d18dee1bd431f81b68d9f1cbc32287728d9b18cc31384408d97101c0dc46c98bb217343a687370ed11b0602590dc8d7f2cc45848161156905b60b6910c80af015c52b44a38946127454646bd89f629da33ac6bd0cea1b1235ec5d922251aee2c7874d055d010e02182e688c70d2423146b7893a29521d1c3a302d20df469982170d891aa62a58eca8d37100421f444b9a6619da05bc44b016d1a4e1bf8125087d0bce17d875905e51a1e3b482ef0ee119de321864900710ea61e483a88ceb0af469946738a6e1462338c537029d010e05e804301d1132601084c91f1506be0bf81ae8c9b15a4326466f857204ca32fc21705320932326c56b182d13a60db84e4898b2b343d08aca88a310a4274432986522a6c3d58a9886531e843d28a9685e34144146c7a10f4a2d2a110c4610c6a0c242d7810f14b206b420f83df1b160dd414e868d17e20e6c1e183dd1d2e1d8c10888fd0d4a2ab45a1877902c60a345f98bcf04422f82146d0fb15dd08861c5864c807b00f42ad81570519057e449811f0ec61ae437b410f821e0c240d48a59094a2cf2087c4610612197c2c7832314ce043c178815f0441092e04c8e248443224c2c79103073620dc125829b1e063ecc8d1876316fa0882178c4c50612043c05181a914b22cf4562843515dd043e23083090cbe224c074839b021e20dc177829b0b1e0c8c2288a67039a3c0c7d991a30ec6034c110ce55221e10fa087c46101d2043c23083090cbe224c2c7832308a23c0c6bc811f1f66034c31f822120ea3952110c01b001e04e2087c4610efa0c241cd81690cbe163c881867906460f4c0878a6705e21bb41ed8893039a1a142628f031af204e40698011005208841be832902a60cdc666843c8cbf0c240d4865f14b1199614b82170461197e0068635967e1e945a1410f8042043c77744c583460c22237c1570de90c2623084c50c6a0c242374635861218d40d54309861216a426284610b0212e429f85ba89c3036427046358612131423081a5202629645a18b2915b62b14302c0ad0ae9131659f84c51639035606c85a300e21aac06a430986122cf21bac3a50d1a0dd420f44db9b260852184c60508c2296431a84db0b161a2c18486910e3e055c7fa44db88562fc432f87a909b5197e5b68bab03622f2a31ac6050c6a06d232dc0ab0ca7363c6a0463588c2163c84384130cba2c743d4846114b230645dc80ad1af22fa43bd8873104602d2318c0db071607e2262c7a7168504a626281288c371a4c34080388c0b18146038c2b0f4e30b2302c6050f621ea4618460598121e9460545f38c6a1d4a2f5d01f057905f61c5817c89df0a5c10b8397046a09343038247024a13ba00cc01921a917a680f865a8a8712dc69d447b895a150a031c47b00c5179e6ee88048bcb3dac70845dd8f560032230c461168115d625080d90ae911862ee84608bc70d0c1e645dd8f462d0a2ebc0db094202ac2d8455b8efe4232031c0630fd511ee031878e88c3118452c8b1d08f6175c2ad81a9034e2ab45a18ac500e220143f3862117ce028c1908ada8ab72cfc0d38ac503522ab42ad8adb01522f9c3fe87e50c19156e0d38ac503522ab41cb8457052e085c1f18f29067a2c0458782a90e3a2ccc8a080a3046a093434a82470ab5175e58e846114b22ca40d48aad07262d0c0d38ac5077a356a23dcb1d08c211ec5778a590bae069c56280d703522ab45a188b3100a1f9c5f384c315b5175e52c8aef03522ab459485d707260ee46ad447b88f62d0a2ebc1a71589056646f815882571be432e81bf0255130e14e84c28bab14fc83d43df872e0f7a2b9c5730e222f222dec08d05360e5c347821706422d9437c45b789720962171c21305c516c67fc86208aeb23bc45945538d1e030c69d454f887218cc633454381ae03fc3f087e3200620e42a182b0864b0fec29e832482ff0a640bf40e78572039a298c0c31ae1147e1d6821314361f6a189c2a906250f8e14b83e28a0f14f425a83fb0dee1ae463344db97ae2dec0d88bb889b30a7426b446188c22d0a261c68f215111ee3cf8b3e88c32cf43d08b4088bb007c67e8016888b163c19144318cba01821f9c5a307e504ae095878887e71abc07084fb20c6175a1f4c59707cf) (ReplayFast.packedGroup 6 0x2761cd877d0b560f0c0b584c11096161c81f840f0aca19e4226809d013e0f1c7ba41478b2e1de4223849d0a8e16cc25e8521028d15360e482288a2b14545ba450b8ea2142a28acf0316e1142e1a58110830f1d441a581870e81131e1cd872b0d4e362c26b834d06d24342254c72b069a1db2251c6410ded124e1dd8ab888f32bdc27d8acc886f12a42558a5c886b1ddc2fa439d8b260e721bacd8b06e90ea636385dc844300841104279878a09e21bcc38306f10e762b485c0861b0e3c2e14075873a01d2170c56f0b65091e2528a5483db0eb41d88bd283731cac27186a70ed21d3407a40bb83721ea405d8af683732ba405dc0bb03da1ea43d78b4f0f522b343d487b1169a2cc427d880510121f9c3f282471ac606e2123c7a90a162ad44b58ae283db02ec55f8b1907d22c920efc56b0ad22c9a05dc0bb0f5e1ea45a780bb0f522bdc05d87a9166202ec3d48f1f0a16421c32e8a6115c606e405684790fc506e6530817115c5066e567896b154105c60568f48828f0eec359879d09261ce4821413d845e04be44585b2817702ec0b88ae91632062c81b80210217294c18e8ad481772a9c574802114a606c456a404b89c61cbc01c404383be013c02580e88043142c0108297072e3ca4021850b004216bc085817f064206b406080bb0b5604f41d48297072e0f041ee819b0ebe19c2085c5af0a1600840219197052e0e5c1e083dd042e0d342ae8247035a042c0dc4043804204bc285808d06ea010a097c50b00420a5c1cb8f290a1600842d79197052e0e5c1e083dd042e0d342ae85eb0216424440e812f0306051c80e901f0ca20af40998698821716ac085875f03d904be1e08297042e0e5c11a84e50bd2020206fc02d01be23b2049c12f03590086010850b01260ce4021c04304310086010850b01260a742d78043072e13646c5834d06d60f0c69f8c3305c21e8453d8a7307d22a3a170c04314c100862d78021035a010c049850b088a086652f87a114c100862d791970a16024c1e181a30b560084325850b072e024c14e8f2907ba0cf417083230d1a107c10c854b0cea1d94203851485c3010c17087a114bd0516879814485c32a6c5438a9315061784536414f8c5629f2037c06f029d024e02182f117e2024c666850b0c1e0f0c0a2819721e614dc3a04233898e00020b6c0470801024e021850b072e16bc0b680f105e23c0c5f880930976128c1e181a307ba135c182805704323cc4797879714c105b62858043072e16bc1e983db01e20bc45f8816d0c1e12ec251854d041610dc2e5843482db465c11f823305c20c3484386a70266004c0b681ac8c5713ec53a4145878e38640a240938b5e06b4307825f0186024a2e5c4070c86172a307c6570c56183c3d283e91519195e53887a514e918ae53c87a514f9183e54c8a7507e62a422e5c74d0c7116461f98a48848f097c061824683eb07d4805862b0de5156e35981f88aaf10a481b42e18efa08fc119883505c20c3228bc367072e316c1ee44f98c5e1c5a263cf9904023f0a241c3bf0ab50f8614b8217072e0f82225c02d1712037e32e8e2c81271a5c06f8f550125053e288848305f105161e38d9b0289010e28583970b5e010c0a7821707c60a5c1e084571e5206b40b585ab0aba066c3af81ed08d606ec2f581a10d7213e20f6c85d0ce5066e1cb8217052e3ca41f183c102d615742d5810b0336217433984c303da0f8611a86c1049d066e2d583c10376183c0d0410b872e085c1f183c102d615742d582970372217433985170e9a32ac80e810b0b96093c00981dc829f14dc0a7416d9dfa3dca0a7c0430a160e5c2d783e11a7e05b432c83e10a160e5c1a68219029e0c8c346841f0a96152474b871f0ec6145410d80390c5e1bca0a7c50b072e05b410c83e11e52066c1a68bf10b5e129425d814f0ec6103c2a585490d521454211885d17a22d842ab414f82da142c1cb82190ed21c7c07885af07c23ca40cd834d0cb2010c0d6850b072e05ac1e1814f1ee634cc01c84070c7110a658b8b091e362cea10cc749089505b61f080430a160e5c2d78d3f05e2142c1f080430b5e0d340b681ad0982192c1cb8f2902d616ac1e180210d96199433a40218042004c696814482db0bc41f0850b0986192c1a683971e52010c2d786c9085216440b585ab078608641b386f30cea1b1432b816c843319f434481ed036e131c3b4877f0e0615941be8219089919d633a86f28ccb19f40f682630ed1186e6ea90ff0d35112e3a687590895157e21c840908811536228800087c30f84021895288a3114473b81ff1f4111461048e5a8813011c692420b8002102410581fd1f4d10267e782011f410b86170837c87c3142c14e839707861bec1f080f10812190c21ac4350e921d54225c61b061910d632182af0a96457c0b5876d029e1cac38f8f730895102632c877111321d3405f861b055e086c2a643e18a160a7417841b9852e0f1c2f54183852e085c1cb8ff1046904b60dc8caa817b157c2ae40378782085c1cb82350c0e00dc34c40438a1602f47818bf11126163c02690870d761c7c15786810a6e19dc203843f0086146a05ec50b05e2068c14e83df0a6e192c096808d0306217405e81ed0ed2146c35486650812435205ec3c1042e0e5c11a824f017a1bf486a80790d25060e1e08217053a0e5c75a846b001e)) (q (ReplayFast.packedGroup 6 0xdc74e80b30b7203c430386af00263f147dc84d31e55004e58d87a7167500460d585a902d616046e182af074a225c74e903f0d02103c301877d042e0f2409980e5048a08fc02a84010a7e0044009848f089a0af4208856502a636cc14040558356225c74e80b30b0240fc207860300aa039e29f848e80ab0f242d485b90cee015420e8bd9057a054c0f787710c720c6c5c040558792015421f862f0c6618dc3b8829501ce0d3a072c3c9042e16a40b5829101ca065c2268565022a0af4140815303de14d428d862f2041181e57487a715ed17768c3844287a30fcc55d4037806e048e0068a5a806f142c2ee81230a1600dc34f85dd07a22b7c52e81a90bc218063fe884118990f463cf81a9019629845718ab5095a0f422fac5f5015a02ac54f45f5948e02bc52540378bba00dc091447b834e2b02091cb2d0f3e2cc201bc1a9024611ec0918a5d0bba2ac470887f720060e5c5a6821511662bcc06883c1052e085c01b8f29018d11ee0d38ac8824717743cf81a902460fba232c1a714910fbe0d38acc8247198c2bb812308f629840558ab48247198c1cb829714c22ad42568e1107c63ca405587f70ffa2c2458b8dfd20062104388873d0e1a119459d8b4307de048a23dcaf708f629822eecb4f16962cbc52f81a701aa2b2a2e1c1a5156516ae0d28acc8aaf0694560450b899e2c945a687ad169d133e267879f0f4e2c8a267cb210f462d2a264cd8b05a11276802843787060eb41e6437b8cda0e440aa42d187421cac353834905664342136c73104d9091e1a388da813f0e040e4847306b60b4204ec09d013e2c643d48b3080eb07041bd8074813f027c04e8b2d0f4a2cc204fc09d048e027c14d809d16621e84597837507363c0c0468ad7106e2bf401981c9000210dc44990870eb21b847b487971ec910de57e8b27155202cc206c11b1e39027624e809d0dae027421b802105e2068c1658f03031610343d28667139240ca206c5af0976032c2b58b4d1bf22ac42f08b370b2a111c3bc8c9f0fee1ff43f385c285972b7c3d28ae2813b027404f80cf059616bc0da90871126163c1d3811f009a19e438f86b90c7e1d3429b8407081a444421f40cf8a1e1b9c592409d8042027c21b83c903160f2c14d81a30196132404e839b07ba0cf42d580cf15c62ad42ca89c912d619743f38bfd114a1c3417085210a1602342ab40cf85360e6c1ee833d0ad61de42cb8fb3011a0c1401985dd015a17a40b1838f12d61fdc3fe87fb0fce210441988a505c2111c4e480cf0f8619742678bfd15fe2c3438690968bd3143455145dd953e2b4456c80ab02363a222e1c7c31082229406784cf05c116ae14d8a4b148e02bc046830500ae3a22264c1a3004213d410c84c915c62ad40488b4e899315ac3bc85970f422b8455980ad088e27240b1896b0cd61fdc3fe87e70f861f9442088a5019e0b8408184cf205e451a0dcc64b0a6e06e204ec77d0b5605ac2c3809d220619e426444c186c2368a21bc43709822afc3d48acc898310dc04f85af098a2b341cd87a515920b2c14d88371f6606b44499087023e180c3b287630eb21302277c7a1156510de2d78021086e298457184ab09de0bc45a687b1164a0e6c71880330b862c22277c5af036610dc530802115c602b404f85af0536131c58b83b50ba510de01085af0f521e9427782f1086e2b7c590839b1c622c1401985c383922faa277c5af0366008404f85af0536131c2e187a114be18145704239869a0d2c1cb83c111da197c11a818309de08e40098721057907c65708a9f15a23c0c2ee41bb877a400c47989f7116604fc068846b03761a9488781f10f39178656f896b156117764ee8ad88b9729d43d48a6e8b873c0c1cd85c2875316bc5e083a88b8706b441b858f210e047c0af91a30d0a1ba43a684c08b831ea4531455d95061e8454044c7a12a3ca210ec5110439128e35c84a280eb0d2403a403d842e197c4768607000600f205dc87905c1027e04f8aeb013e02ec1f3caf70f4a2bca05dc0bb07ce131c781809f0042293456780ad0b82068c843811f0d0a18fc3a6855c8b833c0c5768ae5159e0e6c06580b3154200cc30543e78e1e027e04f85690ad602ec1f38f03164d0f9e38c809f813e2cc404f80bb07ce17040ce903303620f9a2e0c09f14c10ea65e283a917850f9e0108ae282ab25ac05790aa828b12746f6409f8f4a0514596814501760f9c2638155013e17040d18ac08b8302ec0a283e7098e05542e1821307761de452a8b0b15fa2aa41548389028d061e0548600813f008456b816514aa2c2c57e809f0429055605d81450b822b040aa8537030d170e0108ad68b830f9c05d8fb306961d442d7818b035a421c37580f287cf0514146c7a1165d051e0b187ff2261027e04f8804828b02ec0a3828d00421e9415083e70786068c0658fb3028a2c4c6fc85c087cf051c01087a514ba2b240ce8ade828f051c1f3811f0e9a18fc843868501763c0c0d1855d8a6e142c260c4070c36146a1f3c1470176068c1f3414781761304263802112a616ac0a38a47063a2a7a0a3c0210b2e058c2ae896b0fee1f9c40088f310ea22940a3455d95a218c452544c78e56138c353834d0aba131a2e0c1e31d49157607a86eb0e9a1daa260c7a10042130457081b114bd13065ae831d14d50f9e2cb83e70989027e1dd877911d5) (q (ReplayFast.packedGroup 6 0x42a091c1a5023f15d4565410b816a0d1440d83d481cf1e8c570406185520bf201bc025006e2c645988099006e2b5c52a8b1915d62cc40f68061155202a40b187790706084c06d86b320c2147c1e7882710363a741728afc80c3018404cc7a3165d018652a90870cba155c3bc8ad70706084c0b280d7042a043440290031016206c426837908e610dc58582c105a22bf201bc03715d22b3c57b8a4d0ef20ec405687a315ea01840cd8aa10ffa20040b185791026210474e8ae5067e2b9c22385a1094215d46248547062e2ae432e80d1078e27d418484bf15d9018652680ad15ee15d404c4037806e042c592403780c200dc3d18cc314c10186091811f024617d4109806102663a7418e80e70d7d018610983ad14be291c53085810af2018440987790cba099c81f83a1149d048e0d2812315c62adc0268a4a8247084c091813921f62b3209cc0ad042604cc843865d0a8a2064801821508f104ce87d8b4e8247298400e8a48823f17d45258653153d039e7fb8170808b1e8c59840378f462b8a012c0111656009401b829d008a0f0410b8055168e15dc52d80e703460f7c55780c79c2202ac3fe88411892197411a83e1018d039e0088025006e01145958a5b01420a7410b83c1158e2d241de85a518be036440487c7092e1a9406ac46b010202c202ac21707820a741cb83230d1a107c2a885171d2d01160128b2b15e201145a3805514b6068c2eb8aae80ab2cac5788ac714b62d24026c21510121f1c16c404595e200940088037053a0e5c2228339155e107c59a870d008a0f0c1ee8a5b067a02845818bed05520f7c5884045958e01146c58b02808b0ce459a8445155e16fc4ee4037806e0044012805515ba2cac0228b47009a296c0d18aaf015f18044b5404d95ba2d1c336829b158e296c05684c71622072411691651031011602a802500220e6c41b82bf05362b7459586c71e063ca40198b11039202bc08f858f210e224c0268a5b0c7e468c32e8759015a3d847af90831ed201147ac40af9e062cd455783050819015601b8add15e2084c02a8ac7004a0e2459581c9004e068c557405595ba2bc4595803700aa2d1c5a48a5b042a364c17140558712084c5a481c9004e2abc843865d14b6136c1154027815e3e544b5402580222c7c013802506ea369a012c02516222c7c595801115ba2d2402a8b0322161de46bc884b155e2cd40b1896b1002168435a84bf03722cf202acb4922160cfc1d58a5b015a2dbc409884f155e20e4843912f0cba2cd42b88c48804b009c58f8b2b00222d2402a8b4915ba009458187a305a22d1a012c38316920ec41a281c910260f34557884f1036296c05690c7016a00945a3405586ea442a013caf1004e36da01bcb030142296a013cb2b0022009c6b181b4804f2d2456e831d14b5004609180370022015401381a901aa2cb45588af3169a15e4456865d034e2b2452e82150156201441c8c4881ab06a402a80271d3a3c0c06a8aeb16622aa452a8afd164e27743fb900301cb085423d40d59e0606a474e80b300aa009c45681a701aa03c407786ef0d5e036c1e88ecf1e1208fc1ed8eed05923c3206ac5911499009e00288ad0c060e6c2c0877d07820a5c10b845701be04cc01381a703520b7c1488019016320740c1405580aa2b7c59688ad0cba297405681a9156217842bc909280ab22b400286030d3a1954328839b0efa3a747818055035202cc06a8ad715d62cc45548afd164e084c35683bb0ef2058c1c789dd02363cac3fb8d0507a602c206ace9d1e0602cc06585f501aa2b3c5718a9f15a22b64356811b1d21035607284f304261e2c82640559e063a7400288ad0c0607640d480b30196015456b8aa915fa2c9c52a811b030d01564568007000a180c34e86510caa03540d480cb1d3a0764781878301ce015455a8e5f1611039e2fa80b3153e292c0f88ad115b212b43fe811b0fca3a1c08183db04123a2a06ac3c11f6632aa02ac1a90bea22b432e805501aa413202ac65d00aa03562bc896b01ce1ff202ac0d5148d004601b801100aa2b7c5908b2d169a04e42f087e7109e3a7458283b1068a1f6a09ccadf165a0694564860514b903963338aa10272066a02ac05516322b543338a53015a03941188aa681cb01545298b19034a2afc06a8b2480ab015407287a7046e2b8a122c57912d61ff44208466846f199c3d385f5156a2984118c579212625aa072c1a50f4e03945718a61075e02b46b541398ffa15e405780e7888e127c7c44099834a2ae2008c03700222cb45908b4d14ba0ec474e8b05068a0e041e6884d109e400c3f38d41156206940908ac88023004458c80558f4e2cc2008c037074a160481f8681002205a474e8897055e06946e1804d0a7e19dc0728099048a08dc07480e7074a225c3be80d3087e18bc3198771069e01547bd881d027102660d280e50132039e1f9860681330e9444b85811b8640fc34086770a7e0134157840f013217742af840b2221026610b85811b860e9481f86810cee14fc44b804d034a0abc0b4840f0c061df42da823101321594073843f0e162f6414080bf0a35039e317840b0c6e435414740e5957e1e9c5664055842e0f1433740138d5e1aac57b4011806e160400883a5081e40fc34088971b860a8c00984091eda19dc07886070d5e3f24739820d1ec9004e01b858101ce) (ReplayFast.packedGroup 6 0xde06d80d9157100961de849280332a740a18aa4802300440128037008a404c14e81a7009a06a422b8019165e2b045988aa914aa01c4402808d0fce2bf431089dd01462c9c29d82388033069c02681a908ae006414e80df042e0f04809803d153a29245658579018d00f622b833d0352085c1e081a7053a0e5c80980af0b4a0ef40468095018a01d4055803d0c421fdc801873d08c214d40dd4075877a03142d280751546111c03880d900c2202423087c70b4e14d405e8497092a1a94201812c818b2c540628aa4812b02342d28457067a06a414e901314be291c5288a4f00c20aa404a846114ae14d40dd82390fee338201ed013072e0a740d383c10352115c05783bd042e356c1c58b070972128c64981b70a2d006614e80df042e0f041cb803d0906006404083190d7213a2057c21714c22d3c55a85a301b20e4c0fc8d5b0d4a0ed4040803d162d01360d3804d15d62b0452a8b31042a202441483df1616078c162404d834e0a7480983df015e06a40268ab9153a292456580db072616842ad404d8b4a0ef4026857701ca03f42f2807507c903f60628aa081cb16940b28779149a38dc52888b3088e3b143598809101a151c39c873b0f8e12f423084990b4e14d482140af834e2b340d481a7053a404c0268ab514c238443fb900308f1026658a873b168101362d1804c810744f4158404d94be2acc57a82b101ae201440487e7105217ec0b08353160e0bac1a88b14808b00dc012801103520134041804515ae29545548b2f17ce1fdc801807108f501160268045011a06a404c8a9f1496040c56883bd0716356a04cc0450352020c026808d079602644b587fd108202bc23281a7189a2b2a057c96b10021ff4420838f0bea16941de8d5b11e215e40b18a5f149e19b47c88bc9088e10d452b870d08d212f42be853b207502665238ab3189a21ac80180711091020e022808d0352032c14d839b1e0622b40028fb3106e1974342870d0e3e1d8c019833d02ae1bdc24d809901062aa457e8b271e362c2a041c5f50105026654f8ad115b23c6c5694083848a17a2026c04503522cc45308ae3015e06a455a808d05360e6c78180051f6620dc386833d0851011607281a9009a0114041810301fe084c1e581a710920dec5654083808a069c55b8099157101161de8083008a2bd45508a4d018b0e4c6ad40458b4a011454f8a4b0bca2b82022c0fd14be011452340838bea1e0c74e88ad0cba020c567819b15ca345405a4083877a16942fa80c503e23dac525404d809a020a072cad715d6084c52a81a915522cc4085880501c9042e1c780a90fce206c5f3822f165e19744564103834e2ada04cc8ad0cba0f2c1098099109103fe0d38ab881fb0ac440287e7103625ac1718ab2818b084c06280d705622014404881b0fca20a4116903901f903161098a4701330e3c0aa408395c62bdc55a8b4f008b0e3c336804480eb1284523404d915a2b8c57b8ab50cba0e3c022c21302a900de0128011006e01340228b1900ea2afc52981a5154e02ac8098b230aee38443fe88411892197425c829904b101d60228b25077a169458c829914a603640858c5e808b404c02282992026020c1d880ff0f46297c56581a515660e146a087e7109e0f340628075013103fe04187a30106169414c90130232297a041c299042e404c5308b4f070e128408f8acd034a2ad40558d410ffa1f9c3f2884f01062c5c068c3ab0bc5020e1e480ff0206034404183c7051622fc29f84b91af9047e53082990b46046606c8121021720243e384970d4a13aa026c025002200dc809804d163201160228b2e81cf191434486f8813f0eb42f1404d804a004401b9013009a2ba45918a53013e2c9416c88770fce3844424409f94a6111c25085a307f21acc592404d804a004401b901301ce027c073804d0215039e57b81192026039c5308acd034a175c55a411995ee12e45308119070e035c1d7818b01de12842d1812103d2400c42683cd041e192c7894119a0262d3a085d013021604643d181330b42036c359835303f2170a08cd0130f462b2a026d013013e0134085d0130271039e52f8acb034a196c55940c586862c5204fc7a315e902661a28b06806f00940088037018a2c6456b8b31013e02642c08182813f2c6459883b101320e0c74e908715fa19741a2810b079a028c42780e9103620c408b809e818b031456a8b2514a6039c5918c4d10d621cc801880100e2384482c40e78b020314592877915aa039c553816312d6200425c848f0a6614e41848b1b0b3a12fc35a40e7818a2b5452980ad164a06942ba8abe818b046406280e715c5031608c8187024602b40dc83b10f46047c5598813018a0cf41a18b07162a118c159827902a214fc25c864b04da1754827855e837302b41c18b4f156a19b46fe81550e1a0d5c409833d0ba902be5a780af1569048e08c8187015a06e43d1812283732d3c626886b200604842d5418794c204e63d18a5e8233160408c81831d3a2b441c08ae30762292c0d28ab7068a232a08cc581027204640c1c53f0972123a08cce9d034a421c449865d0e1a0ec408c8183015a042c55d41838c0a04661d88383149e04640b8c345079904661c1884f103620c41a281c9023104e674e8a61161202b409c8ab50d7e1ff440f81c4827302b474e8b09034a421c566865d075e))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc32181a48413084c45188a50f86206c1158455217507de1c481c903ed081e8878e5483ef0d0461341f183922da20eac6331f0d070e7a08fc109fe3eea0d9c34105a5018e0b18062835b1acc3558a78830f17340c341a1894a29b20cfc4a514d505e60ea84ca82ab158c0aa413597361bc2089c145168501d656185231589000e03a82bf002e16bc001808d036501d603a82f0811f0ef41da8b1680eb000c2d78e3080df00a48b04003857e005c00183e300de0dd4067406f857e005c00183e30dad000e001884b057e005c037884b05e101be04680ce800f04d41704003822616bc0da82bf002e01d40478093013a16545b883c9031605ac2d783cb011a0e541a683dd097609dc1388003033e324c178872b0d4e01bc00384510ea612a429085b3114a1f9c0bc87a5206e2cc44ec8ae280eb0afc00b808f00ea044e6bc81c280eb16bc0da85af02d60f241a683950006023404e82f10e56103c3538075035a1524003905f052a044c0d0408f85ba023c0e1c1a3019d023e15f80170b5e023c16e82f0838309e43978723038607540648157048106b651881e90246334203ac72b06c60dc48688567180a06b403a4051a0ce3e1a001c349056607040da839507ba44ec0e181ad05ea000c02841e98bfe28c20d6cbad1835060e2038cd482a312d425180c9030611ba049c4a50d6d0146159839504de09ea022c8bf051e0a2c80f901d0c5e075200bc0450b26066c00d85af02a207a41dc81f11c6201441ef81ad101e024c0f0827b002e04fc39c8191100e1f143a2809996721e8459d4093877202643d08a6101262b8a04cc3b914be2b84049c0d70b8e084c735405183e207a42d78e310e2a050c27a80931012201c414883d03ee0a740f180510f42026452f80d704d50146530805115c507de2d78e31069a0e5427a84d71a7e0da467381f717661e840a241f7869a0e542d78d3f09ae0da467381e91c621c540a180932006228c1dc859303ee15b43d085b3094a29820fbc4f5169e2ce404c850883e316bc71882f083db2c4c3d28b1683d316bc71884c4824717442e68752812f00dc71b40938e7a171c52840458442024c02281510336006c2308a671652048c56240938442066c00d8151008a024c04b812395b6067452c4097808a118416e8b2881270e545cc810f14b211845ab8221170613cc0918ffb172d011604b8151033607a40cd801b0b5e024c04e8a670042086404e8a6703da07c42b68569176a011461441ed8b320ac4404882901ae02741dc8521069a07dc3d08ae30c9612d408881ed21e907de04e852114ce044439c8ec5169d07c62cc82b12006228c0de41ed8d4a089c37841e9804207a419483a91d4600745a641e985ba02720f3c63f0dca1bac0f2c2410071025e00d8096838b1bd437b863f0191025e04b87a11599025e04e82dd159501161dd86b3008900ae04b802a8377148c0a1825683372b9400d85af1c621c3a0a8c01b0bf904860fb827a8037048400d83e6826b21e489941218036048457281b9013a2bac5268af70ad612ac2cb81a30f422bd442581350b66054445287e7033506e6533870e8243006c0908ae883631c2415e401b803606c40dbcb090f4a2c120c2c185029a2daa0d8c12100362bec0d88397053a06dc5338c7715fa084452790fb161106de00d818c8363048400d8afb03623c0c533809d15fa068c5b88b01149e2b445518aff0956164c89880bb8a4602ea0d8c12100362bec0d1855d036e06c45b487a116cd06de5d287a1174d069629b8704831b2c1c3d08b08830f191c1fe4183896a0cb20bcc5e116590116109859501b6129487a87cb1056150442381bc80370114090817907860e540c1884b03462ad452387a515621cac353834d09ae299c0a8801b0dda1bac55480cb154a1dac25585f503c6445c75541838316068c277903682f304840228aa7164a35e428741558ac21122022c56f02c604842ca8183013a061c425815514aa29645308a57088e1e94359804514ba13245284155830e212c04e85950ade058c0d884a502aa05e43bc8d8b0d4e2b5c56d8ad90cba02ac2238f2082f306c40bc418383060b7410c4183836206343d082dd05e2060c591418d83620b74178817995c605445924155909602742b784a50dae1cac35383c3069a197426b8123031a165c3d28b2d167e2b7c0aa8178831b02742b78b3116862b8c2c9814502f308fc2d982f9114a045c3f38178830f0274230859304320bc404e856f030e1de41dd87a10a1e2cbc1ca8151069a12ac0558ae11aa20e3c10981470fce009c15388a5038e0b8417a87311765061e5988b25169e0544571866d0245060e0a88ae082ab148c3d28b3682a30f0c26c41458a462cea09acaed0a462bba099c6250d8904c60a2896a825b148c0de412384260c32090c7af07961b5c3d48121161235e46c582dd0d4e2bdc5718ab508622cc2090c7a9169d047e5888b490e762cf208cc3b91fe5042e1038edc81ff050c8b1818c81fb0aa40f1873d0286458a072c38d0eee23a416340df970a07245c7401f8c5a00e200dc347056609fc5d690b1026a09ec00f801b119d018e1c4821300c5031e1dd912a818b006c0078ba8815f087c8114095a16643d203ac5490341010e1d3858f213e010a031c6b30261013624e84fa808b1de425f87bf010900f60f281e700c5) (ReplayFast.packedGroup 6 0x3ca410c80ab0362026413d812c8157009414d801b03460e6479482bf0b1a02aa00dc02505360afc2d7821900361184110809d0126192c25a895d0dee128c08a409386963ca426084c68037086401385930036130c11b823f0132024c05d81608037164c013801b046e08fc04c81310481006e15f84b512ba02dc00d8001033e1e840d040b7804a0a6c25a84a30c961bdc15f895d0432009c5bc80b70fce200445288f101fa045608a8125894a08ca08ac2871b56426c65e8bd081fb0e2c012829b096a192c27a8027069604ac5d981bc818302a428640b7857a1e841574027819e009c01283c105360e641ee81a3067a02dc110817f043208dc0d884c509560f7c047818f0e2902de012829b016e1184048809c816f009c012829b03460e642c482bf1e5202ae0e384f502b6090426287150392050c79a4027804e033c1108593004a0a6410b82bf0b5e115c1cb833d232e0f7c10c80b7046e024c38a82a9047e0afc2b7816101561ff43f38841114a1dec170865d0a423a5c092824e816f0f7c1cb83c10532085c190868f0b0a16f4060847109ca3a5c1be811510a613c2013c0cf004e1184012809d053602460a887210a5d009e0128593004e08dc5ba8219047e0904255816102c6001c3fb880110ea192c04889c9088e1de432e8547026e13dc22f4027804a13d414d8244804b009c11080250f5202dc20f868d08261c348438587156a092459d4025804e088401280b7083e1a34209870d210e161c553824916350396291845a804f03943d4802715ed0396013802515d1009e012802701732b543d48ae2804f009c012814f042602e43d480b7225e10ac843864d013a2cc432e8309022612ac0568593025e04ea05cc213029e0e240138025016e44bc215908717aa027458c865d22922eec25580ad027902de01280ce809f192c25a832507f614f4094843900e602e485680b70c39009e78f802581ca009c0128339088a107c110870d154209245764025804e0394027814f01fa3c0c5e6809d15ee2bac576810f0b2e12ac29185b31146068c8018ab9004a025c62040fd804e0394027814f1e0602745508acf15ee2bac5768aef0b2e09e2013c0e50736013c0a782bf004e0a7419c8445083e1a34110821f0e1a08441b583dd07be1d8c0fa88fd0d4a03f40be90fb156905f61ef838b049205f40fc873b167503f65548249164d009e072804f029e3c0c01390870cba02740ef810f01fa12ac0ce8ad90a46116c0d18ab6833b12ac2c9838904260674056822f1042211c2d981a300e903f656b83890426072411588192006068c2e38ac0804f0394781839b057e00cc027814f0a2a032c04e8027153e2ad45548aab155a0e2405681c90ef2165c255852301f9009e04e81b90fee1ff43fd87e7103e220c45281dd004e058c5718ad915b61de42cb811b0471009e10981c9004d07761c582c515ad06e60b09133051903f664584bf041216ca072c70f01ca068c07283c3009e053c5ba80fd072e0a7411083dd0b2608dc11f833d069612ac0b087150fee1f9c15483b303c61fd44528271062214042d940fd809e053c11b823f058e0582072c2bf01ca08841ef80fc81cb0904027814f046e0674262404f809e03940dc404f85820e6415f829d0d1e097c619853106ce013c1b8836b07ba3ddc37983a30b9a0772072c2c10346299c072846104820b240a78a6704260e242628b4f02ca0ee42e380d70eee09ac38a83bf06961d4471040e594ce039412082c994ce007426240e5829e299c07241c7a1ee3e140c440e5898a09044b98b4f02ca34841dc80d70712084c0e487770ada201440481c710361e4c072882921760aac156864f0cd2099405280a700790b06533823f0372053c2618a6705820b1e3fe881f04820e2c162c21301521532160c56f2262090215ed13113ba2ed2157d13113ba2eda0a7c219029e0abc0bd82908473148c25f85270b6505ee781809d14aa298452b8a590ef2165c29184bf0346295c15f8a65148e015c0b1823902f50abe10c85af052710ac53381b48523294c3d48a60829f053c5268a4914aa0fa4530414f843210ac533868b0b9627d4148829313ba1fdc801814f0f521af2149c5c114d90a4654487a9152509b633d81bf1c0e0d720c7c14307e2095c27e818e838f171c06b83b90129051e1098146824b0e2c15f81c7024a3854136417d871615bc14e839703f20ecc154838b02c609c40f1883b1aba05f20fcc59301b607e42618b0a82fb1f9c3c986b102f90a364ee8bae84f7228c4529003107209ec39e8b0b15a6313458a427b95822b2c6268ab684f3148c255800682e30e040b8427186820c4a137cb370f4a2cea136c30102f504c6291856f026109ae0e482130eee0ecc154834121a61e143d942498a460922133cab5153a2a940ca8aa0848b192c283424195c61e845704091969e024457140fd8e2a13140c6834100c22bdc1dc80fc81ff078c07f4237851a2cc200dc01b0f4208da11fcab30f422ad211cc7f70ff61f9c3e18883114a0a4c2d9423796ba07245b341f1a1d62b2200dc1f116bd005e00b801b157506ce15481b283cf19140f340ff876a03fa013c38f004d08c61f680108127024c00841df83be0042116c39b106d06c638c8010802f0afc00b4115822a06c2113c2970bd5087e1d28c76834b0e6c00a86910b92)) (q (ReplayFast.packedGroup 6 0x14fc25983551f5a057c057876d00f61cc43518126815f14fc1aa85590aaa0b9c25981a9077e1924325851306560cbc3aa815308760fec858827f06fe02bc078845305423ca41b184cb08ee2f4452e805702f605da057c0af07b244ea03dc643002a056c1a586490c961db403d845701e2061203dc0292162056c1df81db027a1cdc26e8c371a7601ec0ac418586960efc321845708a633cc61b867683071cec01040cd8c6e01fc066417d87f600420bdc1ad0d5e29f20bbcf271e4607fc72c416f8d8e03aa0b5c30f06161e520b4c0b90f46028206fc0df01d5059e26d90ba82c3113c008415f8a9621f20a8c5a707ad053e3668cae81eb03d4345801081eb421c07a801114ce053c37884b70369053e31f864501ea0c0c6a4871f06c60792096c09d016e046c05d40f58f061b1c09d815f0d1605442c0814f0b7616a42f687290e3e04b407a415f8b0222b48438151091e053e0a786df0ec234f20a7c14f060600420a7c14f02be1b8c4569013053d057e0a8871f0e4e1d948098e9d05da0b340c241518f061b1c09d84b70021053e39383ea828b1bdc028408b811601cc21c412185660efc090413d872a091a09bc57b0fce04dc36186210cba045c0518ceb08f9010e06c804280f301e4458413b80a2026406fc2930021036e06c80db01bd039e07381570da104de474881b07221e246aa822a82630e440e58669045501460068a5c808b0144022412f91c63d82057c28b015e0a3a065c45911360984065412d8c9612e4317862d0abe1472094c5a70a6a1242092cb050f4e2c22085c10b1cae3be40ff8eea8217042c72882011c9d042e106810a822b000462b81671cd1044e4ee85db0fee400c0068b21169a0edc0d38c5f159101be1df834b072a0acc22e806f0475043e06a829b01d7003403a4095806601d203bc3b901ae0254690403180622d2a01fc4b70df100c652e8b1315922ac42f39126801f043c016865d06ee0d9400788ed049e21bc018807707c60452007c16f02d603ac087800f00ee01b462991b1007d043e14b829b0b8a09dc14b810f024a158c1b2855106e600b432e8113001e087453f8f3309020042089c857022504961b2816906e62ffa087c29b04ee0a5c087411f89660042087c16f02d6401c2e2810e822b00fc08a800f0061045601f837f234a314a089ca7f1d422792087ca7f1f022792001c003023d017e001805e81fb000c46e40e980062b1a072c00315b9037e0018b8a81ab000c57840cf800614a2065c0030961030e00185248183000c29540bb80062cd205cc003163d02de0018b02815b000c59e40ab80062c42050c003169102760018aae8133000c5a340758006296a030c38f02ed01563bf87810071004600180108087000c06f403380060282012c3ad05b63482006c00300190086109825c8037030c0d786970469005e55989dd1671001e10b829701a9000e001801b000e1ea4584400780362bec0018007003606da003c00300660094533801b1e06008455d809d15fa005c57f8595160212ac1ba81a30a462b440038aa28067000c0128a670036008404e8b0915fa2c041de84ab0ad63c0c57f852308b6095c0cd814305363ecc57c40258006006c0c64021949e006e00d86d700860094019801b00aa01d404c856900422fc40d186350b2a08c40f880ab0a4601842d9845711460d2c801873d03d902ae2b4801b013a08c40f880e50c69010e03a856900660094843865d11261c3400d8043013a08c431a85950a460e742d98117114a03a440d80a30169010e0e4807500aa0afc01280330446010c449870d210e3c0c00a80ab095e000423a80e9022e034c1ce810f0c8614dc0c140ab804a068c00d8ac900362d3402a8033004a224c38683bd01560d2c0f681f70bde20ba055c01b169a00cc03a8055004a421c32e88930e1a02ac0748117015a069408740ad8ad2148c25f839d09be21fc4429003103e22cc07b80b481570ef405185d280c3006c1f34025804a00cc00d80610ade01d44ee87e7114a02641108bf10b2a148c11885b28133006c165407580663c0c00d826e804b0e2402a80331e06006c03080a922661ff43fd881f1066009408d826e80c3006c55887a51569015600d8a5d0f4a2982019c01b05e1009e42b800a804b072405a82290cba0d6c5fd8bfc8037009400d802700660dd405c4033804e006c02a842b210e19748978291013a01843d48b31022600ca030c09d16322eec019c0ad006501560138f1e806715ac3bd848d0379009e00d8025045a299c02a833d013a1654781834b03be009c0198ae315a62b5c56d8ad900c212ac2918ab70b66068c4528a9f0fce06e2019c02700360e6c15f802500aa08b40198a671e06077c1a5809d0b2a16bc8cb833d0536026444990870346043c0af871f093602ac45285b300ea148c0a28061161902ae24d870d013a043c2c783890efa16bc41880ab022e03a46128281049502ae1ce82d505522c3204cc29b0196030455480ad0a19009e012801b045a0d2c533809d067a2984528817b14b20184524401b819e009414d83c1057e006c0b483990432009c2308221013a16340e3864b0a6e12d40a886f70efe1d243b4870306fa0a0c0924027804e009414d801b03460e647948219015605fc11b81b10132131438a808f095606ea055c027004a0a6c00d81a30732) (ReplayFast.packedGroup 6 0x17401d8f5b001a3cd402d88a1019e22543ea806d1ece0bbc05981811d3600bc2fb406d8012029c7af8f61001a3cd445080cf111a235c7b48613059e01ae17f820680d3002472e80a71ebe01747b0803b1eb60304447903d1f5e3d64208801107f602ec2bf8009014e16ec0668e5480bb00ec7ad80091cba029c7af8059882a3d6408c80ec8077002472e800d1e6a016c0538f5f09fe017c0678f69111a42f420286150eba3d82006c00900b2029c034843b00763d8400884b3001a05da02cc0a71ebe002472e80691eb200ec7b0841b000201f401a806d1d3603ec02c806b011101660048e5d00b23b7c01d8f6100ba3d2c1288f6902ea3d940348f59083600040368e9b01f611640cb807d00ea030c834904081871e5c548406d814e3d7c0048e5d00d23d6401a806d0182223c81e816107e901b6053806d1ebd01ae3e8906b019e13d489f406980763d840048e5d082a3d6c0348f4b04063d5c035875d1ed101ae0048e5d014e017c7af406980763d8420a8f5b001239740538f5f04a2043201dc0091cba029c7af863b1caa083c1288f571ed242d402f8f5a801300ec20b8f5b085e3d8430a8009014e3d7c0348f35019e223485e806a80d300ec20b8f5b085e0024034812080d700240628001080a122c244806b1dbe3d947a5828720e101b626684d3223a3c7201dc009014e3d7c01d8e9b00da3d6c06180cb01fa2192065c0c50002029c7af87f11e6a122c0e78ede818700ec74d806d1eb6010431187131e9501b6039832680773d6400480c50002029c7af803b08b2032c76f806d0186134c2888f1c8187050406140cb818a000405181090196122c7ad842301c5032e06280010916032c7ad84231ec103f683580ce8013031427a800b0002029c7af81311eb6108c20b80791ec23d647b2812f01fa18446a18f1d1d36002479a854f114104c606284f50016029c0988f5e818b047c00880c500e904f68848e54826313fc1fb8f348243029c7af8f610c2a033c47384048233134489b902d01810036325800c821b017c7b440c5896a0032053c0a7018a047c0b740c5814e10cc72e80c51ec210947ac80350be210647ad86150c7a22dc07fd03d02c242fa071c6db1ec1029e29f80a6818f083c7b040a7818e3d6c2108e5d000203147b08e55014e00040ba88e30289031e0638f5900020314201843d0a6e002c071886f1d35038e0628f610c3e129c03a40c7885a397406280010a7a03ac37c8b7d1d3603ec03a40a7814e3b7a062c53f0c9603aa053c0f900e900f610586d30db63f440fe8faa806f07cc6d7401d806e01d401e85a914c20074524406f8116110a00ec06f006e0a6c00e8a4c814b084c08c90b3018d01be01b829d149500f600880370c5201d201bc0370022034c25b857f007a169c29985ba807b00445338461014a01bc01e80d3096e069c14e829b01fe0efc08682b3072a0d1c0aa80e30262029c06b80c5027a0bd4273904081c7029414e829b024232f4071410d960e2b94551833115a103fe037801114ce029406984b7034e0a7414d80ef02b6118408183db1db23b5c07f80a301f639342d6800b18c607f476940ff9d0237c465e907501fd040e0a18019162a2b9c1988ad281ff393476983db04063b5a06bc029197a0562037c06f006f034c0d3829b006d01be06981a90022034c533806f00461182037c01101a6069c14d803d14ce0a7427a80d717222e7c5c68b8700421ce439d806f1729035e01e80d3034e0a6c07f810301ae2d4a081c0ff05360a7406981a709ea0e541a6810d197a04c409081028263056c01490ed09a9043614d80d3034e03fc27a80e30207035c5a88b5903062d5207fc29d0206034a071c3950022034c25b81a70afe0a7414d83bf056601bc0aa81bf08fd035e5f387f715722b34412821320c1029e79988c701c64102052c1a901a500f614d829d0022299c06981a7007a2b2c0d48ae115ea2acc0e483890152059c5a7403d81a6069c14d803d157200f406981a9014a0a6c053857b22621fdc801807115ed029e14d8aa0807b034c052801114ce008c23080a70662084c0d4892d156a072401e40a7814a034c0d4838d034e2a740e481b4814b004453380d3004611840d3829d053602941a581a9153e2b3c55b8d21100a1f9c4ee862115b2028c0ae853b04da150a052c29d05362b3c0088a6701a6008c23081a7053a2adc052834115a5029606b8ad3055203fa01ec0d707720e340b3810d1166029c05282ad05562014404881b105204c411582650cc200f2069c1af03620e340878011053a06dc0d1858d0732034c0c480a301ca03a40e481670141034e14e81b7073206c415f80110b1a071c0d1810f053603a406b83db0c96013c06986ff0db906de0db81b1053a06e60e480e4836f06bc0d8829d013a0e3408780e5036b02a485d8d1517cd06c604a80b6835f00445338098803f1dcc3b8801f0ded06b61a6829d09ae0da40e88095022313ac29f85d50b6e194400f8110834b14fc1aa409f8286121404f41a1896642b200fc701003d067e74c8ebf09fe3b1a0ceceb71d2a13fc759419b89fe3d12090c3470241039e14c80e6830f12d40c3418f9d3a02520c6c0550a09061678288c91da905ee093805309fe13f47a24177896601d2093cf3f00a614047df40af842e0e5c1e0837c80f7056c1a581a90052))) (q (q (ReplayFast.packedGroup 6 0x1600181a700560014007801515c100161118003034e00140d48013004e129c2cd8024805700143cf80068007000c00e80ea800703ac01880ab005a0394056800301aa001c0ca80e90786068c26b809d00c602da001c02d01ca0f0426b80750006068c04e80a9016e03940e4800121ee00aa001c00301d100c60188099005a03ac00e82eb016e03941a581c9006a02dc072801103920474000801d01ba043a01ac0bb0e2200047c0814d1ef2448c73a820f1f9500c60088a6701d500b607584c30021000e03a80d3015a062c263800300ea034c0c584c70156025418a80b6804f00542304025800e0054002879f15662b8456580a9077a1382009c007002a1e7c52f4005800e001400a84ce800b001c02881a91562004c5648a5d001e01c456f880501521f9c40d86210fb22d2c59b8005115a1cd432e80b51609004e0d38050801f00445f88007099e06a40098457001e407c1f1834b004a028c018879f14be2b2c8a08b14804b0a5c1e083970162019a007c2970782085c1cb846b0102003c40e9017049a09547f7401380222fc400380f101de004c3cf8a5f00b62bd2009c09701de03c40088bf1000e133c5798a5d00262cfc2d381a480272b2410a880910523b1439c86b3002213d40ca8b1306963c3413481e1040a0cdc03d8f188013040c85c40078142002456685a90022001c3148b4c800f001c59287ad002a2d3a004c00915c6001c592818b014200445f88b4f0f5a2d3425b80130aa618a2009c0070355002600880a1004e2d34003801500462d0c59283af0b3e004c57b838300122ad404f8b17096e084c5a78777044605940c5847906de0134070880510121a9419e83450f2620a458482a704ca04dc0f0835f06c60ccc3a581bf038a079c378400994c200440508027169a001c0118b43096e004c57b8b250706088c012829f00ee0cf41a286a516121bdc0e2839f0011009e0098ea315ed004e0038b25002a2d3c0098007164a29841c183af0142004462f9003109a1f6c0b880d1067a2c2458b81c10ba9004e3d68b4c800f00440038ae300862b340098b4f14ce01645a640138026010c56685a315ee001c57180a103522ad42bd8a61010644c2009c00715c6004c5a6804300b22b32009c0130cba02840d48ab5000e2b8c1c78011034e299c5668b4f14c2168c2bd80a9226203643fb87fd2006207c0c98357045d004e0038ae3014206a455a8011115a2d3c2bd8043159a168c5308049226203645a687f7096e0a6c8018193011e0bac584895d0069001e05083ef0026001c11a80a3014229840d48ab500222fc45a785a301b218843fb9003032600f40474013804e010c56685a315ee001c00880a117e22d3c1cb81a9156a298415888050fce188405182530436004c25b8ebb026600fa013c04315ee0284008829d169a03c40134007814200443478b4d000e2bdc0788043004f0174530401381e22d3457b80e10316004c0778f08800f00443478b4d0d2a1a0c32e80a1072e0f0414b8217005a001c2d383e3004e14d405f8227017a217428c40079686010c566859f014229843638059094e0364571805f07820f8c14b8217008a009c003808f02b622ec080803b0a7e014a02fca6100860284363801115ee03c402ec0ef00b712cc78a405994c2012605081a9156a0e3c25380d9015216c46b5860d169e0d5c3f18bc71159010e0d380a0807b0a5c013c3971e510056008818f01ea037c5f88015160a2b4402c81a703522aec5848a4f15460ef40548d6a802b037c00884b301be14fc06f812900b203d4021801117e20a841e080050e1a00542ec88ad0cfe0e6c781818f0b16186434883db00b6012402e8771056a17cc319803d16e61b54013405d8bb219da02dc5d902e61d3c0f7837105721dc419b8625063e0a5202cc01117e2010c07a82a4808703d40758011031e03d45f8869103b20164021812500222fc407a805b006a2b7a02dc03520dd01660088691031e2fc40ec80f51e063ecc0d381a9023e04a402d8059006a2a7c56c8ad3168a2ada02dcb0515a22be45278abb14722a8a024c1a900922c4a02cc03515b5012659b8a5d02262ac2021cad5006a2bea01dc521024e017c0cd402b80760f0c26b802b005e192c37b80430c5e05f46ec40438c9600bc176803b0786135c0158043002100ae0d1802b025a3a22021c3fb0a7a098c2c2825a8077131c017864b0dee00ec00883c1011a0c844ae800100863a1404d8175006e185a01dc0db0b9d00d60e48000805f12d4008402b83460254059400d8d9a1d747c3844080130adc39181e88003002472e802f1eae031c0178f57001239740068f3500b6029c7af803b1ed2228402f83071eb6033c20a841b111a22547ac800104ea1f5401a8203020e05240448f4b1e3a041407d80f900fe3a6c76f8049005500ee31380a71ebe002472e800d1e6a192c3aa8f67023203ac7ac8427082a00040af8f5b03a613fc59f86d30db23d9482f8f62805f002472e803b1eb6029c7af8059001200ec7ad800d1e6a029c017813d114100be0048e5d005e3c7401d8f5b001a3cd40538f5f019e223413a806b22e500be01d8f5b001239740068f35014e3d7c02e8f61005e10447ac80350be201a445080cf01fe223a034c05d001200ec09e8f5a805f002401d8f5b00ba000409e8069099a002472e80a71ebe) (ReplayFast.packedGroup 6 0x34ec3718025005a018c07b8f1100be3b6a016c201047a3bd407b8fa4804b067c1008ead1d5213fc749401983560e7c89c8b7d05e61bc43838156802f03d4015803303ad003e017802b0c96008400d80130a9e00041ff81230012003414c8f3300a600a400e81ab08821b3445f88e10eb21d4c0198707073e0bec89c8018801b075442b84408013014c014864b005600bc009854f01ea11840018009002e11dc0078285051200dc006400f97a2105c0e1819d01ee0612000c64b005600bc010801b0026153c091804901ea003c000802500060024251815721c601546578707080211b43e781aa804b003c325802b005e008400d80130a9e048c02480f5053200b4470875900aa1d4c65785df006a1004378802509da09f41398559010d00b635c8134801f192c015802f0042006c009812301ea003c14c8033008223844368134801f192c015802f0a9e03d4001800908960bb425186a102ae0154657800f0e0e00d40578025003f00a40d540138c9600ac017803f0ee2004c304801f195e00d40128555005a34943ef826300660bb2016c01f007e1824015864b0ee203d4230802f004e1c8c01684770066002401c807902f500e65e8841702f500ce00e834e805b192c030834e804f032401c401f8056192c3b8803f01ea00bc2ec86b901ce01743788b9b069e014c23b82e90d0e00a424340138c9603d4015802f088610e463380730026176437880e7064e2e6c02985550065006e010864b005600bc00d852d02b600a401d8043003e00fc692806e803f048c01e854e8037192c015802f0036144c36a82e70881006e017802b0092192c079803f0036101c00f84431baa00bc0168551004d007e015802f0092006c203803f0c9603cc0168551003e008c69290ff004f009c1e4834f00960ba416f913a807b14b40ad803500520092010c02b0c9600bc0108065008a00f42208069008e0ffc00840698c9600bc27c8008808f00ac0178065007e01143048035004a00a4010801d03560a7c00e802b0c1200d401285530fbe0d3a01ec03f0c1200bc015804901ea105c023801b006a1184012802902b605ec00e803d03550116325802b005e10e4022862f00ba0024378829f0d1e0042022c64b005e00ac21c844300e6019401f80210e2e413c00e91b7005a0114847829f069e0664271872f05be0632032c06500cf008c00840658c9600ac01781230a9e0194014803b008605b40a7840080cb4454004802f0c960174015854f024600843ac8049211e06ac012803d0d9a32bc0328d11053d0196200916709d900f60158049053e0d3c2a987cf02d90086325802b005e01043b88021005a009409191150a9e00a400b805d035600f414f405f89fe07ea01ec6f100ba154c02f8243039a00f2031cfdf1fb213fc7a3405b81ea04e2016c031005a009200ac01500b5018600e90a680bf0194151405d803a1bda02dc0050a1500860108010807300e40ab817880b30a7c1764019822a042c07b80f91c96390c1008e44800300640004057834a0002029c629000101460888000809b0334000402380460002024c15f000101160a8800080870db400040418baa000201fc51d000100f62c1800080771fb40004035a1be0002019d047000100c62d38000805b14cc000402b8a7e0002014c5a90001009e0d38000804b16ec00040218afe000200fc2f70001006e0f58000801f003c003801102fe142a009c0731161003e00d8010800f06a4000c00100e9000e0178258800303ac0088007098600cc00080e9000e068c04e80e5015203ac363801302760e4c0b180ab01420edc3bb80b70552003c00180bb025a1c442b982c30fee1fec0a58833044a0b5a001c0eb0d8e00040748013027602ac05b82a9000e068c04e80e50af60e4c00180d301420edc3bb8011028e024406a400f800203a400381a3013a03ac3638be502750006050801f01321e8c05c80eb005e000406a800301a6024c0558011001e130c072400f8d6603641de877902ca0e44007400181d6034c00885bd011a2574000401f831600441ac80ea803300741a6853f0d9e044200bc2ed003d003e10980a502d60082000c00f0001004e0758013003a024c00240138d8e05a409d400781be001a007c1b9016d001e05c80990f46001a004c02f192d00160038011000a299c001801d034e12dc0d4846100122a745658a49072615ec0078ab717ce1fdc40088f311e2192c37b86a5010a2af41a5812a801f00440d384b71d760f7c2de81ad0d4a2af455c81b3157500260028003000e003c00280110986000c0d480090026001c1de8011000a168400e81a7096e00641df834b1e520d840128335066604fc01480d71f5a005c523871317a100960df85b6803300240098007077a00440028a67000611842d0801d034e06a401290b90032050c0388cbb15a500960c8880511d2005c5518aab0ae619742db4017832220143f38a6900ae2f9c56c811b15a1002600383bd00220014533800308c2168400e81a703520e5426b81ad011a0d3417583690012099c53481171ca60442009c011000a000c25b836d0aaa14ec192864b07f60684020808a801f004453384b7035215fc5598a5f00e220143f3853f0fda057c0078013160e0e2c2fc40138022299c0d687cd15c2045c030400f8022299c5598b39002e1f6458381ad15c1)) (q (ReplayFast.packedGroup 2 0x176415d8007078a0024220871318dd0026026904f00fa0cea003c29f0e2d00163a5874f02a6009c02c40018002298400280070002016c52940058022008c0298005003d0006033801b0042192c07a802b005e118400981230a9e000402983fb07fe00a4004801d05323ccc006800f082e1c4c00580170032) (q (ReplayFast.packedGroup 1 0xc020860300a10016002802f008600a40d5804f0021001600880010c9603d4015802f0046014c0c38555005206ac2a98503000a00fc3b883490e6e) (ReplayFast.packedGroup 0 0xc00080310029000e02b801080030004002801d0696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31792 : (runProg 6 (evenMask 217) (s31792,get4 s31792 0) p31792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h80 h84 h100 h103 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z993 20),Z4547,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1763,Z5703,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6604,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z1186,(R Z4836 u72 72),Z1186,Z1186⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨Z2769,Z6885,Z2769,Z2769⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z3975 u12 12) u72 72) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1362,(R (R Z4985 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2199,Z6214,Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z7109 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4147,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),(R Z5186 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7536,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3533,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,Z4659,Z1091,Z1091⟩,⟨(R u100 Z1853 100),Z5841,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2590 49),Z6654,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4907 u12 12) u76 76),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 Z2034 39),Z6070,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2785,Z6951,Z2785,Z2785⟩⟩,⟨⟨(R Z482 u12 12),(R Z4042 u72 72),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1394,(R (R Z5008 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨(R u124 Z2975 124),Z7207,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z776,Z4219,Z776,Z776⟩,⟨(R u93 Z1533 93),Z5426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6476 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u64 Z3267 64),Z7580,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R Z4720 u127 127),Z1135,Z1135⟩,⟨(R u100 Z1869 100),Z5958,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2660 100),Z6704,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z292,Z3813,Z292,Z292⟩,⟨Z1309,(R (R Z4928 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6120,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7010,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z525,(R (R Z4070 u12 12) u76 76),Z525,Z525⟩,⟨(R u20 Z1415 20),(R (R Z5045 u12 12) u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2299 45),Z6367,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3022 u60 60),(R Z7335 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4354,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5504,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6512,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,(R Z7660 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1165,(R (R (R (R Z4750 u12 12) u72 72) u76 76) u127 127),Z1165,Z1165⟩,⟨Z1945,Z5996,Z1945,Z1945⟩,⟨Z2743,Z6798,Z2743,Z2743⟩⟩,⟨⟨(R u39 Z320 39),Z3857,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1342,(R (R Z4964 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2176,Z6158,Z2176,Z2176⟩,⟨Z2869,Z7084,Z2869,Z2869⟩⟩,⟨⟨Z564,(R (R Z4103 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1485 93),Z5110,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6405,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3092 124),(R Z7506 u24 24),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z936,Z4462,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5619,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6560,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,Z7798,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z1003 20),Z4595,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1800 100),Z5739,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2556 113),Z6612,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3718,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1194,(R Z4852 u72 72),Z1194,Z1194⟩,⟨(R u39 Z1983 39),Z6040,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2773,(R Z6905 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),(R Z3998 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1374,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1374,Z1374⟩,⟨Z2212,Z6224,Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R Z7114 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z722,Z4163,Z722,Z722⟩,⟨(R u29 Z1505 29),Z5229,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R Z6452 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,Z7541,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),(R Z4672 u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u100 Z1857 100),(R Z5852 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2604 113),Z6664,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,Z3762,Z261,Z261⟩,⟨(R u29 Z1255 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z6076,Z2044,Z2044⟩,⟨Z2792,Z6962,Z2792,Z2792⟩⟩,⟨⟨Z492,(R (R Z4047 u72 72) u127 127),Z492,Z492⟩,⟨Z1401,(R (R Z5023 u12 12) u76 76),Z1401,Z1401⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z6280,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z2984 124),(R Z7230 u24 24),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4246,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R Z6484 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3274 64),Z7608,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5966,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6723,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3827,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,(R (R Z4933 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6132,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z7029,Z2841,Z2841⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4079 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 Z1443 124),(R (R (R Z5050 u12 12) u76 76) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2313 109),Z6371,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3028 124),Z7390,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4386,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2503 49),Z6520,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3337,(R Z7674 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1171 u24 24),(R Z4764 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1949,Z6004,Z1949,Z1949⟩,⟨Z2752,Z6810,Z2752,Z2752⟩⟩,⟨⟨(R Z347 u72 72),Z3874,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1346,(R (R Z4968 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2183,Z6180,Z2183,Z2183⟩,⟨Z2878,Z7088,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4108 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5126 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7510 u24 24),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z953,Z4494,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5642 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6574,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3413,Z7804,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z4608,Z1042,Z1042⟩,⟨(R u100 Z1845 100),Z5748,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3729,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R (R Z4875 u72 72) u127 127),Z1198,Z1198⟩,⟨(R u39 Z1996 39),Z6052,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2777,Z6913,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),(R Z4007 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z4997 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2233,(R Z6246 u24 24),Z2233,Z2233⟩,⟨Z2965,Z7139,Z2965,Z2965⟩⟩,⟨⟨(R Z747 u16 16),Z4175,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5245,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2381,(R Z6460 u24 24),Z2381,Z2381⟩,⟨(R Z3207 u128 128),Z7548,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1121 u24 24),Z4696,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u100 Z1861 100),(R Z5859 u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2614 113),Z6678,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,Z3773,Z268,Z268⟩,⟨(R u29 Z1267 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2056 u36 36),Z6084,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u39 Z2803 39),(R Z6971 u24 24),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z505,(R (R Z4051 u12 12) u76 76),Z505,Z505⟩,⟨Z1407,(R (R (R Z5028 u12 12) u76 76) u127 127),Z1407,Z1407⟩,⟨(R u124 Z2271 124),(R Z6353 u24 24),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2988 124),Z7270,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4322,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1557 29),Z5476,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 Z2452 64),Z6496,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3284 64),(R Z7638 u24 24),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1144,Z1144⟩,⟨Z1925,Z5980,Z1925,Z1925⟩,⟨(R u113 Z2708 113),Z6735,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1328,(R (R Z4953 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2150,Z6142,Z2150,Z2150⟩,⟨Z2846,Z7054,Z2846,Z2846⟩⟩,⟨⟨Z555,(R (R Z4088 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1469 29),Z5059,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3035 124),Z7493,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z927,(R Z4418 u127 127),Z927,Z927⟩,⟨(R u80 Z1638 80),Z5554,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z6540,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3355,Z7719,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1177,(R Z4780 u72 72),Z1177,Z1177⟩,⟨Z1963,Z6012,Z1963,Z1963⟩,⟨Z2756,(R Z6823 u24 24),Z2756,Z2756⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3879,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R (R Z4974 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2187,(R Z6188 u24 24),Z2187,Z2187⟩,⟨(R Z2887 u128 128),(R Z7095 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z671,(R (R Z4116 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1493 93),Z5158,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6422,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7522,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z981,Z4519,Z981,Z981⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3427,Z7835,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R Z4620 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1849 100),(R Z5806 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2586 49),Z6638,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1231,(R (R Z4900 u72 72) u127 127),Z1231,Z1231⟩,⟨(R u39 Z2003 39),Z6060,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2781,Z6926,Z2781,Z2781⟩⟩,⟨⟨Z469,(R Z4023 u72 72),Z469,Z469⟩,⟨Z1388,(R (R Z5003 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2238,Z6256,Z2238,Z2238⟩,⟨(R Z2969 u60 60),Z7159,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4186 u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),Z5299,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),(R Z6468 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3228,(R Z7570 u24 24),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z4708 u127 127),Z1128,Z1128⟩,⟨(R u100 Z1865 100),(R Z5871 u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2626,Z6690,Z2626,Z2626⟩⟩,⟨⟨Z282,Z3795,Z282,Z282⟩,⟨(R u93 Z1292 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u100 Z2073 100),Z6102,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2820,(R Z6977 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4062 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1411,(R (R Z5040 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u100 Z2279 100),Z6360,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2999,Z7312,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5498 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2479 80),Z6504,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3320,(R Z7648 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1148,Z1148⟩,⟨Z1937,Z5988,Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z6760,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3852,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1333,(R (R Z4959 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2156,Z6150,Z2156,Z2156⟩,⟨(R u64 Z2854 64),Z7060,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4096 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5072 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3082 124),(R Z7502 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4449,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1646 80),Z5579,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2512 113),Z6550,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7770,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z4822 u72 72),Z1181,Z1181⟩,⟨Z1971,Z6020,Z1971,Z1971⟩,⟨Z2762,Z6833,Z2762,Z2762⟩⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,⟨Z1357,(R (R Z4979 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2193,Z6204,Z2193,Z2193⟩,⟨(R Z2892 u128 128),Z7101,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4120 u12 12) u76 76) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),Z5176,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7532,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z986 u84 84),Z4538,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1736 u36 36),(R Z5697 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2531 49),Z6590,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z997 20),Z4548,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1765,Z5718,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6606,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z1187,(R (R Z4837 u72 72) u127 127),Z1187,Z1187⟩,⟨Z1976,Z6034,Z1976,Z1976⟩,⟨Z2770,Z6887,Z2770,Z2770⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3979 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1368,(R (R Z4986 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2207,Z6216,Z2207,Z2207⟩,⟨(R u113 Z2928 113),(R Z7110 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z709 80),Z4154,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1502 29),Z5216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6444,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3158,Z7537,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z4660,Z1095,Z1095⟩,⟨(R u100 Z1854 100),(R Z5842 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2591 49),Z6656,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4908 u12 12) u76 76),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u39 Z2038 39),Z6072,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2786,Z6954,Z2786,Z2786⟩⟩,⟨⟨(R Z483 u12 12),(R Z4043 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1395,(R (R Z5010 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨(R u124 Z2976 124),Z7211,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4227,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),Z5438,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6478 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u64 Z3268 64),Z7582,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,(R Z4730 u127 127),Z1136,Z1136⟩,⟨(R u100 Z1870 100),Z5960,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6717,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z293,Z3818,Z293,Z293⟩,⟨Z1310,(R (R Z4930 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u109 Z2115 109),(R Z6122 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7011,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4074 u12 12) u76 76),Z531,Z531⟩,⟨(R u20 Z1418 20),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2303 45),Z6368,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3023 u60 60),(R Z7336 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4356,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5505 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6514,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3327,(R Z7661 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z4757 u72 72),Z1167,Z1167⟩,⟨Z1946,Z5998,Z1946,Z1946⟩,⟨Z2748,Z6800,Z2748,Z2748⟩⟩,⟨⟨Z321,Z3861,Z321,Z321⟩,⟨Z1343,(R (R (R Z4965 u12 12) u76 76) u127 127),Z1343,Z1343⟩,⟨Z2177,Z6162,Z2177,Z2177⟩,⟨Z2870,Z7085,Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4104 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5120,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3093 124),(R Z7507 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4466 u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5634,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6561,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3393,Z7799,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1004 20),Z4604,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u100 Z1801 100),(R Z5742 u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2557 113),Z6616,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3719,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1195,(R Z4869 u72 72),Z1195,Z1195⟩,⟨(R u39 Z1984 39),Z6045,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2774,Z6906,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z415 1),(R Z3999 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R (R Z4993 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2223,Z6228,Z2223,Z2223⟩,⟨Z2942,Z7122,Z2942,Z2942⟩⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,⟨(R u29 Z1506 29),Z5230,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z6454 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3202,Z7542,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),(R Z4691 u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u100 Z1858 100),Z5853,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u29 Z1260 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2045,Z6078,Z2045,Z2045⟩,⟨(R u39 Z2795 39),Z6963,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z502,(R (R Z4048 u72 72) u127 127),Z502,Z502⟩,⟨Z1402,(R (R Z5024 u12 12) u76 76),Z1402,Z1402⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z6284,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z2985 124),(R Z7234 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4247,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R Z6486 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3278 64),Z7619,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5968,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6725,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3829,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,(R (R Z4935 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2133,Z6136,Z2133,Z2133⟩,⟨(R u64 Z2842 64),Z7039,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4080 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u124 Z1446 124),(R (R Z5052 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2314 109),Z6372,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3029 124),(R Z7489 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u20 Z896 20),Z4402,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,(R Z7675 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),(R Z4766 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1950,Z6006,Z1950,Z1950⟩,⟨Z2753,Z6812,Z2753,Z2753⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3875,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1347,(R (R Z4970 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2184,Z6182,Z2184,Z2184⟩,⟨Z2879,Z7089,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4113 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5133,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7513,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z962,Z4506,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5643,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6576,Z2522,Z2522⟩,⟨Z3417,Z7808,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4614,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1846 100),Z5797,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2577 49),Z6632,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3730,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1199,(R (R Z4888 u72 72) u127 127),Z1199,Z1199⟩,⟨(R u39 Z1998 39),(R Z6054 u24 24),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2778,Z6919,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),(R Z4014 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z4998 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2235,(R Z6248 u24 24),Z2235,Z2235⟩,⟨Z2966,Z7146,Z2966,Z2966⟩⟩,⟨⟨(R Z748 u16 16),Z4176,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),Z5253,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R Z6462 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),Z7553,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1122,Z4702,Z1122,Z1122⟩,⟨(R u100 Z1862 100),(R Z5862 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z269,Z3774,Z269,Z269⟩,⟨(R u93 Z1281 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u100 Z2067 100),Z6086,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u39 Z2807 39),(R Z6973 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4052 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R (R Z5036 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u100 Z2273 100),(R Z6354 u24 24),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2990,Z7285,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4326,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z6498,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,(R Z7639 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1145,Z1145⟩,⟨Z1930,(R Z5982 u24 24),Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z6736 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z302,Z3847,Z302,Z302⟩,⟨Z1329,(R (R Z4954 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2151,Z6144,Z2151,Z2151⟩,⟨(R u64 Z2848 64),Z7055,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z556,(R (R Z4093 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1470 29),Z5060,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u127 127),Z7495,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z928,Z4422,Z928,Z928⟩,⟨(R u80 Z1640 80),(R Z5558 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),Z6544,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,Z7725,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1178,(R Z4782 u72 72),Z1178,Z1178⟩,⟨Z1964,Z6014,Z1964,Z1964⟩,⟨Z2757,(R Z6825 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R Z352 u103 103),Z3880,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,(R (R Z4975 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2188,Z6190,Z2188,Z2188⟩,⟨(R Z2888 u128 128),Z7096,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z688,(R (R (R Z4117 u12 12) u76 76) u127 127),Z688,Z688⟩,⟨(R u93 Z1494 93),Z5160,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6424,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7523,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4527,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1733 u36 36),Z5674,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3428,Z7844,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4649,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1850 100),Z5807,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2587 49),Z6640,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z4903 u72 72) u127 127),Z1236,Z1236⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨Z2782,(R Z6947 u24 24),Z2782,Z2782⟩⟩,⟨⟨Z478,(R Z4030 u72 72),Z478,Z478⟩,⟨Z1389,(R (R Z5005 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2239,Z6258,Z2239,Z2239⟩,⟨(R Z2970 u60 60),Z7165,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4187 u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),Z5305,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6470 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3229,(R Z7572 u24 24),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1132,Z4714,Z1132,Z1132⟩,⟨(R u100 Z1866 100),Z5922,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2628,Z6692,Z2628,Z2628⟩⟩,⟨⟨Z283,Z3797,Z283,Z283⟩,⟨(R u93 Z1293 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6106,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6984,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z510,(R (R Z4063 u12 12) u76 76),Z510,Z510⟩,⟨Z1412,(R (R (R Z5041 u12 12) u76 76) u127 127),Z1412,Z1412⟩,⟨(R u124 Z2280 124),Z6362,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3018,(R Z7320 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4343,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5499,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u128 128),Z6506,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3323,(R Z7652 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1160,Z1160⟩,⟨Z1940,Z5990,Z1940,Z1940⟩,⟨Z2731,Z6793,Z2731,Z2731⟩⟩,⟨⟨(R u39 Z310 39),Z3854,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1335,(R (R Z4960 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2157,Z6152,Z2157,Z2157⟩,⟨(R u64 Z2857 64),Z7062,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4098 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),Z5097,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6402 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3086 124),(R Z7503 u24 24),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4450,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1649 80),(R Z5580 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,Z7778,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1182,(R Z4824 u72 72),Z1182,Z1182⟩,⟨Z1972,Z6022,Z1972,Z1972⟩,⟨Z2763,Z6857,Z2763,Z2763⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨Z1358,(R (R Z4980 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2196,Z6208,Z2196,Z2196⟩,⟨Z2893,Z7103,Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),Z4130,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5182 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6432,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7533,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z988,Z4539,Z988,Z988⟩,⟨(R u100 Z1749 100),Z5698,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z998 20),(R Z4550 u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1789 u36 36),Z5720,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2554 113),Z6608,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u20 Z147 20),Z3712,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1190,(R Z4843 u72 72),Z1190,Z1190⟩,⟨(R u39 Z1980 39),Z6035,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2771,(R Z6889 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z406,(R Z3983 u72 72),Z406,Z406⟩,⟨Z1369,(R (R Z4987 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2209,Z6218,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z7111 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4155,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1503 29),Z5217,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R Z6449 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),Z7539,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z4668,Z1102,Z1102⟩,⟨(R u100 Z1855 100),Z5843,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2602 113),Z6658,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z250,Z3759,Z250,Z250⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4909 u12 12) u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u39 Z2039 39),Z6073,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2787,(R Z6959 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R Z485 u12 12),(R Z4044 u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1396,(R (R (R Z5011 u12 12) u76 76) u127 127),Z1396,Z1396⟩,⟨(R (R Z2263 u36 36) u60 60),Z6274,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z2979,Z7216,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z807 80),Z4239,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),(R Z6480 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3272 64),Z7597,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z4732 u127 127),Z1137,Z1137⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u124 Z2665 124),Z6718,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3823,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1315,(R (R Z4931 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z6126,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7012,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4075 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u20 Z1424 20),(R (R Z5047 u12 12) u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2306 45),Z6369,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3024 u60 60),(R Z7341 u24 24),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5508 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z6516,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3333,(R Z7669 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),(R Z4759 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1947,Z6000,Z1947,Z1947⟩,⟨Z2749,(R Z6806 u24 24),Z2749,Z2749⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨Z1344,(R (R Z4966 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2178,Z6172,Z2178,Z2178⟩,⟨Z2873,Z7086,Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4106 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3094 124),(R Z7508 u24 24),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u20 Z942 20),Z4490,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5636,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3395,Z7801,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),Z4606,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1811,Z5743,Z1811,Z1811⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3725,Z194,Z194⟩,⟨Z1196,(R Z4872 u72 72),Z1196,Z1196⟩,⟨(R u39 Z1986 39),Z6046,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2775,Z6907,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),(R Z4002 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,(R (R Z4995 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2224,Z6238,Z2224,Z2224⟩,⟨Z2946,Z7124,Z2946,Z2946⟩⟩,⟨⟨(R Z745 u16 16),Z4171,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),Z5233,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),(R Z6456 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3205 u128 128),Z7543,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z35,Z35⟩,⟨(R Z1118 u24 24),(R Z4692 u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u100 Z1859 100),(R Z5856 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3765,Z263,Z263⟩,⟨(R u29 Z1261 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2046,Z6080,Z2046,Z2046⟩,⟨Z2796,Z6964,Z2796,Z2796⟩⟩,⟨⟨Z503,(R (R Z4049 u12 12) u76 76),Z503,Z503⟩,⟨Z1404,(R (R Z5025 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2269,Z6350,Z2269,Z2269⟩,⟨(R u124 Z2986 124),Z7244,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4250 u127 127),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6488 u24 24),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R u64 Z3279 64),Z7625,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1142,Z1142⟩,⟨(R Z1920 u103 103),Z5974,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6732,Z2681,Z2681⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1323,(R (R (R Z4936 u12 12) u76 76) u127 127),Z1323,Z1323⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z2843,(R Z7041 u24 24),Z2843,Z2843⟩⟩,⟨⟨Z538,(R (R Z4086 u12 12) u76 76),Z538,Z538⟩,⟨(R u124 Z1452 124),(R (R (R Z5053 u12 12) u76 76) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),Z6374,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3033 124),Z7490,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z908,Z4406,Z908,Z908⟩,⟨(R (R Z1627 u16 16) u24 24),Z5552,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),Z6528,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R Z7680 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1173 u24 24),(R (R Z4767 u72 72) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1960,Z6008,Z1960,Z1960⟩,⟨Z2754,(R Z6818 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3876,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,(R (R Z4972 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2185,Z6184,Z2185,Z2185⟩,⟨Z2882,Z7091,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4114 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5142,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6416,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7514,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z979,(R Z4510 u127 127),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5645,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,Z7810,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1051 29),Z4616,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1847 100),Z5800,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2578 49),Z6634,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z218,Z3732,Z218,Z218⟩,⟨Z1200,(R Z4896 u72 72),Z1200,Z1200⟩,⟨(R u39 Z1999 39),(R Z6056 u24 24),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2779,(R Z6920 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),(R Z4015 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z5000 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2236,Z6250,Z2236,Z2236⟩,⟨(R Z2967 u60 60),Z7148,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z750,Z4182,Z750,Z750⟩,⟨(R u93 Z1527 93),Z5256,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6464 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3209,Z7559,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,Z4704,Z1124,Z1124⟩,⟨(R u100 Z1863 100),Z5864,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2616 113),Z6682,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z3793,Z270,Z270⟩,⟨(R u93 Z1286 93),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2068 100),Z6088,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2809,(R Z6974 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4054 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1409,(R (R Z5037 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u124 Z2274 124),(R Z6356 u24 24),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2991,(R Z7308 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4334,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),Z5492,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2470 80),Z6500,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3318,(R Z7640 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z1146,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1146,Z1146⟩,⟨Z1934,(R Z5984 u24 24),Z1934,Z1934⟩,⟨(R u113 Z2714 113),Z6737,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z305,Z3848,Z305,Z305⟩,⟨Z1330,(R (R Z4955 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2152,Z6146,Z2152,Z2152⟩,⟨(R u64 Z2851 64),(R Z7056 u24 24),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z557,(R (R Z4094 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1473 29),Z5061,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3080 124),Z7497,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z929,Z4443,Z929,Z929⟩,⟨Z1643,Z5567,Z1643,Z1643⟩,⟨(R u113 Z2510 113),Z6546,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,Z7744,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1179,(R (R Z4783 u72 72) u127 127),Z1179,Z1179⟩,⟨Z1966,Z6016,Z1966,Z1966⟩,⟨Z2758,(R Z6826 u24 24),Z2758,Z2758⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1355,(R (R Z4977 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R Z2890 u128 128),Z7098,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z689,(R (R (R Z4118 u12 12) u76 76) u127 127),Z689,Z689⟩,⟨(R u93 Z1495 93),Z5163,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,Z7527,Z3105,Z3105⟩⟩,⟨⟨(R Z984 u84 84),Z4534,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1734 u36 36),Z5688,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2528 49),Z6586,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3430,Z7846,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4652,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1851 100),Z5812,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2588 49),Z6644,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,(R (R Z4904 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u39 Z2032 39),Z6068,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2783,Z6948,Z2783,Z2783⟩⟩,⟨⟨Z479,(R Z4035 u72 72),Z479,Z479⟩,⟨Z1391,(R (R Z5006 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨(R Z2972 u60 60),(R Z7203 u24 24),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4198,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R Z5306 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),(R Z6472 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,(R Z7573 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z4716,Z1133,Z1133⟩,⟨(R u100 Z1867 100),Z5954,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6694,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨Z1304,(R (R Z4925 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R Z2835 u127 127),Z6987,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4064 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1413,(R (R Z5042 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6365,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R Z3020 u60 60),(R Z7332 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4348,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5501,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6508,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,(R Z7653 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1161,Z1161⟩,⟨Z1941,Z5992,Z1941,Z1941⟩,⟨Z2734,(R Z6794 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨Z1336,(R (R Z4961 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2158,Z6154,Z2158,Z2158⟩,⟨(R Z2863 u24 24),Z7082,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4101 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),Z5100,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R Z6403 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),(R Z7504 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4451,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1654 u128 128),Z5593,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2514 113),Z6554,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,Z7789,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,(R (R Z4825 u72 72) u127 127),Z1183,Z1183⟩,⟨Z1973,Z6024,Z1973,Z1973⟩,⟨Z2764,Z6876,Z2764,Z2764⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3886,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1359,(R (R Z4982 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2197,Z6210,Z2197,Z2197⟩,⟨(R u49 Z2895 49),(R Z7107 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4131,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),Z5183,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6434,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z991 20),Z4540,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1750 100),Z5700,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z999 20),(R Z4552 u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1799 100),Z5738,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2555 113),Z6610,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u20 Z153 20),Z3715,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1193,(R (R Z4848 u72 72) u127 127),Z1193,Z1193⟩,⟨(R u39 Z1981 39),Z6036,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2772,Z6903,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z408 1),(R Z3991 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z4989 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2210,Z6220,Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R Z7112 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4156,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1504 29),Z5220,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R Z6450 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3176,Z7540,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z4671 u127 127),Z1114,Z1114⟩,⟨(R u100 Z1856 100),Z5845,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z259,Z3761,Z259,Z259⟩,⟨Z1254,(R (R Z4910 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u39 Z2040 39),Z6074,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u39 Z2790 39),Z6960,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z491,(R (R Z4046 u72 72) u127 127),Z491,Z491⟩,⟨Z1400,(R (R Z5022 u12 12) u76 76),Z1400,Z1400⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z6276,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z2983 124),Z7223,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4240,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),(R Z5442 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),(R Z6482 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3273 64),Z7606,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1138,Z1138⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5964,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u100 Z2666 100),(R Z6719 u24 24),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z295 u72 72),Z3825,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1316,(R (R Z4932 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z6128,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z7016,Z2840,Z2840⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4078 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1440,(R (R Z5049 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6370,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3025,Z7371,Z3025,Z3025⟩⟩,⟨⟨Z883,(R Z4366 u127 127),Z883,Z883⟩,⟨(R u93 Z1591 93),Z5516,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z6518,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3335,(R Z7671 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),(R Z4761 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1948,Z6002,Z1948,Z1948⟩,⟨Z2750,Z6807,Z2750,Z2750⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨Z1345,(R (R Z4967 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2182,Z6178,Z2182,Z2182⟩,⟨Z2876,Z7087,Z2876,Z2876⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4107 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1488 93),Z5125,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨(R u124 Z3098 124),(R Z7509 u24 24),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u20 Z943 20),Z4492,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5637 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6572,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3397,Z7803,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1009 20),Z4607,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1817 u103 103),Z5745,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6624,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3726,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1197,(R Z4874 u72 72),Z1197,Z1197⟩,⟨(R u39 Z1987 39),Z6048,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2776,Z6910,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R Z4006 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R (R Z4996 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2225,Z6244,Z2225,Z2225⟩,⟨Z2952,Z7138,Z2952,Z2952⟩⟩,⟨⟨(R Z746 u16 16),Z4174,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5242,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),(R Z6458 u24 24),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u128 128),Z7544,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1119 u24 24),Z4694,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u100 Z1860 100),Z5858,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3767,Z267,Z267⟩,⟨(R u29 Z1266 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2050,Z6082,Z2050,Z2050⟩,⟨(R u39 Z2797 39),Z6967,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z504,(R (R Z4050 u12 12) u76 76),Z504,Z504⟩,⟨Z1406,(R (R Z5027 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u100 Z2270 100),Z6352,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u124 Z2987 124),Z7268,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4251 u127 127),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1556 29),Z5474,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6494,Z2435,Z2435⟩,⟨(R u64 Z3280 64),(R Z7637 u24 24),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1143,Z1143⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6734,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3833,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,(R (R Z4952 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2138,Z6140,Z2138,Z2138⟩,⟨(R u64 Z2845 64),Z7049,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z551,(R (R Z4087 u12 12) u76 76),Z551,Z551⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5056 u12 12) u76 76) u127 127),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2316 109),Z6378,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3034 124),Z7492,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z926,Z4414,Z926,Z926⟩,⟨Z1637,Z5553,Z1637,Z1637⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,Z7706,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1175,(R Z4773 u72 72),Z1175,Z1175⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨Z2755,(R Z6821 u24 24),Z2755,Z2755⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3878,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1349,(R (R Z4973 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2186,(R Z6186 u24 24),Z2186,Z2186⟩,⟨Z2885,Z7093,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4115 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5143,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3102 124),Z7516,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z980,Z4518,Z980,Z980⟩,⟨Z1712,(R Z5646 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3422,Z7825,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R Z4618 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1848 100),(R Z5801 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2579 49),Z6636,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1229,(R Z4899 u72 72),Z1229,Z1229⟩,⟨(R u39 Z2001 39),Z6058,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2780,Z6924,Z2780,Z2780⟩⟩,⟨⟨Z459,(R Z4016 u72 72),Z459,Z459⟩,⟨Z1386,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1386,Z1386⟩,⟨Z2237,Z6252,Z2237,Z2237⟩,⟨(R Z2968 u60 60),Z7154,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4183,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z5279,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R Z6466 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3216 64),(R Z7567 u24 24),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,(R Z4706 u127 127),Z1125,Z1125⟩,⟨(R u100 Z1864 100),(R Z5868 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2617 113),Z6684,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z272,Z3794,Z272,Z272⟩,⟨(R u93 Z1287 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z6096,Z2070,Z2070⟩,⟨Z2817,(R Z6975 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4055 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1410,(R (R Z5038 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6358,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z2997,Z7311,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4335,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5493 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2476 80),Z6502,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3319,(R Z7641 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1147,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1147,Z1147⟩,⟨Z1936,Z5986,Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6742,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z3850,Z308,Z308⟩,⟨Z1332,(R (R Z4957 u12 12) u76 76),Z1332,Z1332⟩,⟨Z2153,Z6148,Z2153,Z2153⟩,⟨Z2852,Z7057,Z2852,Z2852⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4095 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),Z5067,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6388,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3081 124),(R Z7501 u24 24),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4448,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u80 Z1644 80),(R Z5576 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),Z6548,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3361,Z7761,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R Z4815 u72 72),Z1180,Z1180⟩,⟨Z1969,Z6018,Z1969,Z1969⟩,⟨Z2760,Z6831,Z2760,Z2760⟩⟩,⟨⟨Z357,Z3883,Z357,Z357⟩,⟨Z1356,(R (R (R Z4978 u12 12) u76 76) u127 127),Z1356,Z1356⟩,⟨Z2191,Z6200,Z2191,Z2191⟩,⟨(R Z2891 u128 128),Z7099,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4119 u12 12) u76 76) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),Z5173,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6428,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7531,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z985 u84 84),Z4536,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1735 u36 36),Z5694,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1852 100),(R Z5816 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4906 u12 12) u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z2033 39),Z6069,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2784,Z6950,Z2784,Z2784⟩⟩,⟨⟨(R Z481 u12 12),(R Z4036 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1392,(R (R Z5007 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2241,Z6268,Z2241,Z2241⟩,⟨(R u124 Z2973 124),Z7206,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4211,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R Z5312 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R Z6474 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3266 64),(R Z7576 u24 24),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,(R Z4718 u127 127),Z1134,Z1134⟩,⟨(R u100 Z1868 100),Z5956,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u124 Z2659 124),Z6696,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z291,Z3811,Z291,Z291⟩,⟨Z1307,(R (R Z4926 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6116,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),Z7003,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z512,(R (R Z4066 u12 12) u76 76),Z512,Z512⟩,⟨Z1414,(R (R Z5043 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6366,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R Z3021 u60 60),(R Z7334 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4350,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5502 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6510,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,(R Z7658 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1164,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1164,Z1164⟩,⟨Z1943,Z5994,Z1943,Z1943⟩,⟨Z2742,Z6795,Z2742,Z2742⟩⟩,⟨⟨(R u39 Z315 39),Z3856,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1337,(R (R Z4962 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2159,Z6156,Z2159,Z2159⟩,⟨Z2867,(R Z7083 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4102 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5101 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z6404 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3088 124),(R Z7505 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z934,Z4455,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,Z7797,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,(R Z4831 u72 72),Z1184,Z1184⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨Z2768,Z6884,Z2768,Z2768⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1360,(R (R Z4984 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨Z2916,(R Z7108 u24 24),Z2916,Z2916⟩⟩,⟨⟨Z696,Z4146,Z696,Z696⟩,⟨Z1500,Z5185,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6436,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7535,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z992 20),Z4546,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1751 100),(R Z5701 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31792 ok31792)
