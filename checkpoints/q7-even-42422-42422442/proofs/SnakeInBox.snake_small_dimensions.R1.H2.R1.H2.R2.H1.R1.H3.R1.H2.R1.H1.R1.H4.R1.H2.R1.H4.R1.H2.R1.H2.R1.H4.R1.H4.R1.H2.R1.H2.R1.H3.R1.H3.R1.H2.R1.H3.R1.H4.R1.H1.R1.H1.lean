import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s30833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 1044931881714614408) (lf 138552827412566) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027399367) (lf 138001998053396) (lf 14027399367) (lf 14027399367)) (node (lf 15906726059) (lf 7674512145478718750734) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 13691805772) (lf 13490004101) (lf 13490004101)) (node (lf 1369129474381430828) (lf 7527055302971760164908) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709085556937) (lf 1130538757541249062) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 891802896239460374) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954848892909928580) (lf 1080971125838446656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 8855401025763917086774) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955020955674) (lf 1130534362313244752) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 66528440393785) (lf 891820490170597424) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15101075615) (lf 138550008840236) (lf 15101075615) (lf 15101075615)) (node (lf 16980091037) (lf 1071941932593037320) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1098987169857306632) (lf 1925351) (lf 1925351)) (lf 3375389))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 9297969746852769595420) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 1130500273559961622) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 891809492772454414) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797121270128132100) (lf 783715955829489692) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1130537658700693552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8892402629997261095088) (lf 9076680872263355498518) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 100615985488007) (lf 1135023665269669972) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524816023605) (lf 1008911877701107776) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321741) (lf 1108015258624950299) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 1107994372333289528) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773348927598900822020) (lf 123157382692916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 864796144030826654) (lf 1130511268005314572) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693605) (lf 6124985642184786214924) (lf 7315693605) (lf 7315693605)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 963856090218020892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1130538756467507222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368015970476) (lf 9002749779680795328532) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863667727) (lf 918828892922937388) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 900815588220796974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1130538758749208632) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 891809494248849444) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153935386148872) (lf 10469621788) (lf 153935386148872) (lf 153935386148872)) (node (lf 1548467) (lf 1080980466318344270) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 8707493781512778776584) (lf 16980353181) (lf 16980353181)) (node (lf 794689) (lf 8781713136357328388164) (lf 794689) (lf 794689))) (node (node (lf 88859811120685952352403462) (lf 12885540928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 1130485979371716622) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 891802895568371724) (lf 7986815079) (lf 7986815079)) (lf 3326257))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 864777997927317534) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 1130504672680280102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436268718) (lf 1062958373643583508) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12013723795) (lf 95668451344430) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7527172400960118521908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 138002669551696) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 8781587017975575740452) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684861581) (lf 123155906297886) (lf 12684861581) (lf 12684861581)) (node (lf 4362575917) (lf 747682759421771784) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 8707610875103090622472) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 8781695128555888640080) (lf 3178761) (lf 3178761))) (node (node (lf 15637815463) (lf 117661435084876) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172895966150788) (lf 1071941932995690510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 7674728317161321299980) (lf 1908841) (lf 1908841)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 16107110512) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1062934734143586324) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 7231799294908138962958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154988) (lf 7822230229749414133804) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 131955422757064) (lf 1130511270421233712) (lf 131955422757064) (lf 131955422757064)) (node (lf 7583965233) (lf 7231871356900223533078) (lf 7583965233) (lf 7583965233))) (node (node (lf 954862087519248516) (lf 1135012670153392192) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 8855337980866691924032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1130538760359821392) (lf 2056413) (lf 2056413)) (node (lf 8121131113) (lf 1071965574777389104) (lf 8121131113) (lf 8121131113))) (node (node (lf 123158188507292) (lf 112161863598126) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 1107970729612066824) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 7822284264148849655836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1130511268676403222) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 8707745986390446866446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049477) (lf 774708756708950046) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 8855392013067104190508) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 1130511270958104632) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1990771) (lf 1107994370051588118) (lf 1990771) (lf 1990771))) (node (node (lf 963857191810515078) (lf 123156242038880) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719541) (lf 1135012667536113728) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 1130537662861443182) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 936857587298205764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15369347237) (lf 105565330604086) (lf 15369347237) (lf 15369347237)) (node (lf 12953575609) (lf 1130517865075179532) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 7674512144379207122956) (lf 15906709733) (lf 15906709733)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 774706005379743774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 882795697320525860) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929839) (lf 7674674278363839266836) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96217938911367) (lf 1008900885470511148) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 95665565319214) (lf 99517816152213) (lf 99517816152213)) (node (lf 1540282755446358038) (lf 1130517868833275972) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 139104664576181) (lf 7674674287159932289060) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 131951865233436) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 8855401042256591503444) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 7231790284410349322248) (lf 6376054863) (lf 6376054863)) (node (lf 8121098305) (lf 1062963874557165648) (lf 8121098305) (lf 8121098305))) (node (node (lf 12282290311) (lf 131954281152576) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943860034904130) (lf 792718756098211854) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 6789194529629104635916) (lf 7986798631) (lf 7986798631)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 11677319203) (lf 13355786375) (lf 13355786375)) (node (lf 131404458745999) (lf 9298059819944828796958) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 138001998200870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 8781587009179482718228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 918841538447507508) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 8855355988668131672116) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255881) (lf 138004548599916) (lf 15101255881) (lf 15101255881)) (node (lf 7986667575) (lf 9076861023945032040484) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551816850382935736334) (lf 95669054717996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 828747552714588168) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 7674674271766769500168) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 9076861061328427384936) (lf 3326217) (lf 3326217))) (node (node (lf 12416589989) (lf 138552156323916) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 1130538755930636302) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196226605860044872) (lf 9076680866765797359628) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 7527046286976412385308) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 1098963531162615828) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 7231862345302922264590) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 12953460911) (lf 7527091331768779194412) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1130517867491098672) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 7231952421693516349462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691241495) (lf 112161125417036) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 8855355995265201438784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1130534363923857512) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 891820490707468344) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 319523) (lf 131953073193006) (lf 319523) (lf 319523)) (node (lf 516143) (lf 698140415009931276) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 9076842994153359736840) (lf 1990819) (lf 1990819)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 7527172387765978988572) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 1130517865746268182) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 8781587005880947834894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907278172292) (lf 89620801847326) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 7379517380278345973806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916741) (lf 1130517868027969592) (lf 14295916741) (lf 14295916741)) (node (lf 16443662515) (lf 8707908120375079010326) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 138549404860536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 8855392028460266979400) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 5239505895649074839560) (lf 15101305037) (lf 15101305037)) (node (lf 1024113) (lf 1098987173883838532) (lf 1024113) (lf 1024113))) (node (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 1130533258238197772) (lf 12953526449) (lf 12953526449)) (node (lf 16443613413) (lf 6789077436038792790028) (lf 16443613413) (lf 16443613413)) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 810734802398773278) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1130517866685792292) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 7674728321559367811092) (lf 7449927727) (lf 7449927727))) (node (node (lf 95668115988618) (lf 1135001675037114412) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973625493) (lf 7084369478396991160372) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 1130533261996294212) (lf 14430134471) (lf 14430134471)) (node (lf 139104664330421) (lf 936857585150722084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 95668115193886) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 1135039055815180400) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 7231799291609604079624) (lf 6375989279) (lf 6375989279)) (node (lf 3195139) (lf 1062977068696698984) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 13422411848) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 882790748645785614) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 7231952416195958210572) (lf 15638257831) (lf 15638257831)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651726) (lf 954849990474891294) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1130531060959739942) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 9003056024455457079316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704687637) (lf 1135006073083625524) (lf 5704687637) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 7527136373262611120182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14363033800) (lf 138005085470836) (lf 14363033800) (lf 14363033800)) (node (lf 135805928259798) (lf 1044943976342028326) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671546511) (lf 109962706092076) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 108862054137864) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 7674728314962298044424) (lf 843843) (lf 843843)) (lf 3326221)) (node (node (lf 15637880997) (lf 16912449614) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 747682760227078164) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 1098987170125742092) (lf 15638257865) (lf 15638257865)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 1130493676490096662) (lf 15638077641) (lf 15638077641)) (node (lf 110016824881924623630434348) (lf 8781388847497343172622) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 42333143932939) (lf 1597560) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686381) (lf 7822320301741961707564) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 1130533260654116912) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856689) (lf 891820488425766934) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47832447049751) (lf 138551552344142) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 954868682172563520) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1071986464089030764) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 936857586492899384) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 792718755963994124) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 9076870015751124008968) (lf 7852597349) (lf 7852597349)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 8855392004271011168284) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1130533258909286422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 7674521155976508391444) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980775231620) (lf 878297596391964716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 9297978763947629002798) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832803989) (lf 1130533261190987832) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 9076897045045469675542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825377289) (lf 100066027552796) (lf 3825377289) (lf 3825377289)) (node (lf 516139) (lf 1080976068271784012) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 6789032397843495747592) (lf 16980353237) (lf 16980353237)) (node (lf 991329) (lf 9002947964452679057476) (lf 991329) (lf 991329))) (node (node (lf 10846928735012479320070) (lf 12214796342) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 1130537656284774412) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 8559964867118130970636) (lf 16443547813) (lf 16443547813)) (lf 3178801))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 819742001653530654) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 1098968479434702884) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192058031) (lf 9002893894868871446548) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 900815593925050414) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 7896071253637961613364) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650887) (lf 1130537660042870852) (lf 16577650887) (lf 16577650887)) (node (lf 1103514964915290292) (lf 1098987171736354852) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164998020038606860) (lf 112160789856286) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 698139315229851656) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 9076473698983914684424) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 1108015263993741420) (lf 3449251) (lf 3449251))) (node (node (lf 11208532105) (lf 13422755912) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167502018) (lf 1130517865209397262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959)) (lf 3350935))) (node (node (node (lf 4899020807) (lf 13087801408) (lf 4899020807) (lf 4899020807)) (node (lf 35737416622125) (lf 1080950780041494558) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 1130534359494672422) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 9076897043945958047764) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626117) (lf 107214598504502) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 9298023804341949300790) (lf 105015777091735) (lf 105015777091735)) (node (lf 761939) (lf 1130531063778312272) (lf 761939) (lf 761939)) (node (lf 135805122822326) (lf 8707908129171172032550) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14966579343) (lf 117659287601196) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 1044920334828765192) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 936857583271673864) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 15637815433) (lf 138552693194836) (lf 15637815433) (lf 15637815433)) (node (lf 114912455614661) (lf 828747553519894548) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 8707908114877520871436) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 1044936279761125512) (lf 131956428636256) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035271) (lf 936833944576983060) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 8781316789903305113614) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960357789828) (lf 1335374) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124835161333678124) (lf 7084360466799689891884) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132505178579145) (lf 828759098861748272) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161873) (lf 7674584207470803320854) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087519248530) (lf 105564055994432) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418967) (lf 963870383869182006) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1098992668690514000) (lf 1827037) (lf 1827037)) (node (lf 8121147497) (lf 936857585956028464) (lf 8121147497) (lf 8121147497))) (node (node (lf 15101075613) (lf 100067235512366) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 1130534357481406472) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1107994369112064008) (lf 1990887) (lf 1990887)) (lf 3391773))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 7084369465202851627036) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 1130504671606538262) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 7674638246268285353998) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121271134789636) (lf 810737553593761820) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3691421747) (lf 918828890037256236) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1107982275759226928) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 936857584211197974) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118208171532423) (lf 117658683899990) (lf 118208171532423) (lf 118208171532423)) (node (lf 8120639541) (lf 9298167925027583557696) (lf 8120639541) (lf 8120639541)) (node (lf 6510321693) (lf 1108015261108060268) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703804) (lf 8560226100085774745656) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414894044026257412) (lf 131953475846196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 108862054170636) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 6789068428839538032652) (lf 7852564549) (lf 7852564549)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1080949680529866780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 747687708499165220) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 7674593213570546450452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961448981879698046982) (lf 918841537910636588) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 8855337970971087274030) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 108864805756996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 7674638258362913259556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 116556286296142) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 891790800671850504) (lf 6510338135) (lf 6510338135)) (node (lf 8389599329) (lf 9003074065242245660740) (lf 8389599329) (lf 8389599329))) (node (node (lf 12282355879) (lf 116561118134336) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 738675560569667598) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 7674584201973245181964) (lf 7047274535) (lf 7047274535)) (lf 3375413))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 9298023791147809767454) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 882796796832153638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235950) (lf 1107994369917370388) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 7822320306140008218676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 127556637646952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 9002947946860493013028) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 131951999451166) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 1130494775062216712) (lf 4362575901) (lf 4362575901)) (node (lf 1843409) (lf 891809492369801224) (lf 1843409) (lf 1843409)) (node (lf 3211529) (lf 9076843033735778336848) (lf 3211529) (lf 3211529))) (node (node (lf 12416508041) (lf 123158993305676) (lf 12416508041) (lf 12416508041)) (node (lf 118210990497927) (lf 1130534357884059662) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044900) (lf 8707745985290935238668) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 138554572243056) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1130533258775068692) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8559964868217642598414) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 8855247897879028072492) (lf 11879702701) (lf 11879702701)) (node (lf 131956429430988) (lf 108863463579696) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107241) (lf 9076545764274534137878) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9298059838636526469184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1062977065811017832) (lf 1810587) (lf 1810587)) (node (lf 8121131065) (lf 1107994371796418608) (lf 8121131065) (lf 8121131065))) (node (node (lf 15033958558) (lf 11677581358) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 1130538755527983112) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 9076734907762302648328) (lf 1925315) (lf 1925315)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 8855301932278463594524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053954476615417994) (lf 108862054252566) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823949) (lf 936857583674327054) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112710479093893) (lf 878296495940796446) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 1080958476622889004) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 108864000450616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913395) (lf 8560226081394077073430) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851410) (lf 1135030262339436640) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 7822338331533634011208) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1108016360619688046) (lf 8389369933) (lf 8389369933)) (node (lf 974959) (lf 1044943978355294276) (lf 974959) (lf 974959))) (node (node (lf 12148056197) (lf 109963377180726) (lf 12148056197) (lf 12148056197)) (node (lf 12953575601) (lf 1044920335097200652) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 8559955859918876213260) (lf 16443580645) (lf 16443580645)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 7379481342685233922078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 108862658273316) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 9002839851673342902292) (lf 7584211023) (lf 7584211023))) (node (node (lf 783713206178758790) (lf 1080958479508570156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 8855392014166615818286) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 1044942876092203076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 134706483601589) (lf 8707691955289546227748) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302683) (lf 10469965852) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 1080980466855444564) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 891794099206782984) (lf 778327) (lf 778327)) (node (lf 8120967233) (lf 1071971073811923024) (lf 8120967233) (lf 8120967233))) (node (node (lf 15503646887) (lf 12885884992) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 1130500273023090702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 891809492638236684) (lf 16040927463) (lf 16040927463)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (node (lf 7010555477762724118670) (lf 8855355976573503766558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 9002947938064399990804) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946329107) (lf 954862087988478004) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508519) (lf 954862085102796852) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101239497) (lf 130855172530286) (lf 15101239497) (lf 15101239497)) (node (lf 113038991888536552793096246) (lf 7674638259462424887334) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551960965571011592206) (lf 98967589650476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 1130504670667014152) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 8560117987306438590472) (lf 827427) (lf 827427)) (node (lf 3178765) (lf 9076897090125446414440) (lf 3178765) (lf 3178765))) (node (node (lf 11879620745) (lf 15033172046) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 698140415546802196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 936857583540109324) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 7379481341585722294300) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1107970730417373204) (lf 15638012101) (lf 15638012101)) (node (lf 110016824881924623630630988) (lf 891802895702589454) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 16174686383) (lf 819749698234925100) (lf 16174686383) (lf 16174686383)) (node (lf 7718215763) (lf 1044931880975925296) (lf 7718215763) (lf 7718215763)) (node (lf 132507192074417) (lf 891813891355901974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838725143) (lf 112163273244748) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 1080969471202017344) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1130537662458789992) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 7674728341350577111096) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 11677925422) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 1130485979237498892) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 8781713103371979554824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 7822320292945868685340) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1044920335768289302) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 9076861011850404134926) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918820095354028164) (lf 86869472206878) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 819750794927980590) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 1044936279022436408) (lf 16443416787) (lf 16443416787)) (node (lf 16577880275) (lf 9076843001849941131286) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675913) (lf 138551552344184) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 9298113886230101524552) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 5460866824533992112136) (lf 16980386013) (lf 16980386013)) (node (lf 1024097) (lf 1107994373138595908) (lf 1024097) (lf 1024097))) (node (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 1071941932861472780) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 7231799293808627335180) (lf 15906676933) (lf 15906676933)) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026184060943) (lf 9297969747952281223198) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 1044925283906158628) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 8560172037099036901396) (lf 7449731119) (lf 7449731119))) (node (node (lf 95668115988614) (lf 810743601377476654) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025317) (lf 819754096281436212) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 1071964473856475204) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513980628) (lf 1044943976207810596) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478020865789331144716) (lf 100066161770526) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466523) (lf 698134917183275016) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 7674521149379438624776) (lf 778271) (lf 778271)) (node (lf 3219847) (lf 1071984267951456360) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 117661166649416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 108862054187022) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 891813890684813324) (lf 16577847527) (lf 16577847527)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 8855401012569777553438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 1062940781927301158) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 9076843000750429503508) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801187861) (lf 900819991971561526) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 7822284278442500816950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034138824) (lf 135253219041398) (lf 15034138824) (lf 15034138824)) (node (lf 135805928259766) (lf 1107994371125329958) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12819095703) (lf 112161729380396) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 138001997955080) (lf 12953559197) (lf 12953559197)) (node (lf 942115) (lf 8707745983091911983112) (lf 942115) (lf 942115)) (lf 3162383)) (node (node (lf 15637717129) (lf 123159530176596) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 1130494775867523092) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 1107994369380499468) (lf 132506789388489) (lf 132506789388489)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 7527082315773431414812) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 747682760361295894) (lf 14027399305) (lf 14027399305)) (node (lf 110016824881924623227781164) (lf 9002749776382260445198) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217805837) (lf 16912769148) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 7896107278036934131756) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309215443) (lf 1071953478740197424) (lf 16309215443) (lf 16309215443)) (node (lf 132507057660081) (lf 7674728322658879438870) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488019) (lf 1008922875703066708) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524816023607) (lf 9298113881832055013440) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 1130534364192292972) (lf 1663131) (lf 1663131)) (node (lf 8389566573) (lf 1044943977549987896) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 828747552983023628) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 5460875833932270125068) (lf 7047258181) (lf 7047258181)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 954848890963263516) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 1071941933532561430) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167116) (lf 9076473705580984451092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828892453707908) (lf 810742501865848876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864341) (lf 8855301942174068244526) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 1071957876786708536) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 891803996690628644) (lf 2007157) (lf 2007157))) (node (node (lf 153933104447496) (lf 105563585773596) (lf 153933104447496) (lf 153933104447496)) (node (lf 417835) (lf 8855392030659290234956) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 891789701160206344) (lf 14832803997) (lf 14832803997)) (node (lf 991297) (lf 9076734940747651481668) (lf 991297) (lf 991297))) (node (node (lf 10847144912193109418018) (lf 138550679928886) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 1107970729880502284) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 9076473701182937939980) (lf 15369543845) (lf 15369543845)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 9297978755151535980574) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 1107975678689460260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436268774) (lf 9076680871163843870740) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10134659219) (lf 900815587818102830) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 8855301945472603127860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 1107993270875504708) (lf 14430036119) (lf 14430036119)) (node (lf 9298262528114529304756) (lf 1107994370991112228) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663780156267462668) (lf 10603839518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 698140414741495816) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 1108016363505369198) (lf 3482023) (lf 3482023))) (node (node (lf 15637733541) (lf 138551887888456) (lf 15637733541) (lf 15637733541)) (node (lf 7822338331541218279556) (lf 1044920335231418382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 9002839847275296391180) (lf 16577781927) (lf 16577781927)) (lf 3375425))) (node (node (node (lf 4899020805) (lf 13690830883) (lf 4899020805) (lf 4899020805)) (node (lf 62125695688749) (lf 9298239963929923944478) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226540220488) (lf 1098969578946330662) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722695761) (lf 6125057705276382412822) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670533) (lf 1135007172595253302) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 100063611830326) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1062963871671484496) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 9076861025044543668262) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 1130531058946473992) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1044943974328762376) (lf 1990885) (lf 1990885)) (lf 3408153)) (node (node (lf 15637880969) (lf 123159664394326) (lf 15637880969) (lf 15637880969)) (node (lf 13490512069) (lf 1130504671472320532) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 9076842996352382992396) (lf 7449976939) (lf 7449976939)) (lf 3424597))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 1044936280432230536) (lf 15033368672) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912455614601) (lf 1044920335634071572) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 9002677718788222386190) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 1597518) (lf 1138699) (lf 1138699)) (node (lf 1369155862660497452) (lf 7379508371979579588652) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132506252353741) (lf 1130504673351368752) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161841) (lf 8560027923010472411158) (lf 7584161841) (lf 7584161841))) (node (node (lf 954862087049461892) (lf 105561169879104) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 1080963974181027894) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130537660848177232) (lf 1810643) (lf 1810643)) (node (lf 8121147449) (lf 1044943977013116976) (lf 8121147449) (lf 8121147449))) (node (node (lf 12886196380) (lf 105564793733166) (lf 12886196380) (lf 12886196380)) (node (lf 4362592311) (lf 1098963530357309448) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547)) (lf 3440925))) (node (node (node (lf 1597587) (lf 3260777) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 7896026204447548293148) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 882787994900324374) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 891813890819031054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049483) (lf 954852741669879836) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 9298077842039919706156) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1130538758212337712) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 1044943975268286486) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118209782210711) (lf 117655797940291) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120705081) (lf 1080969471739166784) (lf 8120705081) (lf 8120705081)) (node (lf 6241820749) (lf 1130538762238869612) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 9076734934150581715000) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12148121765) (lf 12080578612) (lf 12148121765) (lf 12148121765)) (node (lf 4362543153) (lf 138001997987852) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 7231790286609372577804) (lf 7852564517) (lf 7852564517)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1134992876326813724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 792723704772952100) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 7674638249566820237332) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961593105863866925062) (lf 94568939372588) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740181) (lf 9298059828740921819182) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 138001998446660) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 9002803831672416895012) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 237595) (lf 117658213859356) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 1080981565829988430) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 8707502788712033533960) (lf 794719) (lf 794719)) (node (lf 8389599297) (lf 9076861041537218084932) (lf 8389599297) (lf 8389599297))) (node (node (lf 11745419399) (lf 117660629778496) (lf 11745419399) (lf 11745419399)) (node (lf 46734412161093) (lf 747682759824424974) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 9002749775282748817420) (lf 7986864231) (lf 7986864231)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 11543273516) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 7822320294045380313118) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 1130511269750145062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 8560226080294565445652) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161436819) (lf 1135014320159031342) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 9298059832039456702516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255893) (lf 138004280164456) (lf 15101255893) (lf 15101255893)) (node (lf 8121147447) (lf 9076734923155465437220) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414155484147122316) (lf 10604183582) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 792718755695558664) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 7231952413996934955016) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 9003074071839315427408) (lf 3227913) (lf 3227913))) (node (node (lf 15637880999) (lf 131955086458956) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575462789314) (lf 1098963530759962638) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282160193960349040712) (lf 8781532961585907662860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 16912449656) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 1071941933398343700) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478765) (lf 6125057700878335901710) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 15033172035) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783085) (lf 810742498980167724) (lf 106114751783085) (lf 106114751783085)) (node (lf 131956429430984) (lf 138001998282800) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107217) (lf 6789194535126662774806) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080563219) (lf 918844288233209928) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 7822338327135587500096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 8781587024572645507120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15033958556) (lf 117659421818926) (lf 15033958556) (lf 15033958556)) (node (lf 516151) (lf 698136016963354636) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 8707908112678497615880) (lf 1925283) (lf 1925283)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 864776898415689756) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 138001998069782) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 1044943974731415566) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835717) (lf 810737553727979550) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 810743598491795502) (lf 16308953267) (lf 16308953267)) (node (lf 12544308434414017740820) (lf 138001998348344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896691) (lf 8707800033984021921814) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 131949449314371) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 8855355999663247949896) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 1130538762373087342) (lf 6241755165) (lf 6241755165)) (node (lf 1720439936224313406) (lf 1062958376864809028) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 15369412773) (lf 112162400469046) (lf 15369412773) (lf 15369412773)) (node (lf 12953559225) (lf 1130531059214909452) (lf 12953559225) (lf 12953559225)) (node (lf 15638241477) (lf 6051207673089068548108) (lf 15638241477) (lf 15638241477)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 7084360459103108497438) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 138001998184484) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856700463) (lf 9076626827968315326484) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 86871016292486) (lf 94568939716652) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916265447589) (lf 954858786567913518) (lf 103916265447589) (lf 103916265447589)) (node (lf 1540295949585891350) (lf 1130531062973005892) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139104664461525) (lf 891820489365291044) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269907) (lf 138548935098396) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 1135023662652391508) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 7674512142180183867400) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 1098992671576195152) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 138551351017536) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 828747553117241358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 7674638245168773726220) (lf 16577798375) (lf 16577798375)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651750) (lf 1080950779504345118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523156041) (lf 1130517866820010022) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211049) (lf 9076734914359372414996) (lf 7584211049) (lf 7584211049))) (node (node (lf 3557007381) (lf 1008905283517022260) (lf 3557007381) (lf 3557007381)) (node (lf 65424633159703) (lf 9298122882434240004148) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159665344712) (lf 138004682817646) (lf 123159665344712) (lf 123159665344712)) (node (lf 135805995245751) (lf 8707745999584586399782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613777399830) (lf 100067101294636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 882790748243132424) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 9076626821371245559816) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 9076870070726705397868) (lf 3195149) (lf 3195149))) (node (node (lf 15637815461) (lf 16107044942) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 1130485979774369812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404873) (lf 1044943974597197836) (lf 132506789404873) (lf 132506789404873)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 783712105122873372) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 1130538756333289492) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630630956) (lf 7674584203072756809742) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 1335416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 864785694508711980) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 1130531061630828592) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 7674674279463350894614) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838921751) (lf 1135019269370642508) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 105561169969216) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1108013062084804712) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 8560172056890246201400) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 138550143057966) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 738675560435449868) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 9003074032256896827400) (lf 1876069) (lf 1876069)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 7822338307344378200092) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1130531059885998102) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 7231799298206673846292) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 1134996726899245086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 7896026214343152943150) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916693) (lf 1130531062167699512) (lf 14295916693) (lf 14295916693)) (node (lf 16577880243) (lf 9076861016248450646038) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825393685) (lf 94568469331996) (lf 3825393685) (lf 3825393685)) (node (lf 499755) (lf 9298122893429356281928) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 5534653800828964536328) (lf 15101304989) (lf 15101304989)) (node (lf 1024065) (lf 8707800059272789360708) (lf 1024065) (lf 1024065))) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1130534357749841932) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 891795198986862604) (lf 15906676901) (lf 15906676901)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 7084369466302363254814) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1062939682415673380) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 8707745989688981749780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783713206178758790) (lf 819750800632234030) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 7527136372163099492404) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 1130534361507938372) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513980596) (lf 1062958374717325348) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164980977407000588) (lf 105563719991326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056371) (lf 698136016694919176) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 8559964864919107715080) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 1099005865715728488) (lf 3293443) (lf 3293443))) (node (node (lf 11879637157) (lf 123158724870216) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 138001998004238) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 963857189729648670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 1130533259983028262) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210993) (lf 9076861015148939018260) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626131) (lf 963877534855512118) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 7896071254737473241142) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034122440) (lf 138005219688566) (lf 15034122440) (lf 15034122440)) (node (lf 135805928128694) (lf 8707800042780114944038) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14966579351) (lf 11543363628) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 936833943771676680) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 9002893888271801679880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211535)) (node (node (lf 12416589961) (lf 131955623329876) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 792718756500865044) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 8560226075896518934540) (lf 16175145189) (lf 16175145189)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 7822230220953321111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 1130494776001740822) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091627) (lf 9076536752677232869390) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652997285959254020) (lf 16912449603) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174817457) (lf 8855337969871575646252) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 1130534360165761072) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 8560172038198548529174) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118208171532435) (lf 116559172272212) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639543) (lf 963875881427320896) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956932425629850) (lf 1099008061853302892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088509751603462204) (lf 1062958376059502648) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773132750418740527108) (lf 112162266251316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 1130504670935449612) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 6789041407241773760524) (lf 7047258149) (lf 7047258149)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3162487) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 9298113862040845713436) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 1130534358420930582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 891802896105242644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 810742495423397932) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9298023799943902789678) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 1130534360702631992) (lf 14295802005) (lf 14295802005)) (node (lf 68727597867093) (lf 7674593222366639472676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 153935386165268) (lf 109961632350236) (lf 153935386165268) (lf 153935386165268)) (node (lf 11584834534455200006170) (lf 9298239989218691383372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353229) (lf 7674476113383164837896) (lf 16980353229) (lf 16980353229)) (node (lf 925793) (lf 8707908145663846449220) (lf 925793) (lf 925793))) (node (node (lf 10847144907794593103878) (lf 109964048269376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 698139315632504846) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 6125057699778824273932) (lf 1892455) (lf 1892455)) (lf 3244337))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (node (lf 97318524510351) (lf 7527136360068471586846) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 792724804284579878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913796782) (lf 936857584076980244) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 864790092555223092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650839) (lf 1130538759554515012) (lf 16577650839) (lf 16577650839)) (node (lf 1135041811574325428) (lf 8560226089090658467876) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10537312397) (lf 116558836432926) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 1130485978969063432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 8707601867903835865096) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 1108019662040252532) (lf 3514795) (lf 3514795))) (node (node (lf 12416589991) (lf 13690847308) (lf 12416589991) (lf 12416589991)) (node (lf 8412634141899923931268) (lf 1130531059349127182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 9076626823570268815372) (lf 15503777959) (lf 15503777959)) (lf 3408193))) (node (node (node (lf 1188989884648439812) (lf 13691543628) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62126769446959) (lf 1134993975838441502) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078771784) (lf 1130537658029604902) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695729) (lf 6789140491931134230550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136348821) (lf 900827140743299136) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 954863184614424630) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 1130533262801600592) (lf 778323) (lf 778323)) (node (lf 8121147509) (lf 891813893100732464) (lf 8121147509) (lf 8121147509))) (node (node (lf 12953313437) (lf 131952938975276) (lf 12953313437) (lf 12953313437)) (node (lf 12684992669) (lf 1062934733338279944) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1062958372838277128) (lf 1876163) (lf 1876163)) (lf 3424537)) (node (node (lf 828759099600830600) (lf 131955757547606) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595147973) (lf 882790749048438804) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 9076861010750892507148) (lf 16040960235) (lf 16040960235)) (lf 3473749))))) (node (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 1044936280432214152) (lf 138553498501216) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15638012103) (lf 1130531059751780372) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 6051207674188580175886) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 14227767363) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667154990) (lf 7527082324569524437036) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 132506252353737) (lf 882802294390292528) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 9076536757075279380502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957683957892) (lf 107215269593152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 1135007169977974838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1107999867945271376) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 1062958375522631728) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15033680028) (lf 109962840309806) (lf 15033680028) (lf 15033680028)) (node (lf 4362592303) (lf 1130537656016338952) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 8781587002582412951560) (lf 1892515) (lf 1892515)) (lf 3473693))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 819740902141902876) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 882790749182656534) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 891820487888896014) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 107212853674012) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 1080958476085739564) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 882806692436803640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1085497268139327664) (lf 1098987170796830742) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 819742003734659206) (lf 1135024764781297750) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11511308769138242404404) (lf 9298239982621621616704) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 8389369941) (lf 1099009161364930670) (lf 8389369941) (lf 8389369941)) (node (lf 1139548160517701820) (lf 9076861034940148318264) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11611185285) (lf 138550545711156) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238779568176) (lf 936833944040112140) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 891794099475218444) (lf 6778560549) (lf 6778560549)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 7527046288075924013086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 828752501791981604) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 891813891221684244) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 107213927071788) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 8855355985369596788782) (lf 134702591025331) (lf 134702591025331)) (node (lf 1540295950055694418) (lf 936856485035114564) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 139104664576213) (lf 891813892295426084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 123155772080156) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 131949449314382) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 5534689829625983565832) (lf 6510338079) (lf 6510338079)) (node (lf 8121098337) (lf 1044949476047650896) (lf 8121098337) (lf 8121098337))) (node (node (lf 15503581351) (lf 123158187999296) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 1130494775464869902) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 6789149493632830849036) (lf 7449927719) (lf 7449927719)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 13087637548) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 8855337962174994251806) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 108862792491046) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 8707800032884510294036) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 14430150857) (lf 129755660902508) (lf 14430150857) (lf 14430150857)) (node (lf 66528440148023) (lf 8707908128071660404772) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 1130500272620437512) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 891813890416377864) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 9076861048134287851600) (lf 3293449) (lf 3293449))) (node (node (lf 15637733513) (lf 13691191372) (lf 15637733513) (lf 15637733513)) (node (lf 963880284776317062) (lf 1107970730014720014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196222757368004680) (lf 9002893890470824935436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 8855148809891132719132) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 1130534358286712852) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 6789140487533087719438) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 9297969755648862617644) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 936845489918836784) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 9076590800270807924758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691175955) (lf 1080973872671359048) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1071984265065775208) (lf 2056415) (lf 2056415)) (node (lf 8121032761) (lf 9076861030542101807152) (lf 8121032761) (lf 8121032761))) (node (node (lf 303139) (lf 123156980039726) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 698139315498287116) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 9003056017858387312648) (lf 1990851) (lf 1990851)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 9298023790048298139676) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 936833944711200790) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 1107994369514717198) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 900806791724818462) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308920467) (lf 7084369475098456277038) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509764628) (lf 936849887965347896) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662547) (lf 9076734915458884042774) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851398) (lf 1135039058432458864) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526453) (lf 1135017065582280776) (lf 12953526453) (lf 12953526453)) (node (lf 8389369885) (lf 1130538762775740532) (lf 8389369885) (lf 8389369885)) (node (lf 1024121) (lf 1071965576119566404) (lf 1024121) (lf 1024121))) (node (node (lf 15369281669) (lf 12214452278) (lf 15369281669) (lf 15369281669)) (node (lf 12953559217) (lf 1062934733606715404) (lf 12953559217) (lf 12953559217)) (node (lf 15638241445) (lf 6124994649384040972300) (lf 15638241445) (lf 15638241445)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 7379508364282998194206) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 936838892849070116) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 891820488291549204) (lf 7449960495) (lf 7449960495))) (node (node (lf 95667109314694) (lf 107213927415852) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447573) (lf 1080959576134516782) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540295950055694358) (lf 1062957274601717828) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 139104664461493) (lf 7674728330355460833316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 1135030259722158176) (lf 2056383) (lf 2056383)) (node (lf 778319) (lf 6051207670890045292552) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1107999870830952528) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 112163608428616) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 1130504671069667342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 9002803818478277361676) (lf 15638257863) (lf 15638257863)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 13087653934) (lf 13355835527) (lf 13355835527)) (node (lf 8781442908838841073806) (lf 8855392005370522796062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 1044926383417786406) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 8707908119275567382548) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704491029) (lf 98966986227764) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 1135006070466347060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034138836) (lf 134153707413620) (lf 15034138836) (lf 15034138836)) (node (lf 135805189939383) (lf 936857585284939814) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613777399822) (lf 105564659515436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 1130511267736879112) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 891820487486242824) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 9076897092324469669996) (lf 3244301) (lf 3244301))) (node (node (lf 12416491657) (lf 983118) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 738675560972320788) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 1062958373106712588) (lf 16175145191) (lf 16175145191)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 7084360458003596869660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 738675561106538518) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 8560027918612425900046) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 983107) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 9298023798844391161900) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 1062946279485440048) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 9076626829067826954262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30238650327059) (lf 13087211598) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136309) (lf 8855392024062220468288) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 9076680890955053170744) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 100067638165556) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 747682759690207244) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 9076861008551869251592) (lf 7315726437) (lf 7315726437)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 1080949679992717340) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1062934734277804054) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 891795199523733524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453707914) (lf 783720904101576748) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638464533) (lf 819750797746552878) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482325) (lf 1062950677531951160) (lf 16443482325) (lf 16443482325)) (node (lf 16309182643) (lf 9076870023447705403414) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825393673) (lf 98966515908636) (lf 3825393673) (lf 3825393673)) (node (lf 516147) (lf 9298239987019668127816) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 6124949611188743929864) (lf 14832804045) (lf 14832804045)) (node (lf 991345) (lf 8781587035567761784900) (lf 991345) (lf 991345))) (node (node (lf 30239724199943) (lf 131953610063926) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 1098963530625744908) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 7674521151578461880332) (lf 16443547845) (lf 16443547845)) (lf 3506479))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 8855256897381701435422) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1071946881670430756) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 8781532965983954173972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 900815587817930787) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 7822284277342989189172) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 1098986071620747332) (lf 14967038151) (lf 14967038151)) (node (lf 1135041812513849524) (lf 1071965573972082724) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164998020038606868) (lf 109961766567966) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 1130481580922486792) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 8707538817509052563464) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 1108013064970485864) (lf 3350935) (lf 3350935))) (node (node (lf 12416508069) (lf 131954818023496) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 936833944174329870) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 8560117989505461846028) (lf 16040911015) (lf 16040911015)) (lf 3473723))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 9298122870339612098590) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1071947981182058534) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 9076870022348193775636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 100066497855542) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 864791192066850870) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 1044949473161969744) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 8781587019075087368230) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12819095695) (lf 116559775957036) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 1130517864806744072) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 9076680864566774104072) (lf 1892581) (lf 1892581)) (lf 3244303)) (node (node (lf 15637881009) (lf 14228062292) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 1130500273425743892) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 9002947933666353479692) (lf 16175145161) (lf 16175145161)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 810733702887145500) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012041) (lf 792718756635082774) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873101) (lf 7674593210272011567118) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797112474035109892) (lf 774708756574732316) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1080969475564880044) (lf 9298059827641410191404) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309182611) (lf 1098975076504469552) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367919587504) (lf 8707745990788493377558) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145171) (lf 116561319755860) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 9298122889031309770816) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1130537662727225452) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 1071965575314260024) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773348923200854310916) (lf 116560312827956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 882790748511567884) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 5534689831825006821388) (lf 7315693637) (lf 7315693637)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 8855401011470265925660) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1130537656955863062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855504637150434525356) (lf 7674584206371291693076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 900814494413422636) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 7527172397661583638574) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 1130537659237564472) (lf 16443416725) (lf 16443416725)) (node (lf 68727597867061) (lf 6789194542823244169252) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153935386165256) (lf 112160655638556) (lf 153935386165256) (lf 153935386165256)) (node (lf 1564861) (lf 1135019264605880396) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 8559919828922833928200) (lf 14832738461) (lf 14832738461)) (node (lf 925761) (lf 9076843027138708570180) (lf 925761) (lf 925761))) (node (node (lf 10847144912192639614982) (lf 112163071557696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 698140415144149006) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 6789140486433576091660) (lf 7449944167) (lf 7449944167)) (lf 3309873))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 8855301933377975222302) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1130500274633703462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 1044943975134068756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 918841538044854318) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 9298023803242437673012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 114362498113616) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 8707800041680603316260) (lf 2023543) (lf 2023543))) (node (node (lf 12684861589) (lf 117658348077086) (lf 12684861589) (lf 12684861589)) (node (lf 1548349) (lf 738675560167014408) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 7674593206973476683784) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 8707908152260916215888) (lf 3383707) (lf 3383707))) (node (node (lf 11879637129) (lf 116561923440716) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 1062934733740933134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 891820487754678284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567))) (node (node (node (lf 13490004103) (lf 13690830915) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446957) (lf 6641611587432091074604) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078755400) (lf 1107976778201088038) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194641) (lf 7231862349700968775702) (lf 7584194641) (lf 7584194641))) (node (node (lf 810733704834072708) (lf 1080969474624847936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 9298113876334496874550) (lf 135802102669463) (lf 135802102669463)) (node (lf 679963) (lf 1071971070926241872) (lf 679963) (lf 679963)) (node (lf 66528440393833) (lf 8707691961886615994416) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15100797085) (lf 11543707692) (lf 15100797085) (lf 15100797085)) (node (lf 16980091053) (lf 1130533257969762312) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1071965572093034504) (lf 1876131) (lf 1876131)) (lf 3522841)) (node (node (lf 1044936280432230564) (lf 14362280022) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 110514274869385) (lf 108862054236180) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 5534689832924518449166) (lf 15906726091) (lf 15906726091)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p30833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a287ac68b0cb943ce3ec88429033212c40c8574a1e304cc74150ef909220f2876c089019d08ae023815d011608ac05850eb8322016c825c5c9209543a62fe863ea1cf0ff42fc50e5876a00c41e650e38d16172c32f50e185ce04b286fc68b1f85437635686f2a18b0eec86250cd8d5a433286dc68b0cbd436676e90d31da1435e3c1878ea07740ec3f150d58322172417681bea1a7173c868c3bd080e0fa2862c04f2189433636c84a309764332867c4a3097a43361e68ecea1972134409855ca1930e9414350c780fa04cc01480311c7e3b3c25e83bb0b5a431620983dea18707dc76150c1849e06f285fc24d01a942f60ae90bb808e02ea845d08b0f5d42e6005801b0b6e42de25d83dea16b002c00b90b3897a0402858d0a50e123b8a11bc23704560d72857c4dd0de942b62e9870921573f7c77150a982ba0632853c1371d0542960058017214712fc16a8104a1431c0c772509f8b2e179a84ec5890cc9426e12881bca133162436950979c2a05c4095509585661b62849c0751f81424635685b70b25423e2db84bb2061198e1dd8662a11b0bb483a508b8fb220a42f1508987de0fec2f3859b1d9d370e017802b1b85421e4078766861f176403483ea861b0c341a4830ea10b00fc82e5019831e4062841c6d30552191283ac19120e942060c882eb037e40dc2f4507f818641f63d48777907e1dda83dc4db07d541e6007800b024d41de0058128a0eb170c03081bea0e70ef41f242e580de0fa2170c2e506820b8251dc4d907c904be20785ad0bf104ae097801702551b7606d80fe8daf1b0c35f8a3a8c8b1b742bd86d68c8319142bc86408f6720e43d950718b7606ca837c30505fe07fa32ec5fd0cb941b604480b083a70e741cf81d281fb0eec2dd81b301ea03f401380a707c141ae1cd8306a0d3036c09450678fb220a20cfc18f006a089c0cf506581b60412831c6a720c317f4321505f8112032a82ec08901691be635686d88deb1bd42c186f8a0b7065482cc5db03a51f3642387cca0af090c125820f0165415604480b2a0a7053c0a480b2a0a3125c35c504f81120332826c197041e009a825c2eb037d1e7e3cf883b906e20ea824c2a506b9411e1a28357048141160278100a08706542eb85929de3016c77850418cc21d8281fd03f134e1af44cf503f8d7e1b044fc503d896240c23cdc07d0f3640ee42587628f7b20fc3de50398bca06f481bc661103d1ee642487b8a00b005c802503587ee2dca819c20d04d51fee42387faa0630eec20a804507bd40be2c987150d661472422c4130bf11d663ac8844a05b0ed41e5502b806a00f46d250298a16146c22e5027831e067a812c0650105408e135865ea043172c2fc501b8e2a406a80fc3b50b360fc41e5501d8ede1e7280dc6af0a39406615b859d0072068280bc6d10e4902ee06d8100816f02dc00680baa02b051c1c5811102d913ee0a3838f018205ba220c6cd0d8e164a21dc43b09f61102265c4cb100a1e42393c53d0e4d042638987250e4e1ab42d885928207040c0078108a027013c1ed475380121d4c3a850118c0610aa807c073201d1df6423877ca01f0ef427085d907d940362d683d8a01719c42df85e8a01316740cf4fd5877a3f52803c4d907d515a637585690bcd401600e80cca007062c29a8184a0030ab41ae4fff8a6e11827fec2a506113fde0b88ff701953fee02781049ff3136c1f64ff7803a04a27fac37b06fe06ca7f9c0db02591f4641b87d09fb70ef47ed4ff18776064c02880269fdf0ff47eb4833909220ca7f6cbe317c214727f5cfe310413fa62dd805107b93f9e40787e89fcb05c4093801d0195001e38380069fc7212c3cd4fe182e203427efc6ad0ded3f7615983309fb7136c20083e69fb3100c7ebc5cf1f993f5626d840107d53f4e06e835c9f8b036c02682d902091e8e0b88fc48eaf1d5c3d14095829e02527e8c42b0a393f3e1de83e69f9b0ef41f44fcb8baa3f262ee826c9f830ef47e04fc7834e009a3c9c01d02611e361cb83b281f703ec3c6475b8eb61e4a7e2c0cd003a049a7e1c5fd0cb53f062ee83e89f7f06540e94fbd81c2049a408c0db024d03ee42a881081ef03ec07b80269f7717647dcc3bd07d93ede1de85dd07d93ed60ca85dd03a53ece298848108b93ec61b883b29f5f1f943b7c83f0edd20b641f882c9f5b1ab43694fab8a663ea61bd8fa78e261c9a7d2c84b0fc5200e42a88028fe31e0c409475b8eb61fc2403c815100d20163ac88048f9f201c40a87ce9f470a441d94fa18fd2203c3d04f9f86e23e2a7cec7c7108e1e12003c0070002166c1e585e71f371f8c42588209f33052c0a780cc9f2f17f431e4f95841a09b27c9c5cd0bf13e462c185890cb5213e2bb85790cb51d763ae884e9f1f174c379427586220d4413a4f8d832e06641ae4f8b841a091a7c4c34304d93e1e03580cc8fbb1f743c1c84d0f053e160d2837704811f1642687c49f070efc1e0851c9f0312442654f7f80e60fa27bec20d06ee0d727bdc1450a5e055a7bcc9d10182255a3afc75f1006132a40bc2a305dd198e2db83de8cc321243d240d38cc2160433140d181a20054069474f8e9e205c2ba47b590721ed27bbc8550f191e5640a879490a721544294f7586ee090a3c4c575103e212440b475d8eba1e227b9c97f0136279a7b8c42708b5182630483570a39) (ReplayFast.packedGroup 6 0x3b8c2cc86ff0f4b19b42f14767877601cc1f585d51dc206442de81bf037a0b9c12c90968def43c46ad46798bb228ea324cd5b07d202141fa8ecf07763b441f78649097a013c1ef8577218e3dfa324cec9225e356a2b4c7dd074d13be2ed82fd1fbd098680d851d01c61282042d0c31d86356c1f48ed1010a131426c84db1dca3a0c02c81371d9209841e6856922bd0f36176915e84c30fa40428ed109b24282042d0c31d86356c130808500b6457a042c2611da2356c1f480851d060f3432484ef1dca170433c91491c7d19e603983e91fe60b9c17d8ebd032206fc3d787d91052179c84490fb09e119261f490a109df0214741915d04c10f3676880851d0601cc1de8d5b07d21d8c3b487671c2a212c3ec880f1d7a1f8c41487ad0322170c0df82e71fe604b471f800f005a0f3477291530bce42242ca85990b363b8c85b8ece879b01cc7f98e3f07d217648a28fdf07f63b8c7678599094a0f2e1da83cc810b3b441f48e151d7a170c0428ee5211a1ebc3ec88290796179c84485990b363b8c89a8ece87974584042ce151d7a356c1308ed1026638fc32480851d9e0fec8aa4085826638fc2ec83e90b8606441de8c51189e0ed42cd80310bce208440f884b10921f8c3a887a50796433c83a842d09de0b9c08785610abe1bdc00485890d6602147e846498bb20fa42e190b107f63b3c1da859b006219242f2881f10921e9483a870905ce42aa324c3e90b86064433c87e9101e206c3d681bd20ea0b9c37b90ad0d523b8432485748cf30fa43848ee305aa19e2858c3bd07d242c41f54e15a2c609821f6c66d0bc909866ad8ec904c2015402c805721ee3a0a130c3e91d920fb477287070b823b4487e82610bba175475e8ee10cda4202130ced100e60fb47728261077a356c1f5813907f638fc7678031224e456a1f6d0c31d86356c1f6805b00b2015c75e8e831c2a097c82c43ed9da217641308d5b07d204e409b8e3f1d0601cc8a280db07f604b476782e7060a0ed42cd80311d7a45640c885c321fe06fa130ced1077a430c7618d5b07d21da413087d900aa016c02c805710523af47418e150bba097c1f590591dca1704383908884c33b441de90c31d860fa43b487670fb2203c41487ad07da01cc1308ee50b821c1c82590891d7a17741f5426187d217648a2914d211216fc2e18ee104c23af2866c191037d0fb63b3880f0f5a1da43ec88291da20ef41f48e83229a3b7c75e80750bba0fb41f58ee50b82422276fc1910b86444a1f6c3ed1da119e61f490cd0b6219e476f422d8c0208b28b1d0c303ba3b0a8b0d1531dc9457e0ee8ebca2bb0bfc37a4fdd87463f72130c26120b142b685683e8a2b742f48accdc300f941660388195060a41622b4c5c3032206fc3d787d91052210c2b443ed8bb20ef41f6509b8322426a8abd0930619455625e84f087db01d41f651538e060fa28a8c3fb1f99453e2e190c0a29b1c3c1f4514b80de3ee2865c59b0b7e19c42f247f9a1961fe2861c27707d2178410090c31d0601c47688ff9877a17747fc5149805a01f2861c27707d217841008d5b00b23b4403a85dd1f9a0fbc1fd8ecf227a136477285c12186451e0189143904e44fe407876700f944f603a8fb6a24f0fa42e083fb1d9e0ed41f784bf224e3b8c3f486ff101e209c84450c38e064222833c76920ce1792852d0670ed13b762cb867d0bc90fa676e8ed10b9e0ef486183ef214a0fa46ad50a59dba3b442e783bd21860fbc7bf90a5227a0bb489f8ee4a2831ebc2ba87d910394436039910c896b12d428e50d98b9e429e1de91409eff3dfc74150a5a27a064402d913f1dca17240df87af0fb2210c86183ef1dba3b442e790a7077a43640398e83026638fc8528ee30d561bf48a186eaa28b0ef403984e107d5450e26283e4a27f3b7476885cf077a44fc861513d9dba3b442e783bd21860fbc89e8ebca14f3b4476e85cf21860fbc1de90a707d301a41f4514187de0fa2853cec91ab63b4486c8073214d44fe1f78a3aa27b01d41f4513b87460612415c84b10551dce4248772906b20fc41a46178446167c21b8616a2731ee41425137849a0a12878d0f11c7d44660c89118a26b12ec27850c58b5a4312899c171025144c60228082a25f04e471f50c5897a43123e9c8550fa60cf287ece83218f3b2409b8d5aa1873b7486c8ed121fa01bc70a80691ab601cc74180751d7a015400d90c3080e173c8638767101e1eb486085c914763b9287ec0691ab601cc87e50e78b9e439a896c71b154943060c890c0a2571ab437851298b5217f4345863ea24f43ec867512586f60b6a891c41f010543ce37590f30f5d448625f84f4a23f0104041511d86e2090288dc3bb07bd44660de82870f731ee43d25117868609aa88ac03f01051e4e3c980ca8ad715ac2b2911385d206fa881c3bb0096440a87dc4bd097e43ec7675111865e0612167c2d5097e1b62162c2cf058a0d72825c1912095185e2fd8616a21f0574059510d8b9e0ef4203907aa21705c406651098b0a161c013510782e2413a882c3bd0b52012c1fe910388ae0f7222ac455088e1472873c5ad21cd44060b8905ea1ff1e9c42587e3026e04e47418e3f01b6011c0ae90cf0201401e1de85cd080e401a87ed0a71d9109760ae8047016508b612e822d011e085a87dc5a31dc543e6358835ca1ef385409c8e3f02e2)) (q (ReplayFast.packedGroup 6 0x19c4228e8093a327447ed8e169fcb0e541d98341060d3f6e4e88fd504963f947ed50f78b460f2a7edc1fb21023a0475d8fdb1d8d3f960fc89d193a242447094ed9897a446a4e8d09102be092c4e88ed31d76211c76085c32012198440f8ff50bca3b342cc908f1db138762cc89d38d0617924e8d09102be3f5412581f51d02274442a8ebb1d8e0ba44e989ab02260c344ab85d3073a0c1c15686f093a3057c4e84e198d0617a2187c59b0ded057e0af830f1c1a019c4228e12861f3f540af8e0704960c3c70bd0811c250c3e7098e171fca01a41878fe90b86423c70e8e191c360bb437f866f0b32422c83a415f82be079c0af8067108a092c898900ca1e30cfc18850cf808a431e2d683dc82bf424475d909102be07ec763824b1faa42440af81f91d023f6e02e82e91d82093c34483a51fb5057e848824b1d763f54740815f03ea0174760824f216a06f4330881f201a423c76c88471da6166485bc7090bc542d62e18ed282bf092c848900d211e01147ea80831d8e3a04174900d218612f485a815f09da05fc85b8952a1873b1c09a8e3c82bf005c25e90b5020a057c15282dca16f044c4d950b1808a1e92742c2a701cd39f62e6912a9cf7159481645eb9d0a39f473f8e871cf6166c02f83e48bd317ac2b285e8a15b1304331509180d23f3a41fc707107d42060348840a0f70abc073507188520252828cc4b189a147213ac39b04e940ae1a88310a02310cc8164fd580ca40444209025007e003c094812d02ce0b9c70981f903ce370475d8ec1010e017c1278fd4a02340ac709902b049601948128045007e003c0969011008200a47698dc11d9a38f404384331f861f943b7809f01da266c19582a505b63b1c1b789bd064a2762815c0651f9d405e7cd8ff4a02740dc7fa50119f9e403676983f11d99402602f914e9fef170c0de4ff58b3617927f4c5d507d53f9670b83f11c213f6e14387b903713f56061907d03713f0e219901e9f6b166438685ea9dcb10b421984351d9a3b54771c5b307b93b8635c85929daf384c42ac4671dad21367c886f09097172c7e14849818a41f40de48479d821a1c76948458bba0faa420c5cf07d509867c18260907f170c84040fd832603f241cc04720f51bde2e186f687cb170c1f2483780d63f9240ec06b1fed1e8e03587a28c131c5c30443e787760f9a40ac057229d185e3358616901f016c860456b80c215aa406c3bb2121202e0c790088fff1c4c80b47df8b5a21120abc14502ad05a60a3816882df051c0b741a3831e068a0cec18f033906860c781a082b305140ac415b828a056a0a9c14502a505560a2815487930ed41e443cf876a0f3a0b6c14702d905ae0a3816a838306440e041b9832206e20dec191037906ee0c881ba8f2f1f7c3cb478b8fbe1e2a3bfc7df0efd1f6640a87fe8f831f643e047718fb21dc23b4c7d90ed11d5640787548fdf20e43f747c7908e1f1a3a6c84d0e991f5642a87d48fe720dc42047d7907e1fca3b6c84b0ed9002642480088aeb20742ba4501901a14023eac80b0a010cf63eb833c8e9b1f5419e40098e9a00223aac75500113b462ea9072861f0ef418742e5877a0b920e9c19503a53b260c990709d871c54828419f8b42067a75ec03920551c9e1df90108aa31c4c39344fb8aa213ea741c3bb202538fe0398fda989f064c7fa483d87764032414c0731fa9039e0a680e68d731c5435c4217832e085a215c3bf085505960a481648367064c0d943db87760f6a1f0c3bb07c11c9638987248e471c4c39147218e261c821f5c3bd07d50ac60cc82b089430f04250417b829605ea394c7130e510f761dd83dc87b30eec1ec47e98bb24512116c19704591ebe03a8fb487d30eec7f443e7889e0f72125c24b1da10f3609281c301a1092e1e68409077a0f34125806509b60f9a1efc065226106fe2e1819107be06fa125c3cd1d060fa403387af1d9204d471f911f079a10247684245848a0d0c12547af879a078c1f4475187fe3f321f4ce831d7a1d441e68ed107d2170c7ef8ee505da3b8c76190750f5e1f644148703079a313c1f485e30ce2428477047a580d2020a3a8ce831d7a01843f483ef1d7a3b241e68ed100d21d448448ee08ea30ba41f483cd1da23f7c77287070b86313c83a87af0fb220a43d245739042207c42588490ea220f400485730dd542ae0348fcca0f7057407f9039803a02c23f4c3cd1da20fa46278fdf1dca170481c90a11dc241ec75e86f70fd14286204909780d242262ea8fcca0f710240348fc0a0730fa41e68ed11fbe3b942e08409189e01a476483e51f823af27efc4091fa30ef426c830e9eff17f431d4ee383ea0f32767c167031538562d991029ab70acc0824c5182e2032a627c3cd07d216642cd8ee3211e3b3a51dc7d90f5d206e02090248fd307d476147e3808a1f7603180828ecf003406746f78322094433890388c931a142f243e58e0e412c1efd0370bcd0f366ad83e9010a0fbc1fa8ecf1da20eec1e6805500b6016475e8e830bba41ea1e6cd5b07d202141fa8ecf07763b441f790c31d86192437b84bd009e0f7c2bb85b71dc60f9426284d909b63b9474185c1079a1bfc35586eb108220dc3d5907522bd1bde3248d5b07d202141fa8ecf07763b441f790c31d861bdc26d807303ba0fac75e85bd0bb217547728ee10ece1ebc3ec8829226a) (ReplayFast.packedGroup 6 0xa94185516d8fc6365c0fb8f27228b04dc8a2516b8ac61232628c06b18a145a60b88eb4a2cf05c4035904ea2cb457473a51638b8e016c8b0c25900fa41040de5017a02e3ad28afc40305c945763f18d970266456e8868eb4a2b304cc75a51558fc6365c09b81331e4e0b4473a514f87fa0f72861c55b031926be08889aea02f04cc73a47e38fc63d64034840922291f8e80b90c31e4e078c77d87e31e1e453c75a806103f63da42e181ef1dd237f401a821f10161e6433090c11c66018c0de824d0ecf1d9c041514f9bfa430c79387e31e1e07bc0fd81e31dd23da477d859d043e170c8a9879d1fc61ef441090e11ece1a1c2f2828507de09447ac8f6d09b63b42870ce3f1eb1430e87090c3228b453c75a50c382161f8c78790c31bfa438418981f303ce3ba41228efb061a087c174896ca187438420f803f204a3ad48618f45218a04d473a50c3a1c207cc774803d0b4e079c77d90c3225e1e9c7f19027228a068410c8e75056620e27cdd02d1f361792870d0e10e1e3da2861d0c31ed216fc7b690a11eb143868708f692187107c8615153806a087c813514fa21a3d628a2c03b056e0682897c06105d24332870c7e31e1e44bc77d85c31eb201a420490fd228a178c40f866121c2018475a914d89b642428a2c59b0b323d148478f6ea1c3170c0de825121c144c6330881f0d0a178a280c7fb0a0144be03390171f823d62893c5771f99444e7f188210bc9443e3f587570341440e2cd8f44a1ff079479350fd8ce2438287dc15d030d3eee2278f669dbf018c88a4e3d8086020a70bc10d00111f8e3f18e169c27068477447e383ea3c9c3f18e131cea07e40f58f691dd2170c80c859d1f751f8e3f18e3300be384c73a8e3d1ece07d479390fb1e8a00ec0f58ee90b4e0adc0d087990cc207e47b485c31dbe06f475a8f5904b220a42ea8f6ca1f743ec0f58ee8a1f7384c73a83ef03ea3c9c8478f6f05761f8c719805f007216940d087990cc243ec0fc8f68a1f744c476f80651d6943868448f6ca1873d640348fd69c7b0fbc0fc8f6907e23d648588f449c273d640348409223d356e8628f448fc7018c0fc81f51ed23c9c3f18f4521f6356c1f88f671eb2447c73a8e3f026a3ad26add0fb0fc63d140f58ee903f23da47098dfd006a167487081f51e4e077c8618d5b1c7a01047b386671cea40643d08fe7205a10b424450fb8102430a3f1c4150fc543862e18e16a187018c041901788123d627ddcfe310423b4e38785e69c7b3bec2e18f27104a3fd47b388211fc6406471e8e749d8f00740824e3d8082018c7ac84050105384e01f8ec71ece384c0ef81eb1df63ba42e18ed31e8a0fc471e4ed380c63d641ff80829d8f018c01f841b010538f601e859d0bca20847d28fe3205a409c21682192109385e0ef8efa9c27018c33786871eda3c3c708c26321d9356e01f8dfd0d062092626c03d079606842518d5a93a3170c4e8446587de0fec2008f451ece19bc7fa42b58ec61d847f186610342409c0de90cd06ca0ad410583890e9a1f2c177445f88be141c232485584ce211e2eb8fbe904b405c7e146b5873a0c2a25cc49f0d6a039a25ac4b909691f46251815f8566040a06bc0d71c2e384a06bc0d703ce057a193c3950765057e06b81e302be3b4c626840901ae019c1f7824b21f621542eb81df1d82211c7dd85e910423e947e18dc1007e0fbc2f488211f4a208c3de8ec70b3643f419382e721863efa193c3ef0bd220847d28fc31b8220943e888230fae438471e815d02060404159801d064e443c1d18e10a1fb0fbc25184eb079211bc50250e187de17a441287d110423e942cd803b21c20f2a87dc15f08123b4c7dd89eea1c30e940788326a18709348644e119c22063285ac2ad1d853ede10a859290ab3edc42a501384a61952801c4c107c13f56129898a9f771c3c76346058c0a022c10b4faf86e60dbc36e4ed38812107c769484d8ba62132766c59f010e00dc11180a11f5e40b275dc18520060592740c431203d31362048c4c9c3714cc3904e0f80ca41a2706c5d51f710bde17b812c8bd7018476f40d782be107c0af80d70bd5313620a8ecc81af057c2048e1302be035c2048ebb07de092c2e188471d82402420a86611d9a207c7fa49d1a0121a1c80940d782be035c2f5c4091da508de0ae810281af035c0fa815f07de08dc7068e0f00c20ba470d85990b36274211bc0d702be092c11b84091d7508de0fa8415046e102476342378b8601741f78edf0cc2207c20490c281af057c06b84091c25035e0af80d71d0207d403f83ef07fe3eec2f540d783ea057c03f808107de035c70b8fd51da63aec85a8ec700be092c11b812d05ce4384866423780be092c00e814d01c2036c87090cd05ce04ac3878c4d1d9a38f42cd803b0bce20840b98fa5046e40b421680b4a1c3198440f90c39d9a1a0c7fa4fd5882a057a772c53108b5386e38781be81af057c03f824b1c2e3b4c20a8dc11d76064406b83b51d99035e043805f216a3b3401b80d69c33209c70c4e178812057a06bcfc30fc2198400490cd01ae4382708c55b085a11fa4e8ce11211e386a0afc9d103ce092c7ea815f13a2385c033884503c6077c7724fdb8b321c342f34ee59da6211c76390c3008244546e08ee51fb620844118fa50fae11fc2ad84ed097a3b347e1c0371f853f6e38785e89c2f))) (q (q (ReplayFast.packedGroup 6 0x7b410c90271dd1274e73a915d1ed243f478781631df6170c3f18d97005a38cc02b90e100fa421c4138f5921fe3d9c4e9859d03d23ba241cc5bb1071440e26d8fb8a1ff000c3f190ff1b2d43863f18d9721c2000a87fc5d51052456287ec1631df61f8c6cb802d1c66015c00190090f5a421c03e90e182660fdc75a8f671eb21754414507d8d2204ba833c7ad07de44fa0b1c1631ed243fc0b191451ed131362d38c4c9a4b0d74246c6b10561058e00185d71eb201d411587e31b2e419c7a280310006175c7ac8075214e166c719805700fa1d8c7d2902d085a0f2c2518fe31a4a348c7b384331bfa3ee424682d709b63ad4099907d02c639d283ec7e31b2e04cc09b8e751e4e040c0eb82b31c25419e00185d71eb201d48a85013a1fa1a1c1fc8f669db30fec76c4f6d8d0a3fd2393c59d22a5135e2dd805107c11236046872688cb1ef4142444b8b3a135a221ceb50fc604dc6cb43ed81a6000a0e9c5890af21b62001c3ed08963ad422180031bfa3db40e98f690b7e1f8c6cb8827210e19b4719806b20261f8c6cb80031bfa110c41390870cda38cc40f8f6d03a63da42328ee91ab612347874d5b8b3a16fc338911322a50fb67b6844303a63da42328ee90b3a16fc1f6466d8056015c03e44659eda074c7b4866d1ab6421c41384431eda074c7b485bf1fea11942f24d5b88963ad422180031bfa3db40e98f690b7e1f8c6cb8d5b00aa404e02d8efb1eb2404c7b3866f104a3d1480bc4db07f62112809c5dd1051356e22187e31b2e000c6ad4fe1805601f2246c44b1d6a3db40e98f690b7e19843d18fe105ce097c8668efa8897110c3f18d97000637f4015805900fa112c77487e31b2e016422180031bfa3db40e98f690b7e1d8c8438fa5104e12347b384ed1f8611967ac85950b323d147b7805108ca12ec88d448da10e209c2258ee92026199c246501388863db40e98f690b7e17947fa85950b323d147b7840d097620e6028911a891b1d8c7d2856303a63da42468839081a440a41cc4430fc6365c0018dfd0056122c246842d081a40b47a244ed805616fc33784d7a0ce01f2225c1d31ed216743f18d9700b2110c0018dfd00563db42df883900f9110e22584431d69112e0e98f690fc6365c1fb90e11ecd110e1f781d31ed21f8c6cb83f71ece3d641fa8f451a4a348c0998e75097a158c74184ed0886112c16b444f801a10aa16bc4d709a21472001c1d31ed21f8c6cb800307de0fdc1fa8f671eb23d14025844f07ce0f6c2bb84bd1052405a07ec42d2059000e0e98f6901fa3ba42ce8f6d0b7e0b5c0018839a10e209c1f642d78fc6365c02a805900ae3ad48838e328007000c164c7e300fa365a115c4011f9903f600187e31b2e08ac719805700fa08ac7198f591eda074c7b485bf0ec2421c07e8833104e3c3c3388ff50bca3d142b3859520260f9c2338f66845708ac73a8f5900de413c3f18d97026645a2115c7e31b2e01247ac83bd032608ac719806f0112009c06d8eb500b2000c03e87610cc2074c7b480cf049a3fdc09b8efb03ae3c9a115c04900060b241158f0e85931f8c6cb80571eda074c7b485bf0ce2094c03e8765210e1ef441382851fea179410c8f450b323b2416c8f6e84573494691823302ba08ac41c82d7059245541ae8eb5075605cc0c240fd8fc6365c02b81d31ed23db43b0866103aa3bec06ec2591fed000e7ac81d31ed23db43f18d97000200a4001802f006200b47748f451cea16ec1f38f670cde037407e8e3322ca075477d8259018a41f47fb51659eda074c7b48f670cde1a84117c3fb13ad03f62dd83e7011201bc07e82330d4227b207ec0fd016103767ac87e31b2e00c47a2802f1dd216ec1f38f671eda119c719808900de033c12691650fc6365c0168e7500623d140178ee91eb216ec1f38f671eda119c719808900de3fc406e80cf209e0e7c0e98f690cde00a42df8d251a4617942cc8f6f09820b6432281b306fe08bc1ae51658fc6365c0188f450002074c7b4881f0cc23fdc77d85dd22a10f9e1fc83e6a2b70b4407f4fef8b7610341f341d383a63d626adc07d005637f23b5c04f21590f9e02583e683a71f8c6cb81d300b2456a0e9d1650ed6457c7b3806f0fc6365c6ad81d300623fbc7a24d5b8fc6365c1f98d5a83a745b47878f6d0ed6457c7b3806f077a1f8c6cb807d0ec61d843b28fa50cc21ef484d8efb032a46146fe8089008e074c01380db1d6946167eb83fd1e8a45c40ed8ee883a7042c7b6916d1e1e426c77d81950ed601bc2e783bd0112011c8c28fbf004e0aac0f2830b03a6035284dc5c721354616023916d1e1e3db43b5915f1ece19dc126828504320574836476ba2da3c3c7b687e31b2e38cc8a28f270ed619848bf81e51df5460e3eb8764a30313147dc476ba28a3c9c8c187e31b2e45b478780570ec21dac3cc807d230a37f404391811cea45768ae8f58a30346146fe83ef0fc6365c8c38f4507e63d9c2b184f5097e3dbc2d191532301461e8c185ad009e07c41ee8ee9085a087c0505185a3063d648ae8e7503e23ba46ad8f5922ba39d42d381a1204e0acc10c8838a3071f8c6cb802f230307c4774517f8b8e203a8b9c2b922e545163f191451b2d45f609b8eb4a2f701cc7eb5179885a45de2d3902ca2bf173c8af51618b8e00ac8b0517582723c9a8b9c5a5034145c62d39010a2df) (ReplayFast.packedGroup 6 0x9a87ec1cb040109ce16c8272a1ef084c13850e987760efc22d443d8a4210f2870c6290c3a164a367c6c90d9e164a864c5830aee1b62856c62f08c542062db876b2236404e05581649edf1a348744f6987e6359a7b3c5ff08553d661c087249e8b1244255433b8a820cea139c5b9036509be139834b04dd3d0e317845a9e4f1afc3608b3290a314cc7d347d9893a039a3e4c3751f4d1f0e04d82288a571fa4422830882b70dac0ad86c30f162144295456b8b6215ac31f47b785f601c4408425b84b61e543db44ff85821f0c3e487d30fb213fc255452b8c2214ac38e433b87023e9a15fc33b04360afa21ec42508793c3e0cd82009df718b431085929c670dfc7194ee98b66446a75ac51308c139d629987248873109421c4e338a661d6a70cc78b1001384e35e86bf15c51d6e3188fa688d31d6c2344e1187220e4c5254dfd8ba61bc26cbc5d920e534860768156989b0d2c1214b39896614720adc3650a4a026c079815a954f1fbc3c34807900e215a51bc42b0a39274e3c1877a8fc7013c771440b838609aa1f6caa71672026c51b43cd80e63f3a164c5a722a508762059080813f16ac2d68f428007000c04f821d08863d6214fc0db1fe1087610e8f5884af1e6c8a9421d880e027c00187e31b2e087402a805900b63ad477d8f590bae099c3d783cd1f7108767ac821d1cea000c2ea809f00de1f8c6cb82571f7108767ac80030baa027c03790a70fc6365c626821d1bfa00ac14f908705910a7e7b4829f1e8a166c7ac8c4d0006175404f806f214e209c1f6429f8fc6365c7ac8c4d043a37f40158f690006175404f806f214e110c1fc8f6700fa421c70c421d8006027c2218e11043a3ba40268193077a027c0378089004e036c75a80031ed2175485387e31b2e00c42cd829f210e209c4e94c4d9ed231343878f26989b0874774804d1ed23d6400185d5013e01bc85387e31b2e075c0f482d11df63c3c2e18d21103e208c41386610f7a421c86682e706620e8c34282c900623132690cf69043a3ba40eb8efb0b8607a47878f590006175404f806f214e1f8c6cb8d21210e384c8098f45006201f2709cf690006175404f806f214e110c7fa8e1187f63d12690cf69043a3ba40eb8efb0b8607a478782d1009a3d6400185d5013e01bc85387ad0f7e4334173833107461a147fa8c4d9e8a3b2410c828893a73da400185d5013e01bc85383ed8bce17a42e186671df6099c1f6479382e201ac3c9421d843a3d623dac59d005e1d8c3b08fe30cc2202c0d08ff706ca082c19e4389805e1e6c393421d8336027c00187e300de08746fe80891c22080413380ce853f1f8c6cb822580b201f210ecf690006175404f806f214e1f8c6cb802f0336087413b8727040e08043d08855210e0bec03e80591d69087600185d5013e01bc85387e31b2e00bc787821d0f42421c1128f2703ba3bec131c05b00f9089604f806f000617547dc87e31b2e04dc26d8eb4843b000c04f8f0f0baa01bc853821d1df60774793809f000601bc42a85d51f721f8c6cb83cd22f908767b487e31b2e00bc405821d044a08642ce81a10006027c7878263033602f43238d21036a170c101833d0cc2207c2f2866707620a7a19ec5c300b63fdc86682a30712096c3da833c8dbb170c2ce86870bc9110e037908884af136c8ac4163894a43da04fc09f215a1f8c6cb8e3300ae095c7a2803100fa1d8433081631df6110c86090cd1e1e0b9c36e8f690b36274c1d8833093a7027c85687e31b2e38cc02b82571e8a00c403e87631fc6274c15982d11c251b760b18efb0fc6365c7198057215a095c7a2803100fa1d84330844321823c3c0fb809e8887027c85687e31b2e38cc02b82571e8a00c403e87631fc63e944e981631df615942e183cb1ed2128c0f88ee903420acc08181f71e1e454c0ae8dfc813f42b43f18d971c66015c12b8f45006201f43b086610ec63f8c0b18efb0006027c22182e7219a06e42b285c3049a093c36e44438886274c06d8f590fa301cc26d812c8887110c79346dd9e1e3da434990e08ad7162436c409f9e4e15ac85687e31b2e38cc02b82571e8a00c403e87650f7a1d8c3b689d3000605440ae81831bfa021c04f842d08663d9c245869521923c3a2b5d0ad0fc6365c719805704ae3d14018807d0ec63f8c7d289d30ad6013477485a707961f440d0456ba15a1f8c6cb8e3300ae095c7a2803100fa1d8c7f18fa513a615ac09b8eb501b602ec62684a31dd20f2c16c85a31edd15ae85687e31b2e38cc02b82571e8a00c403e87610cc21d8c7d289d302c63bec08186dd09463ad42b583caa15b1f8c6cb82571e8a0fd47b483f31ece000c34883ef22d53eee04381b91d07030c3d8c1170ea5095e4e981631df61f8c6cb8e3300ae34848568dfd218a12f47b490fd1dd200bc12a807d07de0fdc7dd8e8284ab167401785c300ae1d8c3b08fe30cc2202c0d088151fee4334151836504aa095c3e987b1045143f64e9804f0b763b647ac50ada1fa3da44e9804f21fe42b47b7859902c63bec2e187e31b2e38cc043802b00ae000c25e911b07b615dc2bc85bb085a3ba488387630f4e01f40de880f07ee09347878f6722271a5432f51078fc6365c015876d1fc6027c0d0815102bd43fe1fd8f58a1fb43144e9ce750fc6365c4e99174a193199c0b18efb1c66093c86450e1853e)) (q (ReplayFast.packedGroup 6 0x91c53f83ef0c1e0266014814912e624d4432843511560264027800901d6300a307c00500ae028421a860e94ff16848a987a1210e1e743b7822304ae19b400280a1086a22ac5eb8cdf07fa110a15dc12f017e10447ec82ba8fbf2f4c53f8c6685771a4415d85cb0a160d1439485a122a61e847f3822300520d5c1238cef0a36142c3ef8463198610dc1e78aa30d7a2a9215dc5a122a61e743b785cb044600a42d582bb0142001412b83ef0d521a442fc46a984460d141ab82470a36142c2308972857710d415d86a9081e0ff466f46a9885a12ec41e460f97ae110c66f42bb886e16ac2e588ab0d2217e42018cc2825f02fc1118411068a0d5c123851b029a142c0a786a9025e3fc402685af035607c423182bb0c1e10dc653813917f9183e1a2850b1f4e183a45ec14901da2842307c14914222a1c0768a87069a0d4c5fc8aa30daa0c5c356830915210aee285851b08c60d140a485170e52130c15d8a8714222a9455086c301e6304215dc4371156329c66b8bfd0d220aec545860f151d04be1118029068a0d5c123850b1886016c45e872918b2305c2e5851b0a1641f4348912d025e118a83ec51b0a16118489648bd844616ac60b88bd0b961a4409785f918920fbc2cf8ecda05a311e81d807c982f172c21b8435189241f41254a89894a2a82354c1db0d512a060a7814b14ff099c06a4a47886e3b3245ec34506ae091c28d850b08c2092c41ac43512e520be4178fe720591ee625282bd151118567f187ba8b8b10dc4b940bf86ae0d3405f8f9904e10a0e17d9078831305340a581390266311c60b82fb024d02fe208834506ae091c41a88df017e19ac0c4828316be17143dc8c428b8b20d40c4828316be0d141ab8247082202fc46f85c51f7e1854354c1e5188e04dc60b910d189518560148b5f0b8a081c62982fb182e016430a807d07ea04cc624804f17dd18562df85970cd6146c288850b0a2e1d9484387bd104e23942f28bc307de0b9482845c58bba312a141c283068a0d5c1238411106a02fc2fd88df0cd616840cf879d105a1ef430a873505110a0e0c4834506ae091c2088835017e237c28585110a36145c3048029172a2d4c2d090270f3219841418b9700b6426a141c5fb0cd62e542d08029204e3f8c4108799031e0044009834506a60a0c5d585d103ca2e6c45e8b9f076a17143a786a90b2616ac2fa8bb705ba0ae454545c58b8a2eec8038ba2917b2e6c5ca818f0022004c1a28353009e16b45c782db0b260adc35488bd14fe19443a742838b7e17941fa8b9f1746013c80b8b8f02662e420c4c34506ae091c2088835017e237c0c48b950b4219ac01481490296409c3ce87bd11522e34129913b05050626285851b08220114231834506ae091c41a80bf0cd6237c0a7814b0312067c3ce882d0f7a185c47280cb17a123961298284831301140a7814b189210dc540825301962f0a05fc8df18ae16845d980290a36142c0cf879d0f421dbc7f388e5008a013c5c08c0d0312118467f8435017d06260a68149029604e40998cbb1876158c093832d031102fe28d85110a16145c0a7814b1502291c05080bf22a303547f648e5976600a428d81490a16052c2318cd3086e2a045088a47205a0f3c4728b81008203bc60648e58a361444285851707e60fd40508ceb19fe343c05f915f1fd920d61a28357048e146c0a6850b029e3fc4231883519a62ecc21b822312e520d6285851b029e05347f8846308220d141ab82470cd60134021814f029a3fc401481ab106a088c4728b6d17fa454463187b984a2171c02d82850f7206f28a8c14f029a3fc40eb8139194d23961118149086e167c30b8a8114222a1c41782511fce40b41e780f317e22d640ed83f5180920d633585fb009a010c5a98b8f106a45445cb4835829e052c12885c700b606f43d488350caa03545c68467174604cc5d38e3f1721237e46f9155175d237e10f822318a922e645c8253049e31da45cc51b0a22142c28b8bc504a23fb2454c14f02960352208c34506ae091c28d814d0a16053c4548c971732237c20884630776009c0ca858722ca322a208cc45044e05340a788b9086a10dc6478c870776009c0ca857f08220f7246fcb99192e146c0a6850b029e064c7f8802708c6321c21b8880918b318c1278bd0915345741a28357048e45640a6814f115208841118b950326231401348c78bee1082462c223029e05341108b951fe2142c28d8463172e0d5c1a68f9904d62e34462824f0c22237a462cb9706ae0d141a6850b04d62e341278fa711c92306820807c91530d141ab824722b245748ba850b0a36118c7cc88a8917305340a788c11186009a455c8ab086a10c45cf48ab974e10dc66348a986ae05341a6814f029609ac45c88ab004e2314454917d118122ae0a588c7118622ac8bec0c117a210dc5c65175868a0d5c123814d029e0eec4318026a2db197c8b4cf9904d545760a6814f175e4574013819318aa087c1a28357048e218a208c40f082208028b2cfcd07fe0ff4100515d877a339a8acc14d029e065401383bd19ce0ef45d1822310cd22e60a6814f117222dc013515584422e528a8c043009a2d4c5c7813903ae2e6a0b5c11302d51ffe29c837b0ffd451604d8158954f187c3158592887b11bc290809b02b22a9c21e513f8e2e180c28e51078a46348287fc11d0246) (ReplayFast.packedGroup 6 0x291c15b802917322d94003807d14fe014c6414a478b36167464380511889014e3b18fe31f4a00a45448ca3148e2a3c6438053009a2fd40b18c9f0d5a0b4c36c4053805205246228a8b00a52a3e0148051009e31145fa81a105660af437c8c9e948f3f8c7d2802909460f2c6438051188a291c0d04a89a10e209c2e087030bcd29fe84388270ec63f8c7d28a7f190e166c7e18c8f1da616fc64d82bb191529fe028804f188a40645fa4007829a052c02d80591916317460f85dd202e20a426d8131060a321c64782fb194610cc64185c1000d0ade41a802901d6324c04c814b0b2a16cc2da85b1190e311464f8a7f16ca014c1fa8a8909460f2c3f587690eae45cc641807d00b6016415b4a8b82be0682544c1490296081c888810294ff327c6228c87068a142c1a9851700822fd426182e3094a0af44cf4835883a20d2508c56309e924462d9840d11bf11341ee483581d6324c5cc809906ae05341a2814f191e237c0138193032a15fc2c68241188a317401a859d0b8620d44888a110bca20847f181a1148e3ba41fd8c8a948f12f425d8bf5057a327a508c193188a15fc1a2835307de0fdc88d8b65191612f425d8fdf17ea0b8c64f8ca3057a1bfc477491181d6324c3418c8e906b323c5cc851b0a16321c22e83f1104a199c31f40eb829a053c0758835004e237e1de8c8a906b03ac3db80990b520d5c1a2850b0326163412088350d2e106431e88bd85121c9241ac34506ae064c120858d032a03ac04c85a91732146c1a6850b191e20d4643845d086618fc3458c9b04da23743298910906b064c622834506a643142098bf5223612ec64f82e3057a21c23dbc14d029e44222d0c5810c850ade60f87b718b903ae07585a1190e00a404c8b99056e01040268b65188a20d43dcc7b9191d20d61f9917119161fac8868769044a307a2cfc1a70c7d0ade5fa82b70086167c5b247b98b521a5c20c85f8856f168404c85a900a6107c2fc85a100a6321c04c8b990d2e323c8148433188a2fd41a2835303f6320c16d82b71339171634585f88823104c1a2850b0d2e113414487250c8103ae2e78c8a8133104404c8c97173203ac6438051188a089c0278bf5008a2d94014819f0f3a1e843b790870b42324c2e28c8f086a0fdc050800500f917165b285c51916068e41481a28b8b2d940a6814b026643f40938c1e8b43013c0228b6517ea167e645910d034704cc60f40eb81322e6464b841101d6089c622804d17ea010c5b2814d029604cc60f812909b6322a075c50b0a360f0c23180991732325c21b8411068a0d5c12380eb008601345b28bf503460f3e09c8c828347068c5fa82d3117a2a1a0d1cbf50786142c28b8c9f09862a22075c50b0a360f0c23180991732325c21b859f082200a41a28357048e31140758053079e068c16a8729225a327a1e7cc45086e167c0cf87a1040e3f9c81683ef1fae322a0d1c4370b3e052408184a3079e1fac3ab819e81d731140a48a11005201045fa80ed0292068c3d08fe701d60f3a04cc09919ce02641a28357048e10442e28ccf0b422df402188df0a16146c2318baf0f7242242028973086633ea3dcc099082216845be804318aa237c2e28ccf175e3464164879d0f7a1ee4685867111ca3e645ef47b9813210442d08b7d008631542e28ccf175e00a486c82c90f423f9c8b88649883a33ea2d0cf99013210442e28ccf00522ebc3dc8c55009a168468583f50b362f7c33687630ec2421c7d28661104e3f0c8048cfb18e619242e08d2319ce136420088448b43168460447b9906a342c3dc8ce6906b0b243d0908707ea19b403e8d5b17be016c68c88a904ce31ca3dcc2c90f423f9c84390d90cda45c45ef915f19f51716022804f16fa30240998c37029a052c09484db19cd16860998c37221a339a075c0ef142102fe04380a081330d141ab8247082202fc04c80eb0446146c28585a10b8a118441a8b748b8b02641a28357048e104405f85a101d61ee47cc8b55148e0fbc2e247b9868a0d5c1238411017e02642d08b6d081a17168448b708b4303ac28d850b008a118c2d0841d8292052c20e45a1808a088c4558972883b158c0c340eb8052146c1a2850b06a62d4c02280430082118c5cf88df172a03ac5d585a1083a22ac0fd8aa317360b6c1918a86883b172c20e8691051116865c78b95173e0d1428583530a2e2edc17184c30f710a262d585f881d7202c3d08fe71d022e9c20d90891745026605f841101322e8c2ea82891756168411580ea8b4319f42ea8029029a053c7f882bb173e0fd42cb8ba71d023e9441085e50b823ee426c8bba851302fc04c8ba30baa4342075c099174e1a0420880290292052c46f8b950b4203ac3ce87bd22760a22075c8df204e2e5204cc0bf08220d141ab824701d6171404c46a99f322f6a2e2c0290576088c671867d0d521e9c3dd8285049a17140278bff11522f4c8048c67026604e42eb8fbf18560bec65545c58a36142c23185c519851aa62cb851b029a14442858517029e3e947f1819f20a23fc4661860f886e0fd481642bb8baa08aa04cc0eb044610441a28357048e146c28584610d5210d44558cf700a219f4125818f0e4e1e643ce87bd050a09344548bd700ae0262097c3ef07ee110c67140eb817e104409782bb0a36142c23085a122a61e743b78799031e088c014834506ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2642088697000e146c1ab834d1f663e64138879d04fb09fc13e896f04f6272213ec27904fa25f213fc96904fe26423cec00706ae0d3413880990d2e0d143ce88b903ca0eca3cec98f0e8f26443a389928833026434b83450a16190420c872484ff09fc4c244198832026434b85a90c7e160414444118d2e16a4226863f0b021042117d01d0141063e117818e8edf0d1428588bc84af00bc0158b94845f106404c868d0b5240820c7c099045e20d402e800717562de4665802b031e314c16485a70f42421c3b782570cda016c5ed8a8118dd1dbe1f7908919c5063e5bc868d0b6a063c3ce85bd0baa175c7788c6f00fa1d847cc876e8f3b17f4346865a84e70134139476f8cc2203c5ed422f80ba08bc15d8ce2845f02641a283570482076c34685fd0b960d5c1a6916c831f0fbc84483ef2042338a02ec09906ae05341a2814f045e01740c7876f1fe2090441a476f87de42245b883f510a9063e04c805d0bfa08bc1f7800706ae05341a283530a2e053c54783bb0b663fc4120818f16a62d7c10f80350e4e1e745b8876f0baa110c7f48b5509b202fc431842d0b260f6432186c70d71063e1a28357029e05341178a8f1fe2090402e83ef000e052c1fb8ba71b86092c66f818f043e1c9c2218fe90f322f5c26d8865129e021c02b8e17185d0176117814d029e01743f18ff1151f2a3c1fa83f7198d2a3e5ba83f116d91f8e02e822f07de001c3f18b5317022d7c33885bf043e1674393879d1fc62dc43de8821050a178c1288b61108a13643818b888fc705340a783f507ee331c5d38cff0496337c1dd8671043e1c9c3ce87bd050a09446358195202e009c617804f0ae704cc601405d845e0fbc003809900ba15cc1fa8a91173e2e8c22687e3151d2a4654585e10b3d2a2e28d85110a16145c8288cc319d6087c2ce87270b662444226804f07b219c42df879d1fc62ffc25d87bd104233bc14281330bc61bfc1268251185633cc82c8c668ae7017411783ef000e2d4c5c08b5f0ce2087c393879d0f7a23945aa8a8916e1017611783ef000e2a2c5a98b810ce216fc5b88a8916aa053c0a68193077a009c0268b59010e3fc45b680370b360ed433c8e3f1f9e3f345c48b5b098a1774381805d01b22d842f182ed0ae52a2e0a7814d1fe2064c1fa8cc3077a009c0268bfd1c7e04cc6134a8986ae0d340a7814b01aa3f241724a7f80ae01644148bbe845f10741174a318cc2205246fc5d50cb5215615d8cc2906b16cc46f459f9f820802117c00714fe08bc5d3868717462a445ca859d005e2a2c84388270bca16f42e08a89106908be1178a310a36142c0a7814d045e3fc422e80990b6a064c54e83bd004e21542fe859e954309344544855800e29fc11788550d0e053c0a68193077a009c0268ff1154a243e5fe813300a6309a42ac14f029a3fc467f8cc70ce22a92117c00714fe215411787271ab61e8455090870d0e2a8c67f422f800e29fc42a83bd153a17840a6814f04961a1c1178c570b7e209462483fb121e009c100804f03122fba117c00704961a1c53f8855153a2a8c3b18fa51f8608bc6244a9d800e29fc04c841d153a2edc51888558bc2146c288850b0a2e41441c48d5b00b6015c02c8ceb18ce2f4c615885505f6081a518c5e10a360534285814f1fe211742108cc319be064c0a68149029e10cc4868a31004e06ac0268ae101da2ffa5dbc099000e29fc20e8a9d0bc22edc3524bbb8b12190a552c3bd177620847d28aa51f8604cc0298c2e9777432c7fa85bd0b822a246954bb78cce2a841de802b029a053c2fe85d515461d8c8438fa5104e17a45db81930b6a3fc4552859317763f0c7fa81630b82340c3568d0697771c0c3848cdb0d5a335a5dbc24b0e063f0c41a8c4909b20fec1f54aa5829a053c0c98ff1004e01346018fc317f92a8e015866d00fa016c02c805318362a045df4aa1843e1c9c1c4879d00ae01643de8285049a014c4548bbe953b199c5d38ba3077a2a445ca859d005e2a2c3b190871f4a3f8c41381a10dba2e5c0ca8a9d0bca2e7c2df85c107f62ecc41a84d91fd12a7633385e905662e54017859d068a142c1e590cb1fea128c3608bb30b7a17045db85fd106a04243224a8b80fa01645454a9197460ef40a6814f0326009c0268a8f971e04cc545c053172129fe20e8a7f151e17843524a7f96e22a3c5c080070ce229fc5b68b5315222a2c5ba4a9188023e645c08357069a2d54138825315852a3e5a98a7f16da001c5458b7505762dc2545c6851f863e944108ff50b7a17045c48b71151313647dc4a7f96a6001c04c8357029a0d140a78ff104822d7c10f859d0e4e356c7f18b81104217f453f8a890cce17942e085c30e121c3c5c48b7116c22e145b484ef89b213ba544c5b3077605340a7863f089a2dd43438a9d11960f4c0134a7f8bd21a1c5b88b7507f2422246fc44d1edd20d65dd8c5b0712356c02d80571a5631fc5408be6856f17f482141a387660612075c5b311bd001e0758c93106a0adc04c8357068a142c00383ef14fe2d941fa83f7190e323c6458051009e11341208bf507b212ec0d185810e4a190a53fc045190e0fc420e8c8e80a705340a584db0251001e0758c93106a291c0148b990a3605242858007008a010c020841d190e31145fa8c8f08ba3f0c21987eb0eae068407680811461001e0758c93106a) (ReplayFast.packedGroup 6 0x1d847d28ce71906198486682e71091320e2b285c30b92342c69187e907fa40446674c1787ee339c8868d0a909305340a58ce700e6049a08bc2590b8e119c424400983221dcc33081bd0372030c2b8811700112ede1fb85c308952626127898882df154c0b748a980de22a25cac5970bc92d4e0318f98938f2afc4e3873b14092afe3a0873913952a966478cff213631aa54ecbd311fb119c67548e987ee167427648e588ce2eca46ec94112ea026c4ee48cb9ee6252a462c14d029242ca45fc14902960612393c1490296061a30ac7270c2a0a12450cc3710df04dc65b47bf84a244e484d45c58b52172c2e24751800a1d445aa806f16e11e8610c911103651d465b2800516e201d45b0824f069a02f41ab826b16a60d143a8824716fa088c4b447518ea22d940028b7100ea2d84127834d017a0d5c13587a10d161a5c5c08b7508ce262a3d0cb710ea2173c5b2800500ea2d84127834d017a0d5c13587a107de100c1fe865d16ea2a7433b8b808f431d442d48b710b9e17e23a8c00516e22d9403a8b61049e0d3405e835704d62d4c02a814902962de42e190090f521ef43a88b7d0f421eee89d91188f43199c3388b810baa19723a8c2230cfa0a121f6c14d029200b412b915b171d0a067bc8986800b05240a581870ac6001213fc3a511f9001e1f88cc2800b0014003834502920d340a581e3034503565d3821f0495001e7cc8006813b0ffc221405d8a36144428585171746087c8284007868a0d5c06a824100ba00140038099069a09ac140809d117209fc1f6821f08321c9c3d08fe70ea23f0c462475190c60c8220ccbdb049e31ba1f6cc43049e2f0a13fc5fd21c502760038281069a0d5c135834501aa09040028149013a161c45b88a1043e026c62588dd0ea240a204ec05d069a0d5c13580050a360534285814f0642117404e827f004d0c860a6814f077601140134281869a0d5c135805d000a001c5d18b97171a093c1de814d029e09fc435802684ff146c285804508ba26244c5846d0102261a0cec9cf127a026c4b8418f86ae0d3420c40d580ba001428d814d0a16053c0c98ff100861174013809d877a2e8c6618433110101767cc8c6b174e00140038357029a0d141a6814f04d62f5c127886f10d6009c02182410496087c4b44005831e09fc66f828104fe001466184331745001614088bf11960fb42368007085a017413f8ce30132146c1ab814d068a14441a6850b0a2e053c0a583bb1fe209048948ba320a233ac10f832108ce1eec3df8bd30eda3f8c84380d5033a01f41368005032a027401380ed009e2ffa465c14d029e095c7f8841087db09fc5d1827f050210cc6618007050210b402e827f19c602641ab814d068a05240a78ff1048244a446583ed0cee33aa465c42d2252053c0a68ff10b52146c288850b0a2e4144675821f06421eec2fb8fe307b2454c25d88e885030a0445fc27f16e10a0604c800700ba09fc67185a90a360d5c0a683450a22142c28b814f05020fbc1f98ba3198643147f88bff0482414410f80a3064233ac2fe868b0b961dbc31e4321829e052c33b88e5050a42fc5e940a380561eec3b68fe3014603b40ce428184fe2e8c003827f00560a043548cc3154a0a041a28357033609044b983bb068a0d5c0cd8241000e017413f8ce3029a053c1908027117e17dc34488ca91d316946774321868a0d5c0cd824107a625c2140c27f0a361444285851720a22a940158007031e026402e827f19c6146c0a6850b029e3fc422e81db03e2319c655805b00fa1d8c3b087650eda19843de80bf2136076c0c9814d029e2afc2fe868b0b9644a432f81a7034a093401388e905020c844894abf8a360d5c288834d0a16145c0a7814b04da4542552cabf0ec21984003821f031e026402e827f19c62a945ca4b9f9f323fb25cac21f0432146c0a6850b029e312c7f8845d225233ac84d8ac783b6319a552c05d04fe2a946714abf800e087c02e827f19c63f84552c05b18ce076c6254aa3995604e45ff4aa18ec601f213fc05d04fe434c5bc8aa1029e05341de8195004e013c6028133202e30ca550c00700ba063c8698b7904fe332c0a7814d077a06540138029175633dc3548c53009a30140eb813919651aa61f986a8953b2dd45a9851b0a1611745b68433157e17dc5634a9180fa410484d4a8998d60fcc631479d99fe0fcc669427fa1a609fa2cfc02b0b3e31ac6318c430d530b247d091708b3f00ac02d807d0ec61d847f186612136315c1648cd284ff063c02e8007029a053c5d58b7919ee31bc3ce805b005610cc1f9807d0ec61d847d28661205a159440781bd15422f6a0c7c05d000e063c13f8bab1a1e2de40158a910b3e1aa4637805b21361e9c3d68fe3210e01f41f78a8917b62a743db804f009a332c1648c528d530ef40a6814f032a1774013804f009a332c62982c90f42421c3548a9da14e19b22cfca9104fe05340a78401153a3fc42cf4a9d800e017413f8b791522063c2008a8917562f6c6878c0519962a747e08c6e953b0ed404380570056064484d87a70ea638fc06c8c329523017413f8ce2917b05340a4804d22b51f8e1418c328f3b332c7f8820084ff063c7cc800706ae0d34138814f029a0d1413f82410326069c0ed8027117221ba20cc26d115110460158031173d09fe0c78099083209fc34b916a84ff)) (q (ReplayFast.packedGroup 6 0x2c3e985fd0bae197c412cc8b19be1a1c2f481d70e1e32aa407c3f7101e337a3e9cba317a6026467588fd19be1f4c407c3ef07ea1aa466147d3813219b484388272196244466147b5826e2e6a3d0c59b20591e6e12686648cbf1a341fcc1c50cbd095e187800500aa026412b83ed00fa1d8c7f18ce3191601744058c4a87db411c64583ef19c62e8c1fb83f519be330c41a8a8a861f001403b8075061e08021f1c3f901d50e162e3909b037a09645e4430f869a0014037835700ea09ac0398055001601dc04c8205070a10642b9830f1936321c62e8bc919262e641fa9160861f0f8c1f68be117b62f141878bd087db0fb43b090870cc2209c3b6881522fe343a3b6cc6f18ee432c631457387f21aa220cc5fd0baa1a3432f43e381320fbc35483e307ea309c45e813317f90e1603b800500ea08141a6806f06ae09ac039800b0f360e141f7807701320f8c1fb8a8f185e3ba425e857287c730cc45e813318090e16037807300ea01541f18bab18662f6c637841907090f8e005805500ea01cc037800902961db445c8951130e262c1f1898d0f42044c5df47a187da119c3b08a3118ed00265eb8c2f174e31ac1f6802b010e093c004476d803202642fe85b5003617542c9806f00e601d402a86870eda2f145df8b8d0b8600ac03e8761210e1984413908d0bca2f9c2cc86ad17c91db603a805500160fb43b187611f4a1db43309009172e00ac0438fc318c602642da800b0292052c3d080a1085a0fec1f443ed80fa19b41f6479b800a01bc03a80730032026462e8bc919262e6460f8c8f0b8600ac1fb91630cda326c3b18761210e17f42ea8fa50cc2209c7e1908d190e328c4068e1d193d1aa622683e88d2711448294641868a142c320863f0b621c92324c14d029e162c2c6802689db174c32f43fd808204021c4c3ef00f90e16015866d010e0026004876086432304407425f92d6026c4ce421b807a05668bb87eb0eae409a04cc0990c9103661ab83450292053c05980b70092090a04fc4bb0db1026667384ed01322ebc025809f07fe01a43db8fcc813f02645d784ed00960eec1c48bdf013e31540a18b7d005e015c0ac8ce70c1231cc190807d22c6095468c80d91a1505665be825f029e02645d784ed009605241ab809f068a090c05c842d18aa325c1c48bdf00ae00bc1dd8143069a01f43b187610eca3f8c33087bd0fae339c344847f0c1231cc13590092182093c685856503720a1c14283fd03420a8c1b083850436284c3e985230f020562304c14d029e065403a80268ae300fc05944ed88d6142c28d845b199e0e245ef809f18aa02645d781e120a6086401f8b7d07e6015c260c5a7007a1e6c813438999ce02645d7846b0712325c0f0814f029601bc14580ca8713027c04c8baf08d60d5c1a282770493090c0f0c51b0292142c0a780b70162012c22d409f81322ebc235851b029a142c0a78049013e339c02a81e1049231cc04c8baf009211ac28d81490a16053c034806f00e62df45ef8c370712333c22d8031017208cc64b824f13a201f468587610cc206e417481f1196d0e26039806f00d22df402a8bdf186e07841248c7301322ebc02483891a1604dc65b81e9192e093c40a86870f521eb43de9087050a01f410c802d1d920b446044389986e2f7c6398357069a0d4c1fe81ed03e2325c1358cb7060e093c1748ab083c30784190cb7d04bf0fdc1f98c171a16333c61b90c504bd07860f0806919cd09260f0806700e22df41248c3684bf04cc604424983ae21ba0f0c099175e053c024846b0a16146c0a6809f9fe2116c8294099812e027c5ef81e10132092463941e183c20c845be846b0a36142c04b846107de0fcc1f48cce813307841908b7d013e2f7c04b825f1a160e240f68098871301ac0f888a084bf0c845be802b00b601f43b18fa503c2027c5ef814d029e3f0c6678ff100de339a0f0c32116fa00ac04f814318aa078468583f70b3a097c639805b09da01f41c487b484bf027c5ef80970493053c0a5806d0132097c06541e198aa0784667857106ae025c1a28249098115c62d683bb06422df4235851b0a16025c230851106a6145c1f7857107ba20f46738609001600442e7900709763b82260c46b0a36142c04b84610292104c0ce41e186422df401583f30d5245c464b87eb03c21da41318c728643027c5a98bde820f0fc4412409f88d6146c285809708c205340a7809f16fa041c2338d1919ce0ef42ea806906423f346678433010221f4013432180d2011419083ff0afe0f72083c09f16fa11ac28d850b012e11841ab83450292041c66788dd049210541f441078866277204fc097013e041c002807519cd041e04f8057020e34640ea81e118aa23a468541078d2632dc04f802b012e05340a4857103aa07843368c551a161d8c2ce8fa51fc606848b8917320320acc6678d1d1812013c26081068d27077404fcc7300ae021c04b81171a3215c43369041013d15c6235851b0a1611841fb83f319ce342c66785ad229e002c04c80d98d26439a04fc08700ae31cc4248c37032200ac33687630ec23e947f18009049e339c64b8c83219a41d42b88d0b0ea603640fb8c09196e027c0f68c54813f11ac28d850b012e11848b89173199e027c027914e990700ac1748cb703ee342c0f48c550d062eda424cc730056015c60b866d0ec6) (ReplayFast.packedGroup 6 0x169c0188149029e01f4260876304323e9407e80b8825f0264025809788ae414a042c0c500ee02640a4814f025e0ef404b8189005200c4017802d0c12209417d80b90cbe08fc0424189812e04bc062809903120cf4141865d067a0ef4304804b10aa331a141c0c5025e06241de844b0c12012c0238049190e334c338828288970314097809703120cf404c814d029e13bc7f8865f049633fc6478c6b0b3a112a277cc631f32016c277807c8cbf16cc1f344ef990e22e4277433d8132209400590528313025c09780c50132062419e800b00aa01bc3498c8f0dee31aa19ec189012e04bc04c833d0cbb1974635805b0cbe1b747cc86f797ae230440a46dd813219761ab834d0cb9197e04c8357069a323c32ed16908310cf60c4859b0786025c0628077067a323c3208049040119063498098867b3e6445c833d00ae01f4277c761210e19844138ff70ed90cf65e2833d0897016c37b4189818a04bc1de86090092011c03a859b012e026436e818917ea2fbc60190cb08a230342fe8a810d1a2ef402b84c1043219020c4c12f018a166c04b844b0ec63e947f183cb00ea0ef430480490b360622225c3bd0c12011c024859b0dba177403a814f00fa04cc02b844b15020cf4865910b183d112e02b8a7f17ad0cf628d85110a16145c5cf4097825e031432f844b0016012c0238049012e0cf4343865d15020a0c2cd86dd21963fd462b8c0d0b8204e46958cbb05fa416c12684ef0fca1fac3de8757050e3f740d044efa196058c2778d268dbb002c41088271f4a3f8c84383cb00fa01640c4805317d5062612a81888507052c6248bfd0b3a334c2df85e510423f8c80c8133194e0a0c613465d8d0e012c0248047077a026436e8c4917fa2f442ce805700fa1d8c8438fe3104e06842f282bd0b8216fc66b8cdb0cba334a36ec6870016012402386dd02961fac7d28769104201f47fa805700b217045df8be7060a41e236ec6870dba1d8c03e805700b2014c5df46dd8b360f2c7f186dd104e421c03e8057178609545de46dd9fc6166c1e584a301323fd42f485c10dba2fbc60981a105661b0460885b10df11b767fa85c121963f8c2cd83cb077a02640b1825518ae316c62c865d8bfa1ab42d89042867b031432f844b0016012c0248047188a321c5238bf502862f2402b807d0ec63e947f183cb04ab03c40d041438296413a04bc44b0016197c097809700fa016c02c80531835025e062844b0092011c02580110cbe04bc04b9087104e197412a805b0285095684388270ec63e941de809918ba318c3b68bf10d0e17f42ea81631fea31ec2e085b118fe1ab42c941438b3a1d8c7f181a110160d9484388270ec219840a186dd176e3fdc337820b04aa0cf232ecc49188a310c2cd86870b861792225c65f025e0ef40628099029a053c30487df085a115c407884900fa1d8c3b08fa50cc2112c80f8c4918c6064c40a802700de1972424c14d029e015402d80270326310a407c12f077a182403b8f0e8fbf414c062465f825e0ef40628077013200a4018802f005a182417d83fb1c290bee6248bfd0b6a08fc0d982d1040904be0628099025e197c03b80990292053c40787df01661a4c0588849043208fc3f582fb0109212621687a110491f7e40788490ec601f402a87de9093026428d81490a22142c28b814f1f4a3f8c4378cc3203e10b4424486f8132146c0a485110a16145c0a78457109302e410c823f109120d611f80b0901f002c025886f101e10b441a8fa50f42330a437c0490016146c288850b0a2e086441a8fe31093202c828483595421f7e0a7814b00b6015c3ef480f829202da225c42d08a2115c647901f190d0fb60a4814f07d90bee3ab880a825f03140a68149029604bc0ca8c8b101e33ac2df86710896432c2cd8821104e3e9484383cb00fa128c02a80591856049c17d8cab027242ec5ff444b813205340a78cc30776012c013830f00aa112a412c45108ae331a407c0990cbf00a4018802f061f146c0a485110a16145c0a79051061e330a32ec149029e2f441878bc287db00a41f6412f825e322a1f6c031005e321c622830f88ae095e11f80b8825f319c0628ceb00b602640a4814f0ce2426c37b87bf0f5a166c10c908700fa00a405c845719850316002830f018a01b46338005018a01b40978099061e095c1f6865d00562e8a32ec00500aa01f43b086611fee33ac1288c8a87db001402a8c93175631bc687802b1521095e1f6880f19c504be20e830f19c60c3c062812f000a015400582570f5a421c03e8411005600b44628b8e84af0c3c0628257025e197404c85fd000a01ac03684ed18ce30ac8468cf28cbb00140368055049a338c6338cdf1fee001402a814902961ea43d687bd210e01f40158b99030a1a1c1d18286825f04bc66f4257813217f400280c500d601b418780550cce1a3432e82570cbd1f4e4ed866d8e5e276232fc005018a01b400c801b00ee02642c985b50401197604c868d0ba6338c5d18c671856337c679802b07ee2304846425799c62e8c6338c2b19be00ac1fb807d0ec2421c3308827211a17a467987090d5a33ba062c30f000a015404c825719c6322c5e98ba3010e203c3368761210e19843b988272012319c32f80c5049a094c67585d70cba1a34412465f97a6322c5d18099101e19b43b086612012319c8438827000a))) (q (q (ReplayFast.packedGroup 6 0x411c13e42c987de3854225425787de0014324863b1c2a1144277419b8132014c36e809718ce03146758251012e0d5c1a6826d083a050e0a580d1131603f654e8cde812f00241f780c5010a014c04c8357069a0ef42e78609012e001402a807300de09ac20880fd20e622e44c5814310d221b41a6835309b20c444c182fb0f4e1ea43bb819b0a361444285851717663fb461d802b07d9066e4c581490296171c32587ba828731ac5e2846718ed03f60298009013216a42e783ef0d2e17e204bc09701d701bc0a1409781320ef4042860900a60d5c1a6826b082200241f7805322f60ef40428609018a22e41a6835704d600241f780991c2a0d4c04b8a890f3a19e418880eb07e62f446138cdb08ce0bb455940eb8e56341a04bc099010a1a4a004c0c5010a02640298357029a0d340a780090d2e095c04b83bd0c12100c8af826b083222e446c8ac3004e01540398693069a0d5c13588b911ae236c03e87630ec219843b986750a3614442858517176631dc7f68fbb1875025e04c8053010a002412b8697018a1904002805500fa1d84330809700da319c84d884b19d5025e288850b0a36145c04c8053010a00240758cc30c822e8c0628257000a015403e87631fc60b2482887610cc20f3c6758385158d0026062808500a6052c004840f19be025c0ed8c4b005e066c6758677061e330c07e805500ae413c5e9430f832a02640a68149029e0eec22b802701720154036821900fa2f4c3b2825308c9066e04c86dd00a5025e062840f19be0024042809900a616a41a28149069a053c633805b012e064c0cd823f061e07c405c8031195610b403e87630ec23e94330902d2136412c2d18ceb19e633bc2fe868b0b961ab434483a50b260ecc4804097881e319c02d8009010a026462580fd012e330a209c357069a408a207c0090826050c1de80850c12103c02d80571789103e1a683bd010a18241ab826b018a053c0a68413004e064c324800900a6026488285cf21b6103a209c00900a6026488283bd010a1824062835702920d340a7805500e601bc13584111172103c11f81f1017210b4209803100fa1d8c3b08fa50cc220cc8168aa50aca06f45e28c770ace1a2423386548827309c09b8ca68823173c87a440f8822103c6638aa500622302208c149029e315c669802f098201f410c876301723e948bc440f8292053c33b840f043202e4216841121361ea43d687d7210e11ec03e846700622f42208cc4318c600bc6239176881f1efc62184c118c5002606280850132014c2d48357069a001400d8009081e104c304806f229e10441359047225222e42cf898b11ca2e32209c085018a001400480550132014c5d1802b00fa1d84330841300da319c84d86dd19d5104e1ab834d17a60f3c6758a9d04e23f52208c085018a0014004840f00aa006c04c80530b520d5c1a6860900e601bc8a7826b082201f43b181f108261ed45c8441386a60d34183814b0826318c60d8bc5076a10cc043887b12b21ec44d644138cba04dc6138413177d19766538bcd082710cc4c4400980aa006c66f860900e601bc6178009026e32ba207c42d000a006c06280850132014c1ab834d0826103c2e7860900de09ac4c390f51171103e0028055018a014c04c8ba30dba00ac03e87610eca19843eb840e882740a42098052881f01546758677213611ec633806d15390fe60a4814f1069095e01780310292053c07584111892114412b43cf8b9617f43458357069a0f3c81143ed810e3a0a1e7c5cb0d1617f41fc800482b302640a4814f016602c42168219047e31142d38158818b031464540eb881e03aa062c3cf07de03140378bc9077a02143048c5d00b6014c2e780990b8a326c1f68b99010e045c3dc43ed8b9e441464383f30f710f3e062806f17920ef4042860918ba016c0298099080e171464d916117320fb48b140c5877a021430480530b9e02640a6814f000a009c3249105190e031462e834d06a6401c886840719460c4460f82ed11e503162d483ef07e6323c34b84510ede18ea042c0530132002c002804b018a321c1e783f31916021464743cf8016001402380c517ea014c32e81e5079d19760628c8b0016001401480530132317432e8c9b22c6050c5e4465d8b9e437a062c00b000a011c02980c50cba0794551465d8cba0314633465d818a0264029865d0cbe1b76345884a8cbf00a402d807d0ec2198484d8cea8cbb002c002804b07de112e22584ef99860fcc66f444b8d2e114424442fba13606f42e48d2a818b0314029428381e203bc49b4189885a086405b412f80163f5a062c00b21a502162e785a90d2e100c2fc405380ee0264062808507de385402983f5151e330c320800b008e243a029c085018a02641f78e1519960fcc67b869319c6002c0238c050266014c6194085810a338c042828318de016c0628c93025e332c01880990292053c17d800b00de06245ed807d18a61d8c3b0823f1f4a198405c90c1085a39ea17dc3bd010a03140a6814f05f6314c19ec1930092009a17dc0c505060214637805b025e332c018807d0ec63f8c7d285a703120f2c0d0804701e23012141c085018a052c67183bd0c12011c6028139050632cc02c87e285070214062812f1996338c1de86090092314c2d38031029201f4260876304323e94816842d016d06260978ccb01fb) (ReplayFast.packedGroup 6 0x22f616d85b905bd05d60ba82608eaf1d5c59147b58e6a1ed2265c2a5099522e6105825a9153215c39648a183fe081c0338fbe91270ecc1cc81868cf319e4114487b8b6a3e5a437c04b20d921b62ac817a90d314a407784ae90ab1e143be813a8c9b1564092817a84b7193412d48518bb61bca349c5b10b561a7211cc0a504721a4c013484989220a162a68284908f083414582428283274c0a048358a5220d2422c52906c620d607781568f3f0ddc14b832f07660694197829706ee0d241a583990f3d20ce62683b2904b03bc7a24815872e0a341d9480f8b0a162c32d480b8026009408047bb8f761e423f5c36d1ef51f8e37481151ab11f7e15283068f771df409f4085810a09023dcc5ef0b251ede250851c8f6b1cbc59047b182e202523d4c06502591e7e16d90fb1f091e761f785e68eef019c423477380820b823b7c1cb061106c631681b08edb02a412042ef82220bba3b4c5532029062608a86e903111d963cf86c48c370d44171461986f61bda2b3c61b0ace18623b1c6df0c8e1cb23abc73b169d1d46318833a8df33e0c08446f78c5e154235ac1990c4d1a5e1a482da84231c5c108835c8a1702bc28546498192192207cc0f920251a4e0ff8067040d19e63d987868cbf417c005905c8cbb1b4c16f465581ea03e4013464b822a04f2304c35106860d5c3044649818e009a320c463081a1182313c2a7004d113e227851c871f0ddc7be8f8d0552164a12dc4fb071e096a285c53f02c90786285851b03c21182304cf8d1f6e0d722e2c5f70d3d168e2fb86a68b3f06941004169823205a22b4c04b07c1145e00e812c8a231acc2c943d187a2116a277c4970985023e047821685870b0c1ae44ed86fa02bc12344cb873a0d72260c51308b511ee0d6820688e708347ba444b887a112a232c2a50d69114e0d2820683630ddc14781b108a30834121444b85261a7a21ec6570cb2164a164c293059109f61cb827c822f017c08b441d8b862e5220dc36b08790afe1b282be85e316dc1784289851e0a2202ec59900b905ae2a6816a883314f4856441386ce3482208c06b2265037602d80dc85ef038417b440f80be430219ec36b0679058e01d81628817013c76c4403877a19e20cdc5b5033504be2db812e87f30dd442843ed8a823d621e7c417219d0e1603a8844869b0144764433d8a5a4512187c52d0ad245120e4c1c900c6080217dc52701de0db40ab42f3838641aa178c3d90a7e4202164c1c503fe07f4345806304dd0ae614485930e2a0aa47be4289838e19647ca4285899605b2140c54d022605b213ec2951f120eca12bc39b0815086e036905a834718e42a8419b809208fc0d9418f888a114c28e418985e60cdc178415980b63fda097c04f200503ae0328ff281ab044c08a8a58818b05340a7833c812f136437a405d8b821bfc2f3405383d20b7a01ec2e9037d00a6226863a8013169c10d40078012001c03484090189002600383bd001202640a4875116ca00f41f78401080e0fec5ba8b7916da1a1c2cd80530c1200a4023804916b22d7c12b8b850b62017441090cb0bca2e042e085fd20861ab45c4405d9f4a3f8c80f81890335014e1fd8b6d080e2de45b2840116ea1a1c1f78b610b8627447fa8b55103e01bc33080530baa22a47dc824d09b606f40308b5a80a701bc0c7403d807a00243a880991c2a001c0298b79083a2a3a029c7510b52173c09780970bf100f60048751000e026401e8b7901d604bc5aa841d16ea2d941de8357069a18245b0826b049e17145c08467158100f600480990ea210745ba8e1516da2d9400385e10d0e00f42cd800b00a6208486585e5170217047f484d9171100f60048751077a0264304803c800f001c0d140539fc63e942cd8029008e01241e58b5904aa2d7a01ec3f90401001e01e80c5083a0354029803d01320d5c1a2834d06a6052c033806304d6322c6338cdf17a6402412786870f520a043de8007050a16cc84790311c2a086402e84bd036607bc16f41438ba61992029c05319c5031688a8004807b014c06281a3082a106c06a803d19c50356005803f000900f601e80990292053c41a80d4807b03541f7809906ae0524288834d0a2e053c05880b3043210b4313803d02b2019c0318065028609ac27684e301ae167410d8cc282b305240a780b3085a02c410c814d0f6e056401382890b36086c13e824a8513331c13ec687112505667cc827c807b3114643803d02b109f60ca841301fa220a12bc163057a443a062c00916e2031406ac07f0009031604c803f012d014e0048053083e2dc2029c009068a0d341a98053018a17440ed876f0512079c0f282dd16ca2e145af8b6907660ae41d28adb0e622b7a062c0990dba014c1ab834d04da322c06281a300c622e412b80d506ae0d144b481f3048103560f9898b1322261c239841d01a9095e04c80c50016322c0d1869300c6050e45c8357069a09b40a141a380122dc20cdc03d0b4e409a062c0090189014e0048053018b001488a8b7080a702640058053012f05240a780b1010b18cc059405380121d441a683450292052c0fd81a2801302641ab814d069a053c0298085018a002404b819b032a1b7467582570d2e13bc1dd802700da09c40a1825317a5095e04c80850012025c029819b0ba20fbc06285a9068a0d340ed876f03ca0ecc12b81c50592)) (q (ReplayFast.packedGroup 6 0x198438b8359013a09ac4c18bc72012094462c8be2978f1c5c5e3825318b231e204ec3bd06aa0d3c0ec81ef061207ac3d58bf707c620847d286610e2e0d6438a819318ae06ec41b826d0baa110c04e8593080a31942da8c6d1d0231d262cc5d50cc9315e1268355069e07640f78309106d2fde3308c5f190a17ac6108c8d0fc310248a647ab83de07ac0ec81f30e261f8440f87ab192a317c64285c31fb632842dc8c57194a423c6448fad0b36128c1e584bf00762fda62bc5c31fb6328438385e70b36423c644466f8cde2e5664685d519391eae40f81ef03b207cc1f187ab19c92ac62bb86f08fe71c5c38a8193077616ec2c947ab83e61eac7ef8d168f5707cc0ec81eb03de315c66683b5077a31c465a87170e2a0d3c1aa81930dbe172417583091562164c2ca85b50b72343468987010d562e54688879b18e20bac2e4806903761eac3f991810dd52e5612885fb17292ac663882eb06b20d3c2ea826d1a2209442048ab098af0ef46388cb50e2e0d6428c871506b6143c1a7850906aa064c2dd83ff171a164c68b83090baa0bac1368d1104a22ac21f1c0430e2e146438a835b0a1e14240c98c57077a318c2dd8b8d0b2616f42ea8c591dba3f6c1f18707211e34ba1f1c5e920161a1c68d83e31a01318e38b8c6318c232a42e190cb1fea32f433388de98c70ef438b85190e2a0d6c28785090326318c5c685930b7a17546338cd519ba1c1c8054c678b36432c2f387071a59318e2da85b918ba170c63a8c7d0cfa3ed262ecedd1fb6347a62bcc5718b63db46624c5b8b8631a262bc7170e2a064c1dd85bb0b2616f462b4c599982423c02e8cbe98af32b47ed908f19e131562cd859919b1314e8459008989700542154c498b96175c1004c478b86179a622c553072213ec3298795115127461a889d0917303bc4608834905f030445c46178222405418a88c4806f10dc01b882f0c2d310e19f83410fd20e141834901802e2402419c371106530ee0aa8c378fe215723fcc3750e45147e28f85430ff23d12619c53502c91fae3f590d702d930be20990d7050130ae1ba86f6984f173c839425b8182096a0abc36702ad2a5e1b18a9682d30e2c0b44c1f86ce441a563c2af158d306e1ab80070c160d1412342b580720ad2187c36b061d14ae039852a982f136c1f54c138bb244aa608c33f06152a5e1b58a9697e316b45f84c0d89760b7a604c07120d10fae03983ea980b005400580b0980717742c9456988ae15a25ffc349067e0b725fec01d001e02d25fac0df02012fbe0c98bee967315043944a9786da2a5a154c2a91671132e0a584ca97e3012c88d4bef832e090a5f5c5b50c852f9e305800697cb16c484c864297c316b488d4bdf8356013c1704b1d8dca1ba458e4a25872a0e5c3d747b78dca2892153c2a70f6d2eee2bd8bba97b718a431783e08f6f0d5415487b68d6b0de435a82df05ba064c32a4bd783262f5a2d0c5770b412ce63658ec28197003400580ca896f12dc59c4bd7832a07f2455c8ab01312f4e2d983d88ad316cc2b442cd86920cfc17140fb81f605b2161c2cd05852f462db86d2979b160c25046279f1a189c1ae4bc98b0615dc369465d917a19725e2c31d1351145e00a85169787163c2be86d8977f14e4220872485df0bbc1518b790f952c8659082ee977b044c4628280930f1b044c342f586ba0bd41354bb382922eca3ddc1130f752a061b98a80976f072c1024bb38a821be23e6c38b0f992ebe2dc86d497570cb419782b09747164c00981b2973f16d40d9476d834e1db2518c00d14612e6e006800b019914467c185110a392e6629c8fa68a170df42854b9780e23ef23dac38d0f692e560c8914103752e4624d851c971f23f488a4b8d8bb240ba5c4c6ed09c52e1640184c89703010c8124aa58aee2a925bec7690dca1f363c887cd05dd2de610583650e991c7631984ec85df0a8c18a82ee86d30da438e4b71897e05925b6c58321392da6139820296cb1f141604b61862a0b025afc00d1d8d2d6e4278f7e96b30dfc1ae4b55835209125a9c5b70db11ee62fa87b8969f09042fe85b50c75261e1b3898713152c8e048842a819f007400b80ce96431f2c3c18412888f14dc28e844709852b6e14581c307363e52563c49f0d712b0e00e800f01652b0600e80b28f6b152c3da41a386fe068a559c193032a07fa552c5790cc9261e0798986815b069c056824495470a5c1b88a88954318bc390441987760efc4748418953b007c00880b09523120c2d14a8f8a721c92545c3750e492a261ca8a81865a0eca53fc6c10581291e2e785929463002c067464d873a1932509c6ad21921bca3b1c3930aa60a441cb81c3065a284c3ca885707660d041a183090ec609b2509c32d05220e4c2a9816f02da02f408589d384ae0d4417948c191821e124e8c30104d514be297841293170d9c29480f302ad1e3614a878c931316ac36a49879f3a0b024b4c01f002202ca029c05305c525462eb865a921f413c037806308412406005810091fb005400580b491e70e5c7d148e98042004c05848e58aa60e4c0b6416f872605ba46ecb870e362dfa46dc213014e41c246cceff1d7e089c6e4463d8b6a18f246bc1c704dd1ed6374872c8243048408d80268eaf1d5c6ee870d1bf51d5e38086ff1bad14fe3da875681f314fc1bc80f8918b1e44460c77d0279) (ReplayFast.packedGroup 6 0x6f4389860f0d2a014c6348ce900b608d431e85a10d36115c6708ba507ee1c3c01591430bd1014e34a81bd013a1784102834706aa1eac1fd88390976014c1a6823504651a5601e869500e61f8234ac597037a02742f082050c1e1fcc2de803d18d2016c34a8cf51032207c33090cd05ce42ba40cc7f30b7a165c34a8cf50ba633b420e868507de1c3441c84bb19e11a56383908b21d5183e3f986670c7a183c6348ce900b6165c3348ced0ba633d41f283ef107212f409c8c008c1f1fcc2ea860f0f5604e4607460f8cd21eac119c139181506f601e809d069e0d545b58c610c1e32a43f98cad0466173c2ea83091982081465a8cbd10321fcc2ea8cbd0b9e32d42de805b037a1a523f0c4db07f63f3a34ac7f30baa32f42e78cb50b7a1f841f783f7107232c42b984bb19721a5465f47e18fe616f438985e50b3232fc25d8bc88c1f32b438b871503260ef43078cb50b5e291a307cc61007a02745b58233198217241aa834f06120ef42f083f5040a183c2ea8cbd0fc23fd440cc6670cd218f465c47e180b606f640f8661037a037412689828c1f166c2e4809d16d600c41da805b03221c5c38a81930b2616d42dc81ad197232fc30786ab1042207c40c8fa50cc217ec74081bd197a32c4126911284671c5427080eb8bb21bc201ec715069e0d54183803d01d633043f08cac81d7027401e8b6b18c2308c07581ed196a0d1c1aa908d0cc2207c11988df07de0fd46548cad0f560d34606883891bf017465f827302662fea307c7150e260fd402e8baf197d08ce07581ed007a32d46308c23211a198440f87a71f4a170c04e8b6b053208d41198cb9173a0f8c654860f07de20e465684bb11be32fc65e86958dfe1a12307c59718c2308c8468661103e170c65685e511be19a465e43e38056165c307403d81d607b401e83e3156a00f4395803d01d60f8c47a8ab7155e016c41f83f7026e30f434a8c30956f2abc31e8ab70b2e2ae609b8c38956f1c1c2e085e3103e19848758c7911be31a2557c667026e30f446f8c2c8c7b1c5c389863c91bf1c5c46f43e383da02745bd8b6316ba1c1c1f18aaf15562e0c2ea8b72955f4234330881f00c21c1c2e1809d107e178c1f7859b0b322dbc5c384bb10712aae38b87130cce19a45bf863d846a18f21f1d08d0cc2207c2e1809d0e2e1c540c987f316de166c2f18b730cce0ef42c985b516fe19a432d8b82807b03ac0f68355069e0c1c04e871507c600f45c587e18bb22aaa01ec8f5007a17643f0403d80b60ef438b871503261fcc2c985950b722abc55a8aab188234bc386803c956b04dc61a4aaf8e2a2abc5558d16955f1c541fa8cdd1557136437d48f5826e30723f0c13718810f8e04e83e28d0b165c33485e287c730b409b8b7281d70d541a78307013a0d6428787130a2a081407583e30b96173c13684e30d0a33046408ca5188234b417482510f7b2adc3978ab88d0b0d3c1aa8307195a0d641a7826d191a31a467682eb04a22adc3718ab4881f0bac389870515ee1cd458343e383260d541a78307013a08142d780eb0e2e1c542c9850f0a2a0ef42718355069e0c1c6348cf507c60bac1768c2287c723d437188f881d71c542e686f2813b07640f581ef013a03ac1f1840f07de3f7c3de8c5b06aa0d3c18387150e2632b46468c69185a33142f5859b0cc2207c09a8c010d0a178c38686f319e215dc25f86d2881f0f8c075809d07de07bc0f581d9081e316c3de8cf5195a32346348c2d198a1c1c2f5859b22611ef641c84bd195a30b409a8c008f5716ec205479b8d0a09e65558acf04f22c92075c09d01d607cc0f58c9503de32d41d281f303b231c40f78cb5186a0ba41a7835903d6010c04e83ef06aa0c1c3ee826b192a2f74127834707662aba207c09d00d20fbc71e44058e2e31621f1c09d01d70fbc5c0409d83e60274672809d03e61eac33081ef196a076463881eb192a03ac61a871507c62f74127805f081e06e482585bd05ce2f3c68b43e383e607640f581ef013a32543d58661196a31c40758c35201e1012075c71700c244bc174909b0b7a06e43cd8d10813b1eac33081ef03d607645fb809d01d640242e183e318462f043de8c4105d606ec61682510812110c61e47bd9fbe30b21f1c5c30e2e0184897908d037a426c65e8cc1049a050a075c1d918d2010c0348409010502760ec81eb03de1eac5fb83e310423e9404e85bd0b8603ac62d409d83b207ac0f787ab17ee198438a809d0f7a40240de90cd049a0b9c3f08bc717d317645e7c4e10df52f1e33090cd05ce06f41269009106e2f523f0c2e703de1f844c1c837179d1f863d58661209620dc5f447bd83b21f8463441b789b60f32075c355069e07640f78fdf06120ef438b871503261fcc2c98c650b7231f40b18bf309b603aa04ec09d1fbe02740ec81eb03de1eac5fb86610e2e06dc3de8983178e09440a18cec978f06ec173883693070d6438a834f049a09b40dd85d305ce137437d41b783b231a204ec1d903d607bc3d58bf70cc202740db8c690f7b40245ea41b786aa0d3c0db409d813a10161aa834f03b207bc0dbc3090f45027604e81d903d607bc3d58bf707c6208c3de866100860d641a7826b036e10148048be905d62f3a202cc61130631b4202902493071a1c18c8286836f06dc5e3409d86aa0d3c0ec81ef061200040f587ab17ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14641ad850f0a1234a4676869f171a1e6c37f8d2c881f170c0c887170a320d6c2878509191a328464c8b8d046a329464e869f0d561bfc33486850bf624b43c443e587ca322413f8c9087cb402484d826304fe3314190c23519a909fe075834c84c73404670844317b103ae0288359068e03aa0dcc5970b32347c682857319e100a601e87150e2609fc131805b007a07a402980290372426c0ac824d19aa1014662426380a600a41318827210e15d214fc78b02a9098e62a85c30bca1cdc2f341b98b86016c86682e719120374650914700ba329404b8c8c81bb1c54389827e8053014c01e81e900521fcc5ca80dd179616ec1dd85c300b643341738159049a1c5c28c835b0a1e14240c98837184242346528b8d191900a602d80530b8600f40f8909b005206e46808687053e0b4c1688d29181e166401685e5214a098a14fc05b213616ec1dd87170a320d6c287850903260a7c6968b8d19d90a7e02d909b20122f8c3f987150e261b7c84685df187a01bc14f8bb51fc2421c413805d175e34a214fc05b0336022468d8ff1083a036c4138c0f210e45220dcc053007a1fcc2e985d520121c543898bd519ea423461681b9210e209c02e8cf104ff0b4c5d741b980d6016c7f0807d174a00b4044829f180100a602d909b00a640243f98159049a00a441390871fc206e42ea85d317aa33d45d2908d0112314461641b99fde2ed2014c05b21361fcc0288053007a07c40de80290ba6244468d4029837a016c84d87f30b761c5c389827f0baa06e4001868d005109fe3f985df0ae6346a0dec67d083906e63f98159049a177c06986670e0617a2029c03d03e2103c029827f0fe5014e20781bd007a07c404e8b7b18e2016c0f48c950e2e0d641a78ccd0062014c1358bdd0cca16f41904053807a07c404e8b7b081e06f4638805b00a606e43d690871fc2459c5d641b980b606e468b85c9219a0b9c3d14053881e06f401e81f1013a2dec638805b186a014c5d68fe10ec219840dc90d51a2d06e638b87150ba63e3c33282e70371014e01e81f1186a103c1f28c71013a2dec2e68053186906e612681b88b9b07c438a8713065a0cbc7c78baf0336345c6898d0d0dfa1c6c1768b06881f0f940de803d03e202745bd8c7100b607a464a8d1121361eb4843840f199a15d60188262881f31c402d8c951a22426c3d690871fc23fbc5d643e5837a00f40f8809d16f631c402d81e9192a33e41f28d11213619dc3d687bf210e086403e8031005a333460382d106990f9601e81e903e21c5c38a819307ca0ef42ea85930cb616d435343e583e2339213fc5d519c906f601e81f1013a2dec63881e9192a0d641a783ef037a333467283f319f208d41368d1104a231c41a7871306aa38fc2018c350622345c17687bc846b1c5c1ac834f0baa110c1358664837b0fbc01e81f1037a06dc67241ed8cd61efa0dec03d03e230d41f7883903e202745bd84bd0266301a075cfef1222091a029c133180e158c854403d81d608d402981bd007a1c5c38a819303da1fcc66683b504fe0ef42c985950b6a16e40d48d0d1a260f9427086f087cb31c40c8834f0e260d541848d170b920bac87587010d5628ec5838a930c1a15d213fc0eb00a633920f6c05301d607b42ec8ce48467401420841ed80a603ac638809d040a06f41a783550612345c17581ed053a103a0f6c7050e262c143988b0681d706f40f680eb0b9a064c2d7805f06aa0d3c184834718d233d41d9840e81d7064c2d7805f037a00f438b8715069e0d542c98c6904660c2467a82eb01d508ce38a8232846b014c04e819316f616bc02f8b728467137437841bf876609fa075c70511f1017e38b8715077a291a029c1bd007a02741a783550bc2081402981bf16c62dbc2e1859b16e603ac02f8b57201e0c245c5870705d608cc62385e307de2aac2218b828467170c40f86610376093426d879281d702745b985c30e2a03ac40f8661209643345c582e717d103ae04e8b7300e6166c2e184db01d62e2c38383e50bc60fbc5558fe9170503ae38a80ea837f1a54029809d0bc208140de803d032608cc6328cc500b606fc8758661103e08d41fb8e3f199108d62e1883f213e199c31e8cd0837f331438a8cdd0c1e13842ec87e90b2a1bec1f782e7037d08ce34a81bd007a166c1fa82350d3608cc7d288210bce311c62d900f190108ce01e81bd0d2a08d434d83f50da608cc36d8c7d02c62fca36dc3f50b361c5402d81bf05ce04e45f48c008da7166c01883f5205a10b487284a3007a06f434a82350d361c5c389804d01b61b4c02d81bf05ce041408081ad034a190c3e88ce902ba0f8c5d246d381b6013438b851906b6143c284819318d232041de8b8d035a041234dc3f50b360d3c1aa86df0b820c242f38821103e3e9433090eb18d231f4039816317e6136c7f9423587ea166c38a87130b721a6c2e085e71042207c7d2866121ca43ac25182348d3716e41fa859b0e2e146438a835b0a1e142438981930d360ef42c98b8d0b7a179c4108fa521ca08cc25182d90db51a6e1fa859b0e2a1c4c6348c4710423e9487284a30da51a5638781bc8c1f1c5c28c835b0a1e142466e8cc5077a2e3211ac6db05b204e45f9423382723052029c09d00a62dcc3f985d51706143c2dd81930776142438b851906b62e343958b8a80a71fcc04e85e1040a) (ReplayFast.packedGroup 6 0xa40ed81d70372177403a9103156a32d20e6c075044a073455c4225984601648a390cb057632f20e6c1bf026e30fa0dfc70d0bd220847d280eb02c60f8c09b84a317da08dc5c941bd996204dc61841bb8cce19f4338865b1a35041e029803d037200a40eb8cc5199232a42ee8137105230a2029c03d0052064c2dd809701ba338201ec1b90052075c0c9803d0b72025c656810700a63312083c193005200f42dc8097020e33a40ed8ce503aa323434381b903ae32b4235809d0e2e1c4c1e18421037610b42198643047e2e920ddc59b006240b43f287d708fe156c09c91211801041e01481db032600f42dc809719ca0754646868708d6027438b85190e2a1424305810708b610846628431121a2cb482186a0820f06e40148193007a16e404b81d7195a014e09b8c2d0272300425d8fc4807b06e401481d703b6064c01e8053020e177404b87f30b2a06f40df867b0bca20847d281bb195204dc61441bf999a30d4018843100b23b320dec0751ff1041e029860b007a06e401481d703aa076c6568ce5191a31744108fa5026e30b409c8c01020e33140ddc0311d01041e28c8509097a135c41c90bd0c81014e0dc802903ae0d6428c819300a60eec02885bb0fe6025c0e581cd195a04dc6168139180212f405d80db102242f47fd87b10d69014e029803d037200a40eb81d5020e16d40d781ad1972334464c8d1f18ba20847d280eb02c604dc2518c0b20ca30e2083c053007a06e401481d703aa1c5c3898193012e32b46468cf1198a1a1c7ed8031020e20845d28fa5203e10b41318ce8812f1c5c38a83bd1805014e01481db0e2e1c540c98ce51a1a0ef42ee8096807b06e401481d703aa076c04e87170e2a064c2de87f3007a014c6728d0d077a025e2da859280a700a40ed81d503ae06e42de87f3013a064c01e846b0e2e1c541a3834f0b82014c04b85b50b260ef46568421037d025e65c8003026e025c61c40538052075438b851906b6143c2848193191a329464c83bd0b6a2e3201ec03d0d0219ec64a403d8a3211ac284860b08b616f438b871500a610c401e847b0b260ef4210890c80a732a46668cc50b82337409b8c2909c2014a01ec51908d61424305845b0b7a15942b68031086240b43f287e71f4a20b441d88210c2606f42e085e9037633c469784d9007906ee35e86bf037506f665a8ce500ea04dc8818c34837715bc2b286c515ce2b8437084e7007a345c3868cc0837300a40eb81d503b6027438b85190e2a14240c98b7b16d62d9c5b983bd0bba01d43f9859316de16542da85b9035206b45bf8b870cfa1c342f4882110563e940dc8b8305762ddc22d8431079206ec46e861283771c4c59f86c30c1a2a1a0dccb6716f62dfc33e8b6f0a321424389864704562ddc350845b08622ba459e86c3079105661ac834f20ba09c206ec02903ae07541a38355081a20e425d84bd05be09fa04bc4dd0079017624884ab084a152428040538e2a176c18286fa807b1c54016c5db0de100a604e803d00a600a45b1802d18ca31a41fa80dd18fa0564640805d1042209c7d2908701d6128c04b41598e2a06e204bc03102c62fcc02682d1020a036c1128c1c805b02740148b63007a07a462f805303e21c5c1ac851906b60d1c287834f0a12064c1dd85bb0fe631a45c685d5190209b463c8671005a31b42b983e7048e0d34169832f18fa1a7c37f8278805b143c1dd81930b76142438b851906b62e3464083f701ba0fec3d58c7d17e601740168827210e04cc03e8c1d00aa136c7e7402980a60274014803d0b8607a45b38159103e19848048b5703760b9c04b8b8b211a1e8c5ae41bb837609341288b73080a2e0a04bc09705ce0bfc83a8b5c812f025c5b94159813a00f4014805302b203743848b8682b300a404e815916de16ec01e81e916ce014c2e187170e2606f484f85e916fe199c343863b089a2dda0dec029013a05645b7803d03d22d9c02985c307de06f42f1859901ba2e1a0dec6870cfa2ddc3548b7e82b3027401e81e900522d9c02985c30b3605645c387090bce178c5b983ef0ce208d45c141b98bb21364378415981ba00f2075c59b07ea4392014c0290cc2207c3d6908700a6170c01e81f103d2064c06e8159077601442dd87f3037206f413f840d01d62444197840f064219f42f183e5046a174c67886ff19e90f9633e8359069e09b434f841d04a21cec55d43218e2e0d6428c835b0a1e0d3c2848d1f19d208d45c6826d1a361a7c001867104a21bfc56741b980b6165c2cc81b919e2347c1fb8fe107f638545dc41bd837a0fdc2f286870cdd06f638b851906b6143c2848c9119c234145c685d51a12340437f86710bc5056601e80dd0052198440f87ad210e014c0f48c5502b206f41fb83f5199106f62e185e50aea32243438cc882b300f406e80290cc2207c3d690870f4e3e9402d80530b8607a438b871302b20fbc2008c8d198a3f840de80310f422e94674842d0b6a098e11f864282b331540ac83f521ca128c508415998aa32246628cd9046a335433890b68053016c029803d03e207a401483ef07ee0fd406e83e5035606b40d2832f02b23224662909b0641056602d826303720562131cc912012426c13141598776170c02d90cd05ce05641268715032624447f7840f2136107411a8f8f19e233d46748ba50dfe088c4bf441d8e2e)) (q (ReplayFast.packedGroup 6 0x148e1bd8724864f14a407983268a33044c424423d8ff61e42118c231047a0d72287d1730d561e6487786ea8a1301bc7e745038bfa175420740fb8a8e03ec2ae4501809615a41f085b70e51139e2ff808d0855004e009862689c3004c5df447b80261952090c013024108e6009823888d7004c324438f80260e3a22ec0130c110ae600982b8856f004c15b445380263bea21ec0130879112e009844a88a3004c87f444d80264382220c013154d10de00986ce81ef004c07b44318026413220fc0132085107600984408213004c084440f8026164a013c013004d0b3e1b782ce87cb01141ed43bf80262f5c3dc43bd810601040b2403d807a33921ddc5d704ff099c33242479e4e384c572415581de055211bc013048e090c0448fc6844b0d441a182da837b087c30a41b9a01a092a062c013018a0012012c00f20ed004e01281b9037a004c2af8237030906ee25f83ec8373004c0dd40cd872a03320d7c29d151103f61b58834819b0ca48b7409787260a0202ac29d0d49004e0098025911e1ce444c402186b210da009c5610abe004a00dc3f71add004e2b180130e26006c7c18f99004a2212009c5630302006c010855f019a03f47c1805500260ef4676809719c103f6010801b019a009402ac0551231009600983bd01f9004e012888f0026060c0d78719037106be012888f002606bc2af8236835f08944854013804a223c40783bf0776004c2428531035e117431988e8837308940dc41bb844a242c0dcc72f120d004e13f840f0026245439789128027217413f81bb004a223c407858b0afa004c1dd80210ac2157c05983e50c8622ac7c181b90136219a0dcc3bb03722ec42188ba087cb0a6c1f2440f804a158c44741bb837621e21f2c01b000a3e0c1a383590052090213fc025111e157c2b0880f0036004c01087131c663e0c05c8345000a1a3c7d341ed883e13c20ddc73b113106e62b18ba7175215842af8f82804b11442ad8025030e09fc40740258e72103c0dd81ed002600840a5839902fa02cc0dc8713004a0f947c185391016229c7b9844d123d0f9628187c90c16244c45388cf0836245a012c1ed0042004c059880f053618c47cf87c90a06156c407858b004a163c010871306ea3e0c29c841d0d1e18c4449821707c910761ba871303da156c40780130ff2114c14d905711260b4c20e44538ab6162c010821706ba114c44982c7178509fe39c827e88c70d2432e440f83da103a13fc55b08a209fc0dc445b9b3e10cc71a4453853a203a131c36f04c506ee0dd84518e821ce448341bb8b16161433281bb101e1a343e4853906ea1fe43c6832f17850d6e61b833c83db203c0f6868d03760cec1ad41ed901e07b40dd444d81de36a221bc029048506fe14681be8833148c20c443586c622e20a0c83501de050220ec37f079218c45cc8bc2883315743f88c1e881f22042378884881b03b409e440587162df2200c3a906b90f9e20f85f887cb2eac1ae42cf8d2e0eca13fc29d07da0cec31883810a8209fc0b282730b0a0b3c3c683b3072a44842fb88a0859f0fb41c0854104fe05942be858f059d0f8e317833a87930dfc318872287830dfc3ad435b834610620f6c53d03d90c9e4c58e1909550c8629c82df8c621f2215dc63108a109fe009802118561d4405a427987020592131c329064d08de38981490a823e0a11ac2a506520e54183422b81de30ea112c7350e7624ca0f6c3bf07763d0a0dec5330e260efc1e081bc83ab0a347cf41bd829606f20e6cf071d82089c6e541bf872e40ca0dec5570a3906ee39c81b98e6624ca0d7c53121d106b61fa8d78833f0ddc0d2861b1f09058e3c287fb095105661fb859b006240b481d807c820f15dc2c0863e80fb015c1fb807c81d7011433140bf843e00d421a819f203a02fa06ec22303d902762998a8a812f119c5ea40758bae199202ac72f122d014e24885011e8900f681a8ce0806f424c1884029805200dc1f79093006e00a40ed809d16e633941fb83f519c2037466240378052075c0ed81b9020e01d46568ce5037600dc2da85b9035e06b46748cf1012e06fc2f488211f4a03ac0b184a320ca300201bc1070052076c03a8ce50b36075464681d7195a06e40188053007a06f40e681ab006e089467690cb1042209c7d290870f4201f409b842d00aa015c616815922022f52112c7170e2a410c6468cad068e0d3c1d983a510f100de67487170a321c542848ba508c600dc111843719da230c82141cd807a06f403a8ce9020e00a40ed8ce50b36075464687170e2a064c0d98ba30092175c5d2803719d906f60dd802903aa01d40ed8ce503ae32b408381b9013a0d641a38453048e025c2f488211f4a03ac09b84a3027230b485e8c00807b00a40ed807519ca075c65681b9020e00c40ea809d0e2e1c4c01e88211f4a03ac3d08137094610b409c8c2d0c86300422981a720c900f60dd803d00ea338401481d5191a076c67281d7195a041c38985e92196025c67681a50d1a21ea0ddc0750052075464681db19ca1c5c333867112a233b204bc7150e261c345d78cf080eb064c0148097035a16e42da85dd020e00f40dc81d703aa076c03a8c95190a328464c8c91037620a40df41bb8e2e199c334865b193901d60c98029012e06b42dc85b500ea1774083803d0372075c38b9103037a08940dd81cc844b) (ReplayFast.packedGroup 6 0x95a1bfc37f01da03c4519437f943203bc57142bd857a1d940d040098012140a11bc009046d017e004805e86a7002428842dd8012138215cc00908f508e60048352824300240904227801208e210cc00908d506c600482b8833300240d841978012114a0cac0090879064e004844a82d30024228413180121132084c009088103de0048436815f002407b409f80122032042c009083901860048108804f002420740238012009a00fc7010a1d006603090d4802343e43924009844e027c1c1819703260024309837f04820b740c185968013027c1c180090332060c0424009813e0e0c10c85870afe065400880230b22064c098801f003207f410085f907de02bc36a8008815f06540c9809f003207f429e80ae8033027c1c18131003e14f41c38019015f0cbc0b4401f813e16342bf837d015e183200cc57f0b221b5404f813100320fbc1c38383043200440118009803e02cc29e80ff085a14c40b4837107522fbc30d84570a2a130c00441318262179a1c3c09f0b0e15fc0ca819307ce07fa16ec2dd10e9089e4458739112900262bf85910daa004401180ff0326089c3248e4100123962098c09f032e064c88e813086c31a6419d40a18ace02843b8883086370dec36c419983320c6a117c087045d0c6e29e8908833314f43978902813f027c304889a813f225404f83ab0e7621d204fc199076221d404f82dd8c2a22420ccc09f112206641d7861510e906662c98011004606640c982dd074e163a16ec87105ba1c4c7c685930022008c18d80ff17f10c6e2c980ed10b10b7604f889105ba21d4148856d052e21ac42f886304f6220a16ec3130b260654008819903260e8c1c3858f06f60b7436880bb112a0c1c18d8872813f164c13b8293053a0a642e6887510c60d8404f831304ee0a4c14e85930b9a0a64431887506c2027c00880230332064c1c3858f06f60e9e16e86d102010e1e43a831f10e1027e43a886b070e164c42c8713061e0e9c43e87db1eee220c27d885f02963e341bd809f11161d2c44a41a98352211a338c6a50bfa1a9a337c205008607fa335c2ab0fb119a61478f8a8cc70e0459c464b8b5616a43904537801e002c09643d18a6e0f42118c029046105562948154835b0fc40d646418692274213dc27b105d0d661b8881486970d2c1ac44e78892139a010c347004118f60148c18847302a411c42b98e261be20d8c1b105710d4e3898bb285eb0e6c17a42a786a60a9a31dc31d0c950b0e01482c288bb0e54540435986b2117231cc2ad0d71189e106871c8c270dfc309460f8e262d622f3c5e70c1d08be01a822f204d0d861b08363113d186e31c81308c2b1d2444a46138c622fba15dc37f05751736008801f016225a414c861a8b1f06640c991248b170b54198416982d2240a04fc5330afe1644317848508be027c390457d86f6132a2b6c14b0e261852193c491064d1546195857c8a7b1cec39a8930870704c443a873b11290bbe29e8aa0857f09641298eea8033161c2bf8195002200640c980830bf2080213cc3791865089e2e6861311d505a639b88fe828f150413c413182620cbc5eb81310c821542098c2270732217c0988227072e051c0b488b6828f089c1ca838310e6051c44a887110c61b941774169872a0e5c46a88d3028e0e6400c8023024e04440b4878f11c905a61ca839711aa0c54151836507061f143a682bf07523a32098c131044e225435d809d067e1ce435d88ed0d822a3c48d4131844e0e5c1ca83990706163c3248131126223c445a88fb11c60a8c0a38b790f961ce42b6862709ca249a098c395072e0e64397858b028e18ec32485910b0e1bcc1c181950032008c47788e105462de43c787330c4e1394098892302321ba40b48e8b049e3a3a31dc8f70d7e239a2c5c8b10d7e22b21e8c48307a1089e113858b0c131cbc44a458b8e26226a2a8c32f1565089e00881970032066400f822706ea164c1ae8007000a182c2a880b8844f089c0cb801903320eb431e42278c76089c1b788d10afe164436a88cd0b1e0dbc45d83730e862324304858b0646392a113c2270c7518f61ae8149153a0012113c37306de18f454e857f0b22064c36a865d044e19a411086631b7d19a630581930cc62362113c193044e088c75f86638e361c2c498465d8cba089c1118ec48cbb37141108dce8c77065c0cc863b06b91926324893111e21b0449046498c9223ac35e88ee8cb70fc47cd46559d963bfc10f8dd88c931afc361891c8c7b001c7c6863d0c820eb4559464180220064891463d875a2f5a31dc0110032007c0a480b1000918e60cb819906e22fbc5f3835c8c4f24a447686bf1255186e31c837f17dd18561cc83751f1902161b88011032e064c00f829b010a2fba309c0ed1149179e39a85e68c1f242439888fe8c1b18ec5f746098022008c0c180fe8bf71aec16045e78e7e24ba2e6c0ef01e2228a2ddcd4b1cba0fcc72745978022007c05881a312d10aee14782ba8b27052438983811f19163e46688bb0d7e23422c5c8bb01da227a2c2c33f060d15f60e18ffc8aeb281437289b48ae715cc6a98e95027238e22b9c5731a9a04dc7244573826a04cc6b442b784e20adc135456f802a002c059456d82320c5c373838b102d13b631c84ec8acb16ac7d642818f52003c812423d9e8a08f41404549864a22e22a3c8c502d9))) (q (q (ReplayFast.packedGroup 6 0x2afc39e817d0e7210f44b2439986ea1c4c2ac8399029612543ff85391f4e1c9428e861d08560244049864d1a491cf639c80d312fe252c19e8783102627bc2a2846f0ab90bee17d85e48da701c409342bf8da60afc71182511c3d181e303842a8bdb17b4352471d8646103236dc941067a25d2303c60706b91b4e7868ef7049e38c2362c4310db5196e14c874e8c2b0d9c369430186022e5a2e2c0d302dd0ffe1ff90b0870708341c145518736154211fc59b0cb5089e11f822683330a4c0cc4239870208e227dc0ed0fd513d61bd80f70e4908ae290809b0455122e0778ad688eb01043d243e78572051a190c1b3009a01240a34041807e010215dc045040108a60ff8e3d0409034e06981a30c4d034e12986c50ab608a436280d3051a0dc41cb83b304a60aec0be81d50c62189a15dc1bf03ae0aec31341cf841a073a06cc00701b2306a069c6c501a60f9c190862687cf0f9c362855b0f3d08a60c382290c4d0f9e2ad86c501a60dc4313863107ce0f240e984f50cca1712212c993018227ba1d4c99309f627ba129c7390e7a2822107c04507c1034e36283710ab60a5c1298a31019e03440a58559073205f41d9879f01fe034c107855b0c2a11e41d481a3091611d473486751c890ea639c8a0884a7156c1d481870ab61b141d4829706e2224c3cf814b0ab20e6438e8253041f125430a81a3041d094e069855b020611e430a81a3091611d47228e691c0219d4129899087531b140be842503461852107c371052e2a2438985390a3a1f2439285ff041e0ea2212c7510e8e1cf44f6842513c91d4639e896288d711ac2fc474f8c662a421e9c08107a610823a6c5f5004d1c8e72881331d350f9e7d387230a7243220e7c1cf07ce03141ae41d5851a08341b881d481b3182c06c43e7855a07441f3474b8936063a3a4c0911ecd1d0e377830c8e5306941128f848cd7126c39445afa12616ba08fc11f0cd516be2d785cf04091ca637686388b5f08142d781fc8d8708046248fbe83ab075436182428e3b007400780cf02d1083e107842a8e0f01b403182048df305347e946e78ade4452370c0630ecd1b7e35286710cc91b6e01180a901291b3e4e5893b1352270c17889988d8b1b1436786da81e72ab456680f314291b6e2ad841c8b8b0a642e246d3854603b45b046cf8ea2430a362c7410e721cf459244c18a0a130221ec42513dd06c621e81b08b5f16bc2fc46c38092415234dd03f0d3627da23cc283128603b44cf447588f211d423789e488f327b423c89dc8d530c945e246a18c062c8a1d5c6a907561a8457b46a987561aa235ac1a505323dd2354c325063e2b4a350c32315a108461be814906ba084410686648d3f11bc4f7469b941a1b0c4d243ab863a0eaa34bcf47035a3ca2207c39f081d19f6106828b0cf91a5684984431f2901060208146814b041401180a5028d1a3624d86b88d0b007424e8a368cfb0df43b640a9814a02a231bc6370db1198e155860e8c93083414782408c4f1ccc39c8a0c8c371ccc39c8a7c8c2b1ccc39e8a0a8c270cbc44943a987520cbc692460d802e002c0824609832a1a8a2f9c2930cc912966fb8de1094a36a217dc2fb103d0386070826a8bcf406c5a940a98152008a2e6c6b301c612822cbc6370c4a009a2c9cb1d15e9164628e86b70941163e3db8a408b1b1c54800450f8a1e446a17dc2fb0e9d161e17d87548aff0bec3a9456da07204a2293c291065a2a241a082f286d3149c36183688acf0e7c0bd453f8716044407787ea8a7b0a3c3134503822203ea234c11116050f9e0cb83e68453150416f416f8a7e2804234816f1c6627f439b89fe82df25e40b789c50e7627fa0b7c53f140211a41ba83f90302182c4af83930aa627fc39b89fd1856278429e894506d6026c19e87810f0e3ddc42987b302de08a44c690150ec626ca114c20b045209dc1298a890a061cb229fc72f13fd14f60c1846993f61ce44ff44258a8a11bc21284fb0182194c23445118f9a4052287c00f0941140e37289b281c30384038812c89db083414584ec8a030dd416e44c78be61a9a228c539010a1c8221fc09b087e1e1a21ec5ff1f4d0bc61518317130d05a62ac816902f502ae1c0845105e210f40a340a7814e02ac011446b8b5616a433142fb85f61ce444b4451809e1dac774866288831474273833a887b15a433140f5893a047407a8e8487730e042a08501028e013c09783e10b66198a17dc2fb11190ede1468262876b03b42dd42fb876e0ed417d8925087a060445943b7876a114448243b58a060ed40c088610a960ee43718441098d0ed644482fb8a1e0bec296814509ca0ed41dc83b7110e14440778861095211ac3fb42fb8a1e13941da83b910fe221c29480ef095220043c582fb01fa22740d188648a230604281450f90b6060c281c45110ed13862138026895f41cc7e7857700160f72256c3db07b2002c893447b87da0cec25f84b709ce051a235c5530fa9114e1ec8bd30b6e1c82228c73b112d113629480ef02c6211221fc7ef087d112e40187f6850b1b9c1c58119050910f62a6843d088320243cb8096887b0ee408984c8886f12b427c84ae883b14fc3a0853f0e661ce4594440f843205ea1f3c20d06820aac12186690092008a1d7c623004d0eae18a831915b90e9e2998728870f2ffc3ef4101808e2b0408043838516) (ReplayFast.packedGroup 6 0x8662af851c823f0d1c35081c3030a05e4063821902421d1c08f84b50205069e56d8089051608440d38b5b0489047e2e984b9023e1bc2108c28b0112306c1068adb0706070c1cd82890cae02cc0ca8717055a16341088371076a08ea11bc237051d0ed6350871702e206340bc87470ac20d4a11dc39b0516022460d820d15b602cc0ca858d06e20a2438b82ad042206120e7c4eb09ad02ce3168b5481130a2c1c18089016605241be823b0f6206a40e7423b816611741bb40b3847602cc1b883778f3e090e397879a84772b6c059823b06ee0dc41c180890516070c82a85710096011c10086910bee110c121828f076a1cbc4e543b595be0ed4585428f945e1cbc51642438e760a3a11bc73b0e6a2912059c38301120a2c10682370f62090c02480b28f63182c3168007039d08de1458adb0706070c10680890ade2b0c82a8571046e069c7bf85a904011eae1068b4f1f151ea6191842e8f4b1e542a988a88e2f1c5438b80268db71b6c4ee40ad853218cc056465584ee195411082231b7d11be04680b488630b94237424186fa10c405482408d27199434947a380a6263c4b08c4513d51e863718aee8f3f1e7c39a873116491e7e5a8873f16511e6e39b873b164d1e662a0814907da0cec86484e7203604c2147c9cb0e6a28320e8c0852169073e106839b0b1a0654147820d073616343cc81d1039e065c121470793ee1cec4e146278b2e211a2e8c0df02090c86190816e84a71744186405380a6094a114c9d30e0e08a22c7c7530b1d156e602911480a7014c313855b07c630ac0c647658eca265222ec29708b91e661478f948ecf17d43b3478d86823042245c48b0d0b03b40788a288a1b1cec53e4295898a0a520d8c50d0361141e29488248a070dd43c6414d829a140a158c0e5056106c628381b0857b053434240118e2a004201cc0390579062e615818b07b11b562d886d48f2f026c4b6479392761cec4a547538dd21d4a3c4c60b000e063a3bcc5410676187427a47738962063a3b8cf7711c906f634381bc869700bc0d04271832a09c4280834a8d6b063c35340f981f2008a0ccc20d0d6a18840cc45058a0a3ad2304c1ab0ee5131e24185ed0212131c3044175829605d2070c35101c11db683f81c081f3084c83840f5873e03d407c821911b605a23b3c62b0d4d1d9606089f08ebf19942e586a6805b00b43ef42b18d6e0ac235ec6bd143919be102866f20491d560ff866f173d131e24184c68b270a542c947538dc6289a3a8c6e30dd226e2270c03f20d90f5622f8fff07aa13823a3c34121e11d0603981288e7b0a7c40387b48e73174c0134733804e0efc5db429f8a960a7a393c61d0d451a7e1c986e30a3119e6301841e8cc714e439086a30d9a1b1c0ca44fb89f63f322c2c3410b09186e1b586788c1f110c7eb86a4885f03b409e82b9085e1de22e2c1110e8d13e63bc84f9170916961cd87548b3f428c5b4455d8b9611aa2a2c62d0d4d121e24385a28a872e6c3ee451f8d9204c215bc51f20e50a3629984f484db02741fc85b106ea14cc3898397051a08341ac80d90c1e00440c0826d056d14862cf83308a3f142427d4503841a0e6c33144fb8baa11be849826e85730ae420943e787ce104a217c4f90ebd0af62d282bc88332ff447e8128881b103450d80f11469103607680ef15cd014e39c805313cd0f9e076832311810f0619e8aa880a71d040294373863e1032029c05304a50ae607688c082cb0ae40b24321822a044c52a429f822a1ba47c040af86e606ba029c053015e05f455f40fb8942007400b8bfd07cd02be057816f0e7214843b3811307261a7c07d405380a6189c2a284190c4e156c1ba83210e7215144a5852109f61e0c409869f0ab9014e2e28627078214e41e486bb0c620cec23785430a421ce45168b19028a03bc029851f1e8a10bc14f880088df189c39c86310676156c1e0853907921aec3cf894b13ee0c9c4d2443d822a296a20dc1150226254a1adc9990646272a190c29d0c250a5658e86e315ed08ae347833a81a71b8c06a40af8e7a11bc1298abf01a602bc21e8295073e151439c835b06420dd41d9817d12960dd419e822b0f0a2d0c3e3841b0c161fe4544832f0d762bf430a8aea86b705f439985450a420d6c3a940d381a61ce44bf4365863a0d9415180f114fd13fe0d582068733104c4b542158d42085421543218e2615640a5853907321f2430e868484130134100418b8b6616dc3fc40af8ab6062c2818751087a140c069855b0c361c9c0c3876507da1aec19d861d0c520dd43c683130a821c4c1cb85210e7206bc1978a5914a20c841c682a306ca02bc53886d901e2004410484fe8ecf1ce44b247658e7229223b0c36f065e23ca280c2930cb2235a136d005175502be14a8397010a140432c85ef040209bc1368063210a084c05781468a07156c0c5843d0a0611be237873913dd140e290873907261d8c28189b88eb70e6c8244501838e14022f6c6590bd9085610a826c8eab070c8158256839f00a40e7441988321ffc3a08739152a28b458a8755163110663a08739145a2b7420c8b148eab11bc11547538e72291227dc413067a2a321c5c111071613ea3a7c375035d10f621e8739132510f621e85210e791d1e18e88b88a8f044418e85468cf30cf404d8678883311bc20c443d887a1cf639c89e6887b)) (q (ReplayFast.packedGroup 6 0x27436483f9006e0ce449e823501de03f40aa869f0a8e26ac0ce81a3035a051454d419d84c60ce414b819c846b08444ec8037067224f41238b2b067a2a647198234848f276461582358e6e2cc208cc0cd12ae27643978b33006e0ce449e8835066a03f454f80ef023226ac19985530a8e276208cc3b7158a098c13b829b166e096c59740cd93b203343ff836f035e14e2066c95713560334095816f023226ac37489d90dea0c741978e96819b13941084037842200dc0668181149e08443e980cd030222bc04e86bb06ea1e143ac87fb0f02214c19c893d0ffe276453280ef0a5212ac43484fd09261d845258e11046a26ac0d78246846b1b9439b831d0e5a1c44328864f05f503363e982a313b21e047bb88e50e6e042c066876913550336108809d0d920fe411a80cd0bb604c415042a38fa60dd401b87811eee1da44d589d90e6e06bc4d14037806e2762123c73714cd00de247866d0546084415987850efa0ce4178837f020600dc4ec86450646091c1968e4a806f0acc108837f07f2027431490c90db2276415686af064613c4108837507f214cc30e8061072a155409e810b006e138a178c2a30e9e0bc218bc09308550bc610887811eee06045348211012e17aa151c50313560a8c19c893d06ce0acc3c287c70422276418b82f10bf60dfc1ed8b328bf7276428189ab04221e143e3877d067224f407686150c761aec04e85eb89ca2cd2281c9ab0f0a1f1c19c893d13b21afc30a43398a060842187c30f0672186a2b8c6330189153e39d89d88a83150437e87091ce5150673887031cf112e65428e3313450a363e98211097227644b88e330e6e0a3229cc5390e5e2cda29cc73713b112e610885390f1e12e229cc2110f060cf449e85038306276439d89bc8973025c272816e88bb2b844c58b2a86ff060c1bf445b81de215441a43db8bf602721e4c1311c350ed672b872b1cb50e3622d8e3886d30da472e432793860c9c4cc43699cbe0fc4727418d86761fe470d818c86cb13941ed42a5a11617aa138c39f04e10a26152823b831a014e14483650e6e08ec1ba82a1035e014a1b2c72f05110c564c5875d06d101be0378e0c8617014c38c841c80a7014c4e342c19d2e39340998d6c853f10ac16b418981260d720c3c0150a821c4c19d83e30c3a23f42158147061614720abc29f0f9e0622029c23b030e0a840ab87ff0d221ec4316817d08ba0e3416084b901fa1e044298053076a153c39686530ec21eaa160c17d06ea0a6c3094157854230ac1ba87b10f360a942b8845d05460c5407683670a5a055c3c287c705821aec1e48725097214e434883650511061e1508ecf0476061c0b380530f45061e281832f02ce0a940c342fb8b360bea31ac21321ee0254135884f1f2219e2311d03d08a916de71683f11c4d15ee398873714f915d652286c1147915262bd8ab08a4b1e8457645238d1a2b1c09445118bfa168433244a78542123c39f89ca8917122c3428a16892b0cbc16d42fd929a1cbc4a5421b8402081c17e821a891f1cdc15040018b920002244c5ef0e9910be7a78f3307e23d5a1d7c645020611e434d8e4a86331aa44e58319137100463928fa7002218da0d6c635075d006e2178697035a006a0e7c1cf07d1112e7928ddd08663c5a1d3c5b7074d10be34b8f2b07e635ea0e8c1d1004d105e1918bbc880b112c7c043c1843e37c2150c79f051a258c0c082a086c710bc27b82b8851b0a342478a0a8617125424e8104851b0a34150c36313910a36146879f0aa60a840b7811314120c8c3718183085e2522150c79f082e2824146879f080a26dc1e0839506460d9c3cf809d0a660dd415984a3130e22e40e990c90542042c030832d06150a363cf89a31412154c1c9836313920a344db848f14160274368848913ea25240778546891f1cbc50444898f3e0d8c0c189c8851b0d8c4e48a0913461e7c397818304c6282c4a482770a6602743e486d10c1627d434f816f052e25f40a2828d0c46279430d820b065110e62998522882f060c4a443c189ca27d21b1c73b14110d5e1b1854886530a44194873713250ca6148829d13210bae39b82888493044c08a8a56818b12143534005800a03141ab8345000e182c12442a582fa18b43d885710aa6014c288426d8b5a16cc353423d9ec637ec2198f3e803f105c022911a80030bac355801f0dd600044218a3b20950516152839506521bbc3b7405d86f61c9435d843913920604136805d14da2d1c34f8b4480bb06041e081450a5203bc02e80ef0a520e4c11e816e80bb29cc02e8a6a878306041e08183141d0f061e0869f0306290a1e0c183147d09b60c08a6f16822d245a586e304da060c51c426d9676025c622878f15961e0c13683c088730dec39286bb1f4e182c389855509d212240c189f513ae27944f683c50a4a11b421c87ed0ff610dc07789488913182c2448bd316262c5c5888b090a4a11b41e28439198e1fb43fd84a710d210dc2478a2b01d21474273827880a7014c2ba47b180a626d23d5c053131d1e7e0298a028f37014c4f1447f80a611fa23ec05308f91a4602989f28c5b014c4b0457180a6268225cc05312f511760298946876b014c4f5428980a6281211dc053140d084602989d4834f01cc0328420823f073c2104089851602241088adb0f56069c1be8371183608347c2811f0705) (ReplayFast.packedGroup 6 0x3c4c6b4835b1e4510766b283331e290cde75583391d39051619c8f4a81db044c2a6814501da0c8c38e87a9066e1dec37e8b64851b1cdc14642759b2e3b441e6827486b30d647a64417866a0d6c6c444139ebe0ce46c64407866a0d6c6c243718aea28820c4c1890a390d6679883391b0107865f381e085eb1ab45a941d5867e445a010c37100420d6410681d505e90fde3978af885f309a417c43f58a3e0c2a1f9c18101a10fc62e182ed0dfe1aac3758843147600621f7c01905da43ca1f3c47105410f860ae890087b7002c88d43d78ac6014a1e5c72f12990f1e0c18052878b1cbc4b243bf929e25fc34f8976876f0094602856c874f060c49a415b941a279c4a589f702b625fa17cc65705f10e3e1b587c286ff1ab439c437987de17921b6c3ef08fd0da61f7847c86c30fbc1e5407b87de17a201bc07b006d0d6e1fa803686af0f1c01b435388da00da19cc3f3006d0cd61f8803680f301e401b433387ee00da110cfcb04410a962e182a481c30d24070431b86de12520d8c51b036102ce14c80b2862f137c2e6401f8b5a007a185c43900a5038632080e0842b024410a42fb8e2e0d4a17cc717071d0bc63b2896685d703b408883e709ee185a171cfa706361c82138c01b09d213941ec425f841a0dc41cb835c84b7181c28e41879d4200dc1f98d58820f097c49b40fb8b9614cc325855f09d617e4345872108a212cc89f405d8a66192c2af838105d6017420385cf0bf21de43cc84070b9e30cc3068fcc81ef0d6c07ac31f064a269202ec2eb07da0cec299864b0abe1c4c02e84e90bee17c407a863f0ad616242ff80fb0a3903d629983ed0676165c80d838105c614cc19d862509ea0bc202ec33b01ea0bac27881830a66192c2af805d0082020c07b85ef094d03de19d85f90c621de40c340f58d16157202ec18300ba0d84253405d8ac6157c0c1833b07da0bac1dc8037020e03dc07a8d63074a09c417583ed06760e040c185330c96157c02e86d903a6096c80d879908562d7c619405d8a661b2402e861d077d03de07a8533027216ec25386990c3a0efc2f780f720360bc65af842a820f0bac1f684f106760e040c1855f0a661c4c17881070c3a17bc07b848904720cc424d86b12036138c17c831706b9041e083846a85e338cc25342eb87da0cec1c0855f0e2612fc25b82e389ce30ca170c42512c903fe00e80fe856f074c21542a389d6423c25f803721220da214dd0c91f990a5e07a8036851b1cfc530428988ee00da138c6890cea3d2a12dc9a306460c7c592423b87262ef2117cee3074e0f72066c33b0199088689e914b04d5067629d8b7082f309b41f0414b8ea205ba01ec667044a00f42ab830a807b052c112819d08ae18cc01e80370906199c110830b073e05fc60281791f7205ec27088c684430a4c2f6414b833a112422c862b007a00dc0a58559052608820bec62b02fa0422112c18100a5088624185ed02fa131a0e6c5ed1f7106e66b38e930266391a0cec03d006e120c14985a282fb1c5c5c841798a2e14dc058411d839a04746e082211bdd047610f82231da903263a58108807b00f40298181066202be30c8198807b00f40298181063100f60298123030202bc01e80c907de020c88a804508be031e3178198815f048c149803d01920fbc0b8817900a60604298817f018e05f40cc87130c5e18643908663015e284c08e84f083330664506873b139906663978735139505f606483ef0c1d031e1f7860f01e902be06380c907de0e7c0a5804b08aa21bc0118695093a126424f80af0b5a143a091c48500a5047628284e2815f359c0ce8f18807b02bc01e818107de13ca01ec319015e0fbc14982b702de0e7c0a580530aae121437a875102f6038429b817d025a020c071811d06623d3c01e826b0686048a01ec1e5007a1ad4217417d815e0e7c029855702f60a4c070816f0ea21bd424283ef056e0194038811d04d60cc41a18f4f0247360c1f783f707e63d5c79981f1226a4314171411d815e0fbc1cf80530aae1bd43a8817b079a3c82057c293015e05fc0be83e3083902be0578501073e21b409183ef09f6042c21680530302121418c811d1036020c88a80ad008a010c22f862f0212096c11282e104d61b2c0f382971dfa0a240dc8f19043e08bc6e8411d890a14c40c08501073e21b409183ef09f60474085855902960a342fa82710e2e126c28e8429004602b407a8efd08aa066207ac0f51e3106661eb8839031e195449a897f12de0d5c4bb40f59ed23c42057c0f50662060405740f586260e7c436810b0296066419780f50476186427282fd152e22e43834297926a26044bb836d11710a36242801b007a135435a422f8b4e0fc46f68f05043e08ba144c5b71c55096e27283ae848f09b488d407380e6383200dc421003600da11ac3c5006d014e02989c68423133c27e84cc835b0cc40ff40af85d60a8414480af047505961bc8164833b0fdc78d41198962130201bc54f006e26f2066cfa9020500de108818113b2046401b8c2b091d00de4ab819d042204640d6809d07f2033401b8339127a15ac22e86670a5a0cf420984b8835b04640d180cd006e0ce449e81ad08ba14b4209899a835b04640d18957033b0a344e7414581da105a08cc037067224f408c852f13b50466066866d15c90336066895702320e4c2a9821113b2)))) (q (q (q (ReplayFast.packedGroup 6 0x53425d84b1088e000c0c68f5d1be61c6c11182a1073226540ea86688067065c8628e630b5a33d467981f9211e01141e78f0b1eba1f742168623029a1a247178df30006021c11180330e3602820e0cf5703820f5c7a783351e6507060e080451eae423c1eb83df20623ba42ca80031e9e3d7433d84831e421c3481280831d52019c1528ef28907011477480031e9e19ec0fa824705410f7e0e080450fba3d5c1eb84bd1cc6423c7a78f5d1c5e1a0c2cc870907be3aa409a8f2103ea078c7858ef30b86314a0e0cf5707ae06466c183331e9d050e7a78d8306723cca087c747066104364e9814313a601d418640c381860434087876c818706442c3857f0f5a1dd40e081110185049e563866b024d120624a8c2688831cbc52d43dd84da0f72218ce530666352220ec1c7019900e63558038882f3d3479883351ea910466a98d51066a35521fccd8f082e35d201cc6ff00710fce1a981828793080c10382930f5d014e1e48052878b120c029439b9f56014a1c1c3f300a503ee07d805280bb0174029437d9dca014a1bbce7500a50d962b8805284e309c402942a38546014a180c36500a5073e0e78052818b0314029411f823e014a158c48700a509e613c8052813b0274029428b9866014a144c3f900a50996719805284833ecc029422f8aaa014a113c4e900a508862ab805282ff05fc02942198902014a106c56100a5072629a8052838f14cc02941a98a62014a0cbc55f00a5064e2e78430829b1dcc77440e381c605346c583351b2105361ad83391ec5038e79f8d7706663cea054c09b12750246530872f14c5018e28e84b50ba1004602980110a6a19f40e181c500c614f4048855501c621442c487150152139415e81048153014c38a85890aaa14f41be853518660af405440e380a602440318e330022071433e837d09ca05343228ac701520414619409180a6018c29e801106fa024432481db03b2158c0e783c48123014c0088063012205fc0e1812b038a0df405480531c66038c0a6c1c7032e211c0ed81a90325038e24f82af0d72039c25f86448123070c37a406380a600440e381c5038619f41e3837d041a05fc0a483ab0662018c04885130a2a0d7413286c5093a038c24f86fb02990246029817f078e0a2c00881c3038e071433e837d0a6a024486e872506ed0246029833107560df429a8149012204ac408855518660ddc38984408123014c0a6855509c613a404185ae80c7014c00881c3078e0cc41d581c7038a0a2c1be820d02fe14d40a4834906aa0ac418080630df20a24054863501220862031c0530cfa0df40bf8c330a1602a415786f3029a13942b184e900c6020c1df841c829b01ac0b740a5878e0662008c3c700220662031c56909ae211a008c011078e13b41988063014a014c020837d029213942748083002e1834619805d044e0cea052c053078e0cc41d5817f02de04ac37a806a80c7014c00883c7066213b40a4805d00c501ae3a8841b1d2d018e14582048023014c255814d07360524106837d0a6a19f41c1806b0022014c0a6867d07062b6c276828b06fa38cc0a4820d0736163424a8221109a0c34052822f06fa018a052c1f10b96189a031c05300c602940e4422f80a60df412081f103de02962b180530036047c117406b80a601ac20884e5014906060c08182896740dc3ce44ab878e022429e8376893313ac029449589ca014a1e2d13d00350efe22e85f8875317d42a2438b8ebe1a8a1b5c8410016431a18ac42b096d09fe13f875485d71a94004801a84530a4c0e1866f04510aa62bd8a790e5e29ea144c67d038a008a129c4910899060614482a082b7424c3a18fcc82a3054412985f882a311747c940d993121b54353402180421cc4150818301b21cbc0c0805281b30a7402983d70aa61cbc4dc853f07161da44fb89a50f1e1e54272878310ae05bc37a833d0f6a0aa41cc86470d461a94310848880431cc41508225078a0e4c3978053053a098c0c1852d02a226942978c2f0f0205bc7bb84e513ee056c18a80d90c1600841d44181830225920c1c183133a0efc4df83c7127e12544ac805313ce1cbc39b89e905421ffc719829d13be25cc131836b0b8a26b20c1c9e703061cec4df418393ce123c029849512b2279c0c1893f093227a41ba82eb035e26b224cc72f13cd12560298181137e0efe39d89e6874f240488f439992fe0d9c39d896e86cf014c0c1805306ce26040c0894f0726154c076816f013a1aec4bf89350e6e0a8414e8c2b09d225cc272852d12ee03bc11a854710d225b440082630f160e621b3c72f12fd03b624a896f01da014c0c083be81db25fc24a896f01da25ac3ff872f130103b602983a706ce014c0768181129d125639d897e89272704242c73b13dd120e71988ca88ff1e5c49c447d93d2253404d898088ef12dc1f643bda22a0ef2238c4910a96044c04b8791100a132212dc18904b510962128f48868b00ec41082559f4a3f8c12a836085870d141a1833f04020b0c102446d9e5a3d4419a8f48828b05146c3445d88ba014a235c33f189911762fa82a10e6216a42d58e1b0bea0a8422cc7371419115e01290248873075447943ef8b920fba217c7231ae105160a28f3687c3014c27283e080031c0400044259e5a0ce46be44218d4a01bc00d405780ae0e2220ec421083a0ce419a8d6a8843) (ReplayFast.packedGroup 6 0x19c422b82ab0a86111c20d43359bd637b419a8dde833b09941f68381171e06720a6c60b0306108c1cc814d013a01743c9833d0a5a10fa22ec3f301b910f62058745087a29da22ac109051e1e2426143d18c5e0f42229c22504c641e2226c6e305c1101e17586a688030f5c02a43e984f206121d6c3ad08010846576811302ce14942038791100a08420ebc11f0b6a075c5128fb120c109fe2d0827e86930a74197872906910f76112854286d70154221807886930a741b783b306920b3c45e81f320c6015215dc38507d20f741b582ba8713117403c434b8b3a0d2a1bfc5c300b61e74852838886e316c41bf42f5831a0e6c17a4337838e114a16fc3710dae1af450f40dd81ba089424940dd92b60cdc4f7873b13820b7c61580dc888f0cb40864333844a04aa173cd431c560ce471342d981521cec39a83c508f90a563818018851f126c24b84f0836b29f439a8a6081ff2a8c1cc40bf8e76259205cc115088101661468a5e808f011c07f80b880570ccc113802b1d0e167405f83790b8601620cdd18306d100ae03b802b1d720ccc05f870900f502fe19980bf00623a841fd8ea8817f209c8438333044e0e2402d80599d1644f4754402b9ab20ccc24c85e10b7202fc1698645005601240cd81b30006099433d82a08057356419984991b7600ac02c83c7020611e471d405986620b9c0eb8e8b00b6170c02c40bf9d660ccc24c8e97027238ec16c80bf0205055e5118a2d02ae1cf41478737036a191c1cd830b0d9228ac2ef8130827b124429480ef089a12a4400877f027a04544d44253852a094c3a944258ad2126470a4059a0ce433202bc0310712015c02c8e0a8413020410444138b422eec378441188ce3892205c0d508d229d2203c8e514a5025e1c987a5012d0b16162810285bb16240428ec306820b721fac73b0153060c054896e87e33e9c0c68e7d0f190fbe0d4846087cf0d645f083e19eaa36041998f4c87bf1cd428641a183423fac1bc435187e60d421edce7d03ce16141bb43d582461c2c20b43cf80360a5c385870508ba0d647d6814286a312141a8895b044a27021dfc3f507350d4619b822109260b7e4a08351038e0b7c1ba86db0f023ddc47281af135d0d4601089f0866f0f1c24942218542088439b89ee84430f9c0c140198b82178c81b801882c708840bd4155892203bc0aa852902c509be0fc81e70a8609ba124c24916020444539404d81b6013401142ab85563a8a180c2351e510aae1558e9885db14dc095817f01750aae19a8ea4854b39dc75b81331b310a6e35386a50ce209b42eb8717031e190a13ace5f1a960ccc72e419183223d5a062c29d018909ae2228bd280f301e472e425d8e8204ac155852a84b3104419b835b06663a6a127cc2b05be02da122c94b00422832091c1231e31088e1118e20806f00dc781422388ce3c220a6c5ff0c85048e78883351e35045e0e3864a819719141ac40b18e8e0dda04cc3310dda122201bcf010672358a01ac03507ae109405880cb218a39846748099032e045c01b8f07027207dc78e403784ee04740f88036823b091408e8398822f012c8638be10232115206ec72f13e1032e01a8d7c81870cbc0cc40bf878e03da058c3d7006a35f47a483331ea100de09c8f1c806b0f5c01b8035080e104a051c027092a0a6435180a30c8a1a341a4835104d60e2a051c299034a11cc3324037841a02c405183d71fae00546138035013200dc24a82d7085616242bc860305c6017c35140b181463f5c2e782e5212600d41e1812308be3dc4043800b002a066414e83c7071606fc05840a38b9e0efa043c00b002a0cec0d180b080bf0a740cc403796fe0ce467e4035806e00d402f80cb010e028c8498ef9013206dc2018eb1000600643d38fe3017e08bc26884950266115441c8e6f1bf23b9c205802b0b2a15dc0d08fcd0566183205fc1b71d6202fc25e81331cdd028e0518087806a032c79e917b1d3e030c01a8f3d0b9e00dc0438123077d021e01a8f3d1fae309c01b83e108bd00de01a805f0196424c0438f3d1dda173c6138fd722f60b9400a8e2901ba10ac3018036818704cc72a4087895e0c040058fcd0aee12541ec405f9a1a33442d6805e806f3d0412c85c71d3e016401b813301863954043825d1bc5037604c820d05ad032e01a8d731b1a028e2d68c271fae002c24a911a806b028c6b980cb092a12b40658495107235742ce84db1aae136400184d1045e13145bf809908aa350484980351ac200643d38fe303420acc1f88d9521720a6a065c3851ac20f5c05f8d85097636542848d45036e100c7688d570006364c17686ff04b2119c57d82751591028e19980a301960f5c05f84bd1cce04cc0db8eac81970ccc26284d909b6000c1eb8ead0266424c7338ef50e061dac1f786ab1ec902fe7e790730aee0f6a051c33307ae3cd2050c41507c901e672f83351c9d01464258002806707048628e631e9e00cc6c18079026604e47548f2103ca07dc78586891de63d3c0198d83032e431467a8cf31e160284717817100a2431c5f0814d092a12ec2588447000604ac31c8df301ba0f542e58f5a80a34314731804b00a200946f98edb092a087c41e842d0196028c89b40a19e163bcc7a780a1009601446f98edb010e0a8405f811700061a2c7ad40a19e163bcc12780bd218a33d467990c717c2)) (q (ReplayFast.packedGroup 6 0x86610c83d280bb052402e42478526131a121c3d70bd908f62c182dc845f0f5c136418b8422062a116c3d70ce108a61eb86a2844306a47b8421d87ae1a9a10ac3d70d49084614e828907ae027436384bb0b62187424482eb09321a9424a909701a5083e0cb8149014a1c4c23d409187be02420f6c73b1195074614881c3087106f655181b2830f040c16a830a829f069c8344051829e0622001c16f0836014414e812b0dea0ec474b800907ae3abc0018a79168e311419440038cfe19cc34180031d6e1b7475940518dea04ac1eb8eaf1d1e061c2168051037a3aa46138ed1080106f67478eaf00a2199c1d1836d0bee1fd420087c103da0934143405185421a1c33b86811d66014475b418782561bd40c381bc839f083c0bc84d700161b0a0dece8f1d5e3acc34382a10802060c0f6824d078e07446dd8433037a3a840e78e8683db1b7c2ea8ea883a315bc7068ea8830f1bd40958eaf04423abc2fb829d1d520aec10e8186822326e40888964839b0f2c12241c18c5e0ddc10a901a83770f342848162836b0f5c11381cc82f30f5c0bc41b19dae092a0d0c3d70d39067637289b082cb07240b2416b948a03bc5a6415b9396252c21a89f681830b8439d80c112a905462bb85cb0baa09c206ac72f1329030606089848173044c05c80d48287020403f8022825f169c12a41178656040a080c00702f90366169830a819b1cd439d8b0681630cc436c80b0810f037478c84111e3d01562ce81a080a7170c17484b320e9011e3dd816a8013011c24787050e5e014c043831d064603341138997051218a430e809d077e1b2424483d700aa174c00481c0819b1cbc4dd408786260a741ca826307660dd419189a680a70164023c48f0e1e1c2c0298047019a014c37a870f0e16011c14e82250646098c397821114a5011e0238289013a036473e8400808f0c4c08083250646011c2fb8499022e44ac2ec83d70d5a37f435280610e3e152436c86f50e2603747a38ce31ea6119c0438e2c822f0fb41858103091639c2043c22d09961d6c06840478dea09940e383d709e21ffc56a8a83010e0fb40c68377142e1874621809b1eaa37c42448425008e13ba043c4bb225639f42ec8086820318bc17780618d5a0f5c6fe8e7d0d39014e38787050202045c3858325063a014c1d58619077e2bc42f78060822f09941898225053a30ac1ba831d078e0ecc05b8395066605bc4d6847f083636ea080c101022e05bc18e8323044a1cbc14e89a704c6110434f8afe822f0404385870506260c9418e832307ee1cbc56f8b1f163615442a58abd0722045c0bf8465145e042c0ce41178a32298a080c0cd0e0a0c4c112829d02020e541d983410f1a1264019c3d70a56115c0194101863a05bc112870b0e0a1c3c199844102263acc75c84bf1c763aa409c821d1ab10336192872f139900ce019814280a70f5c19183250626071c02986190c5e0bbc1f186f715b2285c1a0833f0f1a152c184810b0396067456b86cd03a2109c7b883d1079a00ca029c323064a0c4c029806115aa2c3c3ff83bf161a072c34f8ffd073a2972029c3130bee033408b81c707ae13c42f781d105ba187402983f109760fac0a140cd83da087408b83d70bde07e40e88cf301f61c9a030c265038e1c4c1eb8f6b00c21ffc07b406189e2018475981351ce604bc11e815d020101860cb8d1504c201846c881391ce642f4097823c80c3105411e803f08dd016618c873706460c94382870f062603344d182430e26071c1cd837b00b21bbc0d880610c02132c0c2822f0292134c28e40598aa22aec0a8817f00b1054611387ff162e28ac077830b073616c40a881c11ce6136c480815a82a30544092805980b2311458940cd8e5e0c8c1928705062612540dd8ad715be089c13280cd036a08a4305862f17a61a648948ad5000e08d402e848b02060ed2114c1c706763e9c50b835f0f1a20d408581250f021dc452640cd844e0f5c0e384950dda1bbc26c813106760b8c06682f509160e220ddc22706261c2c14086ef077e06ec37683d7092a136426e822917a2091a114c2810dde0efc189870b03760f5c11484d9092a092420b42818e5e0c9438281b50bde0efc4e64247848e0f82124cfad0af21a4a123c3d7082e182441c824703be0e1a0ddc3d7092a17dc2b284d909ba06ec0f981e7070d06ee1e78bdf07cd06d618982270382136c8ab402d873a00b4232419d880a141a06cc5fd06e1034e1eb808789e2006c04380d308ae0aac0dd816f08460614089819d036a11747a380d9087a0c8206cc01b0e1e1c0c38481230382105c0fa832b0d5a1a9c35280d90ba604c20ddc01b01a6115c15581bb02de044c02cc28d14f21cec02c41bb8376021c06984f10036115c551832d05562e3c09183c7066a04d44658079097e0f520ddc0d300360a0415582490e6e102a069c2250036021c0bf86e701a60cd40dd82a387ea232a0ddc4830035034e11284a6810f021c112801b087e129a043c16f0036115c155843f02260aa400d84570556065c27880870376061404e82a3026a048c19686f501a607020ddc1bb028d021e0d18713222a021c2ad8449029211da241c42308c309940cc443f88c210fc0bf84738ab60d9614c8364887f108c0c283e3087d11a61d58331024511861eb845f0c5e10fe0cc842387ae05bc14e8401044a) (ReplayFast.packedGroup 6 0x46428e842708a2066201ec01f184e0a7406e817f05320f5c05b83f3054637aa01ac0010e0d007e14e8001092a1c1a002c62f05de18640d090c90cc900061eb804100020014021801f053207e40fb8699052e002401a845f06a2232c6f540358002007c021804f00820a740c283d7000a07e40fb829705260a6460290ed0c9a0c6200fc04f0086001400085ef0082128c1eb820d00b201a428984270912007c22f8229006a00f40c28c2b0cca1d8434d80ca807b065c332803d024a2e2201ac00500b20f5c00f845f000217bc027820d00d210a402081fb03e6156c01f8edf106611ac0b48184803f065c02c80010bde0014027820d00d2037428980430bea010425183d70d1618bc3198449003e0e6400c803509c63eb404c83a703f607cc1ee82cf0362088c34d83c08133065c02c862f000217d425185ef000a013c10680690a26010c01a84e31f5a007c00c822507ae0d6434d8761065e0e0c1e7803785c20b9a01ac01f00b200042f78005009e0834034868b0032089406e842900860f5c7c3803505ce119c6bf83391e5d00d602784dd003e016400085ef000a083403484270032089431784890082128c1d381fb03e601941678034803f0164317819900021a2c021804109460f5c112801f074e07ec0f981e707ba09bc04382cf1cba0afc00480f2803f016400085ef000a013c10680690d161124319862f00860f5c01b83d7008600140a280011bd60e6410f824b03e2076c13e8eef04a2007a03cc199003e1d8434d4069832e0f5c1be860b0201016606e83f3008600141eb83010305013e25184f08087128c2788043000a00042f7804109460f5c06e8fd7215645ec1f98901030608d42174043800a000402083d71fae010c22f8221180a09942f782e5212617d41eb84030145010e251804100023f5c48085ef05ca037434c86dd0c5e064c0cc822505fa007c329804f05c2010a027c72f0ca60bc4021c0ef1c05007e06a8992800b00042518be100163f5c25184f10946000441e804117c22fc40258489003e010c0c28125015e128c000883d003e2f845f8804b0912010c19883ab0009010e005800f044a062c154812909ba00d63228126803f065c00084a3107a2fc4025848917c202b400f88390bde17d438b83d700860a740c581e109e20a3c06484e3006a0a4404f876106ce1a6c32e40438946000441e8bf10086012e1eb84270c3e0fba021c4a3000220f40578001091201040c284a300860794198839d055a0c4404c84f08087065c0208185094600045f0800507560e74156817b05e628c2002c4a300022f8402780410506391a000c1970082128c00283a7000220e41f280eb07fe0114812911b1dd2020c3ee85770af2031400b8185081e058c332839d059a0cc41d580868003037402084a3000a0e9c1eb866700020fcc02180791ca239947e89093036e0d5c7368e43052a38e2021c041000a000437384a301e2012c02181c70e2613c402e90ab00d201642c08083117e003414f405d87ae0cd408388cb0012048c39d832f0151010e00080ef0082012c49a8043000a1b9c25183d717922f94855846d066a060c308847c8097010c020800500021b9c25183a704ca02cc3229083034a0c6c02e4043800203bc0788041000a1b9c06e83f309460e9c1eb8043053209940cf840d05be08d479c404389460f5c06e800107e6010400286e7074e1294083830b0692012a000c041094600141eb847308be18bc31980ab215601a47e89093212217545e480830802010c2628041094600141d3807707ae08dc00c805d152e092c7358e431cda00040a040ab87ae0104002847308be18bc25183a700f201742008283053a0cbc3b0836f07662db4231405d81de08da02cd0a10801012e23e88cb0e8a02a2002c1970082128c1eb8005009603741f98353041a13c41b28059043a09240f0862f0332017432c876102fa191408182830d3609ac1558e0508620fe40ac8e7080bb0f5c1408b6d189220e420340598946012c14e82930d1e2db40cc8aa504d9012e0028401034200660638350800b128c00c8005080206840638bd2800b0064251800504d6180c02c821d0bae17ca002c4a3000a0874149804a800b065c278820d10720f5c774868f17a6002c0028c4902f9012e251821d053a22fc0cb83d7041a13c402e86650af244fc1ec911b0096141202ec57702a2446c02583ee80b3006402084a310720804149860307ae316434780350cca2db42bb85d304da446c0c88bc9009e0f8413a871b0dfa05aa00cc1970082128c1eb801b041a13c426880590a36424c00c9089227e002c6258365180a117c347862f040a08040cc832f173d00661eb801b2126128c27884db04b2136407180190e563d8200cc3d70cce1c0c02e835706b600646af405d87ae1cac79b40598036016467c8cf705ad016602c82d716ea0d6c663405996ee0d6c66440418946029413283e307da0cec278805d0c3a010423a81970e2607240a482d71ece0af42739093001a167c0a3404187ae0f8c02e83ed067616c427880ab04ca0e040bf83c7039209c402083bd0fba2e3c00b8147214609cc09182c906a201641708e2a85570f5c1b542a9853a114a148c3d707150a362d38344850f0f5c210428187ae1b7a097c03b025d09b60e382e2810f0f5c043425587ae0ea2124c3d70ecd))) (q (q (ReplayFast.packedGroup 6 0xfec2fb8253006a00cc39d8156806b000400c86f50042105414e84990736107419882c0805f0a741e1813d00020fec017803303320cec4a54033800217dc14e8331082a0a641a6820307860fec14984990d1e15a4043806d1f7e432402f829d0c5e0fb4129801f1bb900be14e83c3027a000424c85f7005e1a3c2b480330c5e0efc1dc85df04a6007c0ee8ddc806708dc0bf803304f100be1cd8198805b0a7418c402180420a4c00084990bee00b4213800500bd00b601083d706fa18bc02f4021832e006414e816f053208340008499005a02dc5fe817f02c2057401781df03ea07ac0a1808d006e1e6401a8021061a0eac035403585260a6400085f7177600d201fc19706aa164201bc197054e0b6a017c293053200b405b817f0cbe006414e816f000217dc017803f0226382c0608036807f05fc01f4037800217dc1eb86671aaa3aac74e819b00ad00be0168299016e05740bf8019053a05bc1068001093200bc2de85c10b7e00dc04b8090806f0fb4115912b054900be1498299016e05fc32f815d02de00bc01b83d7053202dc0ae8573000217dc00d829302fe197c333804f0b360de44108827210e01146a380311bfd01160cb8299016e0a4c0bf865f17fa23f414e88bf000204bc31e8045009202d4046851d179a3ee2027cd511d2204e471a402f87ae0c4c0ee81e9006e013c74d8d511c1239fc71a8c25005e01f4744859d005e000402d837f0e060ad2027c0010cce166c1bc8821104e421c022812f047600fa022c3d70496353c7038031806201f201bc113007d00b602f80370032000424c85f707ae199c01f817f003e00b4022804f1b6236e46db8db31a6a07740f4859b006236bc6d685c306f208fc02a828d02be0e32027c001093217dc0278d3f1bae04cc0c38daa809f05bc08a80010bee0f5c00d866700a601ec3818709009e0de42cd8de91826379a027c2930b7a170c1df804f020607746d081331a6d014e1498821103e3f8c3309075009e07740f48d371b7a04cc1a5815f1b41013e69c8dc702661ebc0e58da3077e040a022c00103ea10246e9402d800217dc3338009005a04d409c8db91b6634d403d81eb104204bc6d6402d862605fc14e8001093200b41bb830b06820cfc08183ab060e077c022402d862605fc14c8001093217dc0168409008a040c13983bf0bba080a022cd33026e367a016c313000217dc1eb801b03be00b46cf8da11b5636942cd8052805b05fc00c8001093217dc081841d077e1b2434785df005a1bd201fc29d017e255201bc019053a05bc14c8001093217dc1eb81670a9a044c1c9818502da051c1f6879101d209cc3be8805177a04ec189800900ee006c10183c9039613243bc849115d60c7c58c403596da0682019c0e904760242010c0010bee104c6fe81a08033089c000c001007e006424a89f90e5e27da00cc035044a010c0cb8033006a0084112845709e206a41e38019154606bc19685270ab60d1c7f2878d0096019c0e5912b0522447c22a4033832e00d401084f102de006412483c7044a0f5c0278aa3035e0cb41ca826303c20d041a380370a560edc012804b037a08cc39981fd023a074424b8305031e00cc22682e6806f065c01a804f035e0d1c01083d700322a8c0f0832d09e206a411285271fca1e341c281cb0de21acc02285890a3a03440048291088a00da027c035008308940214021806a0f1c1128041016e2a8c01084950085010601a8021092a089400c8041070a010c196839504ba3f92020c0350042125411280410087052c0014041806a0f1c01f824503062a8c1968399039a002404d8dd2804300fc01a83c7000227e40108942807f00fc2f783bf006a00641ba8a8900020894108895d18560f1c0c1894313ee26c44cf852d033a0e4c590403f803200d410a8289031630ac1eb803f1ece003400a90890106006a01fc197003200d4144860b000e08442788629013a0f1c0e3824f031630ac132871305ae406c84a805c806b065c00c83d7117e08340218035042a08740cc87130c5218bc020801b007e1a8428e828f032a1b8201fc03500860104069803f003208740cc862f04ca02dc0c283d70c9a11a4159805c8083065c00c8035043a06643178713045a083445f83371dc612c42274035833200d445f801901f60164114804f0216010202cc0fb0c5e08a2027c199032e00fc1eb80350bde17d438b8043041a22fc132861d026202dc0428497047a147402781fb0732060c3c9814d013637ac19c8d3a809f0f5c01a84950dea17bc1df804307b603dc022c1b9097a0a5a021c0010e0e12040cb803f030a006410a85d50886305c0bd839f05010106020803f092a1ffc0b780430f2603dc371836280871cec4cc4041807e00044fb89cb129612543ff80f502de269415c837309ee13e200cc29d0032061401fc20f006900f6149829d053209dc076818301ee1e4c19e87870f660e3c187820b1309007e14e829905b100660cb829d003e22fc278803d003241cc7e78ed10376160400a81a1067e0d3c02f862f062a0dda00cc197007a007c14e829301a644d400c86e1008a40940bd833f06ee066200cc03d003e0a74069913502fe0f5c1f0803f1c2a00640cc8deb1e8e18bc38483c4807f007c14e803d01a644d40c68198807b065c00f829d09e2083445f83d70bea17bc34c8717007a) (ReplayFast.packedGroup 6 0x5400085f7003e08b40018021158612640078179042a00641eb80cf050204342e98041008500b61df81310206127c83d4021832e007c0018001002a003c00b801d0562182c00385f7045a0834052871304ca0e045fe828b02ca10ac0314015800217dc00f821509320ac41168003002a01240168021005e043419585110cca43241f6402f805a05fc00a80d0805b008400a8003003e0004158860b000e17dc10a820d00321264025802f0d4200fc027832d03c606141ce802d0621013e00084990032083400f82b10c16001c00185f7042a008401786a1007e08b40278185073a0eec183404f8042000c0248001005e007c15885f7045a0854544826306ea09fa017c0010bee007c1168215005e111c0c2404b8042000c00085f7003e085415883d7009600bc0c2832d15123f94103837503ad012e0cb80030092008400a801f00020ac430580070bee0854116820d003212641eb806f0d420a1c08f83c3045e411487e82070436190c1df832d0bce05bc00084990bee060c1cc84790f26150404d815513ed01260108aa308c1011600085f704120412010c02104ca01040cc4021802a000c00f8001056217dc10a8511002a000c00085f7003e0854158849907ae18a40e780210f5e1ddc00d40218006000424c85f7003e085400a82b10c52073c00c83d70cce008419f837700820e840bf8177016e0114198858b05660efc36480d90b7a175420380d71d7a011e02a82a31bd9011600180210002005402083a102fe02dc24c85f7003e08541588629039e006437a83d70087060c0a583190895010600c80408043000400f82b1002a17dc10a820d0032126401081630086065c389860b000e00042fb818507da0e04022875503fe081436482cb02861284028404587020fb43898331058e162c1ae8605028d00860018001093217dc00f8215002a0ac431481cf0e26182c003822d041a006404786a1050e00fc040835d189e0dec1ba81ac802b065c001801f00020ac430580070bee08b410a820d0486005413487490776008413283bf0c5204c40e0875505f60dd408740218002126400c820d003e0ac43058007000600543a4803f0bee085411683bb04d200841888089082500860cb801902de000424c820d003e0ac43058007000600543a4803f0bee085411683bb017a00845f5820103fe01dc0408313081e011c04880398032010a010c0010bee085411683bb04d2090c158860b000e095411882f90e2e07fc12f8330802b065c00f80010486000c158860b000e17dc1168215041a00640108409036a44f400a81d5040a080421580290b6a0bec28e81950b4a1abc1bb8bbb037e1482010c035000600640108265011205bc37a8044806b065c2b34021803e000412180030562182c003820d0042169401c8049077e04c401a83ab06621d447904049832e00e400180010bee007c11682b109320f5c5f286430b66006c040840f01720004126849900f23a9a022c0b90ea23aa201ac1970e260e5c04e8375006900e600c816e806b1abc246825a8043065c00f80010486000c2fb822d0562006437a84130a4e00bc11c81848007007c00085f70006006420482b10c5e196c01081b5227a002c1008b9f00671d840cc4021803e00042fb82150baa08b43324003803e000415885f7045a085400c8021000600cc31780010bee00d401c807503fd00e60cc8037844a0cb40214035800217dc1eb801b0c5e07bc0ec830d00820662019c001003e0ac4317865b0bee1054019803504020814061834c806b065c00082b10c5e092432d860b000e17dc116821507ae0a6c24f841e8067000424c801f056210542fb8019042a08b40198c490cc900ce0cb80290f122db4250402b800217dc10282c305a20cbc75d4003832e008400085f70432007c124865b0562182c0038215041a126412182470e2e00ac28e849f081e000c20a856900660804102834d05a21d841f4403384ce071407c4003832e00042fb8219048e007c12482430e2e0ac43058007041a0084015851d093e103c35b901b0c5e00640b7865b09320f5c120801b121e01dc03f81430b4a029c045818517ea0e5c3b0800306ba06cc05c858f06be035c71b8ea51d4e116c01c402b832e0004123801f056218bc32d85f7042a12641eb8513089210a4222801b00fe050c56382af0c8a039c3b0855102ca162c139818503fe0e7c133817a8043000400f82b10c5e00642fb82150dea00b42938198803f00ac000802107f60a741498499003e0664002c001093217dc177861903a6001200fc29d053206641dc80b7003e36d2015c02b000200841fd8019053a05bc24c8113006a05fc0178037026604dc14c886f05260a7400084990bee00cc6d381171ba500de0008499053a008400c816f022600dc01ac185006a024201bc021000200ac20a83fb053a0a4c14c84990bee05fc017886f1a7600ce00f804b000a0662017c39d02c500b65b68dfc8057000400c86f5004210540b784990bee0f5c333802d005e2bf43f181150dd200aa017c0010932006414e8021082a1cec00086f502de17dc1eb86670b262bcc08a87e300573acc0158eae805b00b400c86f500420f0c14e816f092204f40178033046e05fc0488285019a0fda019c02100021264019803587c60ee2019c019053a05bc01080010dea00b401783c3027a)) (q (ReplayFast.packedGroup 5 0xa2a002c005033200041138001053a0ac42fb8401044a0014001849906660094196826315462a247d786450eaa0edc1a0830500e2175c29181090026001c3ab80091bb5001e001833315460cb400085f7053a0ac41318755060a2a241128499000a191420085d700e20d042918109048900160018001044e001414e837515120cca002c00500060004113881d04ca02dc1eb84990bee199c00382d9001602ec00689cb001e00546fa8dd500f60e9409c88211b9a34f47f181eb2032035a00ac265016e000411380030932199c00b807b002a208c3eb8019003a006c1b4401d9b3a04e4698401b88ce006c1fd80731bc9006e69d81391ba5006605084091bbd005e00085f71bae04e469f84091bd9005601d80010cce01ec2cd88211f4a0d84077894a801f00042fb83d70cce366c6d58da900f6209c8438da708120fec69980311b490036132800505b2002c0038185117e02dc0048197000605cc00082270e26071c24c85f71bae1c243818ddb1bba1bd418b80610606048438f81888017000400182270a6e00340038185000a099405b85f70016003c0d0860b0c3a085c00a87130af90056000822702de001401e400b80020204005800d000612642fb8207009a06ac23c80f71b45003e0cb80010006089c00688bf0e26071c24c868f0736063415b8260800f0004113816f0626001c1cd818d0d76000c085800109321e4c0ad873b064d001e1898003030a05cc0008227117e0994389810b093217dc30e8007001a002c29b821705ee0bfc19582c506ba1c7c23c854102b5001e3058185000e0c4c00181730002089c0b788bf103a001413280b70e2612642fb83d701762f6c0d3812d05ee008c17f832b173e003c1ae809506be1c7c28986390262005401e8214802b099400280130006042c00084990d1e312403b813f0ef61e0c23c80010bee15040a9894a8027000424c85f7119611e42a0400f8e26071c1a1809302ea0dda003c00302e622fc1328713003a003c00b811b06620e6c1bd861d042e004a001c197000212642fb83d70cce0064106801f05620854116860b000e000c00a801d001e005c0bc8021158610ac706801b004e07bc0f1802d019e0a045b680d70b7a15dc2e980290e26099428e821701be03941d68ebd01620acc023402d8002007c24c801500420ac4121802d0053066400c8037004f005400e80010bee007c11680030856008410a82b1041a12640178243005a009c0c28527005e0084106801f00020ac42fb8215045a000c00a801d0856090c24c802d004e00e40c24027832e182c00380010bee0e7c01a826703fe00a42da8beb0a3a009c35b8230805f) (q (ReplayFast.packedGroup 4 0x6040c189f7046a03bc21b87f70ffa3ddc3f78769087626e455188ca800f0e4c00281830a5a30bc23880068013000415087371295001600480050002129a002c00513de0004112896505421d8c4c9827b01fd002600084a7044a00144b289b9022223943c787830f8a000c0d183c7013a0e644a586bb0c2a03f4003c9a50ffe27da002c001091d000e00082a10e621162000c00500020a4c1218003077e00ca001c0010006002c00382270255001e000800b000e002424c822507560cc4006800f0016089419883ab000a000414980070562126431783ae801f02dc23c86cf03da368a006c00b06620eac0008007093209941d7400b800e001400082930bee085400183d70386002c0c28171024a046c12b8073042604840a18219023e0802005c0050386000414982b10bee0cb45518754800f0024002800105260ac400184990bee05fc0038011044e191409580250466070c5cf81d501c20804837828b00ca148c12384188013001414980030002126406d8009020601140bf81c30da50026001800109320024195822705d9002600180db000a0a4c00084990bee002405d83fd09fd00260008499000642f400282930bee05fc1138e0f181200ac1034005800a0f1c0cc800787ae0004113817f000612642fb826507c60ee41c08419029e) (ReplayFast.packedGroup 1 0x42538001054208941e380090e6e000c4b28289013a182c35d800702de089c24a8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30833 : (runProg 6 (evenMask 217) (s30833,get4 s30833 0) p30833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h35 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1038 84),(R (R Z4892 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u108 Z1849 108),(R Z6200 u35 35),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2714 113),Z7045,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4016 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5422,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2067,Z6444,Z2067,Z2067⟩,⟨Z2856,(R Z7311 u35 35),Z2856,Z2856⟩⟩,⟨⟨(R Z507 u76 76),Z4540,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1400,Z5694,Z1400,Z1400⟩,⟨(R (R u45 Z2312 45) u61 61),Z6616,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3056,(R Z7643 u35 35),Z3056,Z3056⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4811 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),Z6014,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),(R Z6853 u35 35),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5125,Z1108,Z1108⟩,⟨Z1867,Z6248,Z1867,Z1867⟩,⟨Z2764,(R Z7109 u35 35),Z2764,Z2764⟩⟩,⟨⟨(R Z270 u8 8),Z4134,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,Z5474,Z1254,Z1254⟩,⟨Z2133,Z6484,Z2133,Z2133⟩,⟨Z2889,Z7360,Z2889,Z2889⟩⟩,⟨⟨Z555,Z4666,Z555,Z555⟩,⟨Z1426,(R Z5744 u124 124),Z1426,Z1426⟩,⟨(R u45 Z2331 45),Z6681,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3205 u128 128),(R Z7703 u35 35),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4833 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1604 u127 127),Z6064,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2529 49),Z6904,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R Z5180 u124 124),Z1142,Z1142⟩,⟨Z1950,Z6288,Z1950,Z1950⟩,⟨Z2784,Z7212,Z2784,Z2784⟩⟩,⟨⟨Z320,Z4334,Z320,Z320⟩,⟨Z1330,(R Z5543 u103 103),Z1330,Z1330⟩,⟨Z2182,Z6528,Z2182,Z2182⟩,⟨Z2962,(R Z7503 u35 35),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z4760 u8 8) u72 72) u103 103),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R Z5819 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z6726,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7759,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z962,(R (R (R Z4851 u8 8) u72 72) u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6108,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6950 u35 35),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3983 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R Z5265 u124 124),Z1181,Z1181⟩,⟨Z1974,Z6408,Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7260 u35 35),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4410 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,Z5608,Z1357,Z1357⟩,⟨Z2235,(R Z6572 u35 35),Z2235,Z2235⟩,⟨(R u63 Z3004 63),Z7542,(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4779 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),Z5978,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6813,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3351,Z7804,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4870 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1763,Z6154,Z1763,Z1763⟩,⟨Z2628,Z6993,Z2628,Z2628⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R (R (R Z4898 u8 8) u72 72) u124 124),Z1042,Z1042⟩,⟨(R u108 Z1853 108),Z6214,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2731,Z7058,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4027 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5436,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6456,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u64 Z2860 64),Z7322,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z511 u76 76),Z4546,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1408,Z5713,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3063 64),(R Z7656 u35 35),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4817 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),Z6022,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z1119,Z5141,Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z6256,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z7132,Z2771,Z2771⟩⟩,⟨⟨Z290,Z4194,Z290,Z290⟩,⟨(R u93 Z1287 93),Z5490,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),Z6496,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2893,(R Z7368 u35 35),Z2893,Z2893⟩⟩,⟨⟨(R Z560 u76 76),(R Z4698 u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1440,(R Z5750 u124 124),Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z6692,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R Z7733 u35 35),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4838 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1638 80),Z6072,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2549 113),Z6909,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5219 u124 124),Z1146,Z1146⟩,⟨Z1960,Z6362,Z1960,Z1960⟩,⟨Z2791,Z7240,Z2791,Z2791⟩⟩,⟨⟨Z343,Z4350,Z343,Z343⟩,⟨Z1341,(R (R Z5563 u103 103) u124 124),Z1341,Z1341⟩,⟨(R (R Z2211 u35 35) u44 44),Z6540,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨Z2979,Z7514,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4764 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z5839,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),Z6754,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3282 64),(R Z7771 u35 35),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4855 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1733,Z6122,Z1733,Z1733⟩,⟨(R u49 Z2590 49),Z6971,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3993 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,Z5275,Z1194,Z1194⟩,⟨Z2001,(R Z6416 u35 35),Z2001,Z2001⟩,⟨Z2841,Z7268,Z2841,Z2841⟩⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨Z1368,Z5621,Z1368,Z1368⟩,⟨(R u108 Z2273 108),(R Z6584 u35 35),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3018 63),Z7559,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4799 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),Z5986,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),Z6831,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z7835,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4874 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1814 u103 103),Z6164,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2653 u20 20),Z6999,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z5093,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z6222,Z1857,Z1857⟩,⟨Z2754,Z7085,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4034 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1232 84),Z5445,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2084 45),Z6464,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z7343,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z518 12),(R Z4590 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1412,Z5721,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6660,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3076 u44 44),(R Z7688 u35 35),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4822 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6038,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2519 113),Z6872,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z5148,Z1128,Z1128⟩,⟨Z1936,Z6264,Z1936,Z1936⟩,⟨Z2775,Z7148,Z2775,Z2775⟩⟩,⟨⟨(R Z294 u72 72),(R Z4242 u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,Z5522,Z1304,Z1304⟩,⟨(R u108 Z2164 108),Z6504,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2928 113),Z7383,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,(R Z4722 u124 124),Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),Z5770,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2357 109),Z6713,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R Z7738 u35 35),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z927,(R (R Z4842 u8 8) u72 72),Z927,Z927⟩,⟨(R u80 Z1649 80),Z6084,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2553 113),Z6921,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R Z5244 u124 124),Z1155,Z1155⟩,⟨Z1966,Z6372,Z1966,Z1966⟩,⟨(R u63 Z2805 63),Z7249,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4362,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,Z5587,Z1347,Z1347⟩,⟨(R u108 Z2217 108),Z6552,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2991,(R Z7531 u35 35),Z2991,Z2991⟩⟩,⟨⟨Z671,(R (R Z4770 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1493 93),(R Z5869 u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),Z6769,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3319,(R Z7782 u35 35),Z3319,Z3319⟩⟩,⟨⟨Z980,(R (R (R Z4860 u8 8) u72 72) u103 103),Z980,Z980⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z6982,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3998 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1198,(R Z5295 u124 124),Z1198,Z1198⟩,⟨Z2033,Z6428,Z2033,Z2033⟩,⟨Z2847,Z7280,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z475 12),Z4462,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1384,Z5654,Z1384,Z1384⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R Z6592 u35 35),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7599 u35 35),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4803 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R Z5994 u35 35),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z6840,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3380⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1830,Z6182,Z1830,Z1830⟩,⟨(R u84 Z2664 84),(R Z7006 u35 35),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z5117,Z1095,Z1095⟩,⟨(R u108 Z1861 108),Z6240,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2758,Z7091,Z2758,Z2758⟩⟩,⟨⟨Z256,(R (R (R Z4040 u8 8) u72 72) u124 124),Z256,Z256⟩,⟨(R u84 Z1240 84),Z5466,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2116 109),Z6476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2879,(R Z7353 u35 35),Z2879,Z2879⟩⟩,⟨⟨Z531,(R Z4644 u103 103),Z531,Z531⟩,⟨(R u12 Z1419 12),(R Z5735 u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),Z6674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7697 u35 35),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4827 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z6054,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z6879,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1137,Z5174,Z1137,Z1137⟩,⟨Z1945,Z6276,Z1945,Z1945⟩,⟨Z2780,Z7180,Z2780,Z2780⟩⟩,⟨⟨Z298,Z4316,Z298,Z298⟩,⟨Z1322,Z5530,Z1322,Z1322⟩,⟨(R u108 Z2175 108),Z6516,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2942,Z7395,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4756 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1474 29),(R Z5792 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z6720,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7745,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6092,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6926,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3978 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R Z5255 u124 124),Z1167,Z1167⟩,⟨Z1970,Z6390,Z1970,Z1970⟩,⟨Z2820,Z7254,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z408 1),Z4382,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5602,Z1353,Z1353⟩,⟨(R u108 Z2223 108),Z6560,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2996 u124 124),(R Z7536 u35 35),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4775 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),Z5962,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6777,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3333,(R Z7789 u35 35),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1759,Z6140,Z1759,Z1759⟩,⟨(R u113 Z2615 113),Z6987,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4008 u8 8) u72 72),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1203,(R Z5307 u124 124),Z1203,Z1203⟩,⟨Z2044,Z6436,Z2044,Z2044⟩,⟨(R u64 Z2851 64),Z7290,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z502,(R Z4504 u124 124),Z502,Z502⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R u45 Z2298 45),Z6608,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7618,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4807 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),Z6006,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z6848 u35 35),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩,⟨⟨(R u84 Z1034 84),(R (R Z4887 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1845,Z6190,Z1845,Z1845⟩,⟨(R Z2675 u124 124),Z7022,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1039 84),(R (R Z4894 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1850,Z6202,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z7049,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4018 u8 8) u72 72) u103 103),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1223 u20 20),Z5432,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2068,Z6450,Z2068,Z2068⟩,⟨(R u64 Z2857 64),Z7312,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4542 u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1402,(R Z5695 u124 124),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6618,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3057 64),(R Z7652 u35 35),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4814 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z6016,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6854 u35 35),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z5127,Z1111,Z1111⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨Z2768,Z7110,Z2768,Z2768⟩⟩,⟨⟨(R Z273 u8 8),Z4138,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5478 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z6486,Z2136,Z2136⟩,⟨(R Z2890 u128 128),(R Z7362 u35 35),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z556,(R Z4682 u124 124),Z556,Z556⟩,⟨(R u12 Z1429 12),Z5745,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2333 45),Z6682,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3206 u128 128),Z7706,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4834 u8 8) u72 72),Z908,Z908⟩,⟨Z1606,(R Z6066 u35 35),Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6906,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R Z5187 u124 124),Z1143,Z1143⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨Z2785,Z7219,Z2785,Z2785⟩⟩,⟨⟨(R Z321 u8 8),Z4336,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1335,Z5547,Z1335,Z1335⟩,⟨Z2187,(R Z6534 u35 35),Z2187,Z2187⟩,⟨Z2965,Z7504,Z2965,Z2965⟩⟩,⟨⟨Z618,(R (R Z4761 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1486 93),(R (R Z5820 u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z6739 u35 35),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3276 64),Z7760,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4852 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6951,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3990 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,Z5266,Z1184,Z1184⟩,⟨Z1975,Z6410,Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7263 u35 35),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z5610,Z1358,Z1358⟩,⟨Z2241,(R Z6578 u35 35),Z2241,Z2241⟩,⟨(R u63 Z3005 63),Z7543,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z715,(R (R Z4780 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1503 29),Z5980,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6820 u35 35),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3352,Z7806,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4871 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1800,Z6156,Z1800,Z1800⟩,⟨(R Z2650 u20 20),Z6996,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R Z4899 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6216,Z1854,Z1854⟩,⟨Z2734,Z7062,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4030 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1228 84),Z5439,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6458 u35 35),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2867,Z7330,Z2867,Z2867⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1409,Z5715,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6654,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3065 64),(R Z7658 u35 35),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),Z6024,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6861,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,Z5144,Z1124,Z1124⟩,⟨(R Z1920 u103 103),(R Z6258 u35 35),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2772,(R Z7137 u35 35),Z2772,Z2772⟩⟩,⟨⟨Z291,Z4196,Z291,Z291⟩,⟨(R u93 Z1292 93),(R Z5503 u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u44 44),(R Z6498 u35 35),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2895 49),Z7371,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u76 76),Z4702,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),Z5754,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2337 45),Z6694,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7735 u35 35),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4839 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1640 80),Z6078,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2550 113),Z6911,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,Z5225,Z1147,Z1147⟩,⟨Z1961,(R Z6366 u35 35),Z1961,Z1961⟩,⟨(R u63 Z2795 63),Z7245,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z347 u72 72),Z4354,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1342,Z5568,Z1342,Z1342⟩,⟨(R Z2212 u44 44),Z6546,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2982,Z7517,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4765 u8 8) u72 72) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5847 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6755 u35 35),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 Z3283 64),(R Z7772 u35 35),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1735,Z6124,Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R Z6973 u35 35),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3994 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1195,Z5281,Z1195,Z1195⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨Z2844,Z7269,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z460 12),Z4442,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1369,(R Z5635 u124 124),Z1369,Z1369⟩,⟨(R u108 Z2279 108),(R Z6586 u35 35),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3023,Z7570,Z3023,Z3023⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4800 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5988,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),Z6833,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3372,Z7840,Z3372,Z3372⟩⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1815,Z6170,Z1815,Z1815⟩,⟨(R Z2654 u20 20),(R Z7001 u35 35),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z5105,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1858 108),Z6226,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2755,(R Z7086 u35 35),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4036 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1234 84),(R Z5451 u124 124),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z2089 45),Z6470,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2873,(R Z7344 u35 35),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z519 12),(R Z4612 u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1413,(R Z5728 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7689,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6040,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨Z2776,Z7165,Z2776,Z2776⟩⟩,⟨⟨(R Z295 u72 72),(R Z4243 u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,(R Z5524 u103 103),Z1307,Z1307⟩,⟨(R u108 Z2165 108),Z6510,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2933 113),Z7386,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4724 u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),Z5772,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6714,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z7739 u35 35),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z934,(R (R Z4843 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1654 u128 128),Z6086,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2554 113),Z6922,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z1158,Z5245,Z1158,Z1158⟩,⟨Z1967,Z6378,Z1967,Z1967⟩,⟨(R u63 Z2807 63),Z7251,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4370,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,(R Z5595 u124 124),Z1348,Z1348⟩,⟨(R u108 Z2218 108),Z6554,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2993 u124 124),(R Z7533 u35 35),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4772 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),Z5954,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6771,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3320,(R Z7783 u35 35),Z3320,Z3320⟩⟩,⟨⟨Z988,(R (R Z4862 u8 8) u72 72),Z988,Z988⟩,⟨Z1751,(R Z6134 u35 35),Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R Z6983 u35 35),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4002 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,Z5299,Z1199,Z1199⟩,⟨Z2036,Z6430,Z2036,Z2036⟩,⟨(R u64 Z2848 64),Z7281,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z478,Z4474,Z478,Z478⟩,⟨Z1385,Z5656,Z1385,Z1385⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z6594 u35 35),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7603 u35 35),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4804 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),(R Z5996 u35 35),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2503 49),Z6843,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3382⟩,⟨⟨(R u84 Z1031 84),(R (R Z4884 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,Z6184,Z1831,Z1831⟩,⟨Z2666,(R Z7007 u35 35),Z2666,Z2666⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,Z5118,Z1096,Z1096⟩,⟨(R u108 Z1862 108),Z6242,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2760,Z7092,Z2760,Z2760⟩⟩,⟨⟨Z267,(R (R Z4042 u8 8) u72 72),Z267,Z267⟩,⟨Z1242,Z5467,Z1242,Z1242⟩,⟨(R u109 Z2121 109),Z6478,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2882,Z7354,Z2882,Z2882⟩⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨Z1420,Z5736,Z1420,Z1420⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3169 64),(R Z7699 u35 35),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z883,(R (R Z4828 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1590 93),Z6058,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6884,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,(R Z5175 u124 124),Z1138,Z1138⟩,⟨Z1947,Z6278,Z1947,Z1947⟩,⟨Z2781,Z7186,Z2781,Z2781⟩⟩,⟨⟨(R Z299 u72 72),Z4318,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1323,Z5538,Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z6518,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2946,(R Z7492 u35 35),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4757 u8 8) u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1477 29),Z5798,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R Z6722 u35 35),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7746,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4847 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6094,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6930,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3979 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,Z5256,Z1172,Z1172⟩,⟨Z1971,Z6394,Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u127 127),Z7255,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4383,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5604,Z1354,Z1354⟩,⟨(R u108 Z2224 108),Z6562,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2997,(R Z7537 u35 35),Z2997,Z2997⟩⟩,⟨⟨Z696,(R (R (R Z4776 u8 8) u72 72) u103 103),Z696,Z696⟩,⟨(R u93 Z1498 93),Z5966,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6798,Z2435,Z2435⟩,⟨Z3335,(R Z7792 u35 35),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4866 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1760,Z6146,Z1760,Z1760⟩,⟨(R u113 Z2616 113),Z6989,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4013 u8 8) u72 72),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1205,Z5308,Z1205,Z1205⟩,⟨(R Z2053 u8 8),Z6438,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2852,Z7307,Z2852,Z2852⟩⟩,⟨⟨Z503,Z4506,Z503,Z503⟩,⟨Z1394,(R (R Z5684 u103 103) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6610,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3051 u127 127),Z7625,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z776,(R (R Z4808 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1533 93),Z6008,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6850 u35 35),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩,⟨⟨(R u84 Z1035 84),(R (R Z4889 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u108 Z1846 108),Z6192,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2682 49),Z7025,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1040 84),(R (R (R Z4895 u8 8) u72 72) u124 124),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1851,Z6210,Z1851,Z1851⟩,⟨(R u113 Z2720 113),Z7050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,(R (R (R Z4020 u8 8) u72 72) u103 103),Z194,Z194⟩,⟨(R (R Z1224 u8 8) u20 20),Z5433,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2070,Z6452,Z2070,Z2070⟩,⟨(R u64 Z2858 64),Z7314,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4543 u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1406,(R Z5702 u124 124),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6620,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3059 64),(R Z7654 u35 35),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4815 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),Z6018,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,Z5132,Z1112,Z1112⟩,⟨(R u45 Z1873 45),Z6253,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,(R Z7119 u35 35),Z2769,Z2769⟩⟩,⟨⟨Z281,Z4162,Z281,Z281⟩,⟨(R u93 Z1281 93),Z5479,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6488,Z2156,Z2156⟩,⟨(R Z2891 u128 128),(R Z7364 u35 35),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z557,(R Z4683 u124 124),Z557,Z557⟩,⟨(R u12 Z1432 12),(R Z5747 u124 124),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2334 45),Z6684,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3207 u128 128),Z7710,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4835 u8 8) u72 72) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u64 Z1624 64),(R Z6068 u35 35),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2531 49),Z6907,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R Z5190 u124 124),Z1144,Z1144⟩,⟨Z1956,Z6354,Z1956,Z1956⟩,⟨Z2786,Z7230,Z2786,Z2786⟩⟩,⟨⟨(R Z323 u8 8),(R Z4338 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1336,Z5549,Z1336,Z1336⟩,⟨Z2189,(R Z6536 u35 35),Z2189,Z2189⟩,⟨Z2970,Z7509,Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4762 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5824 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6743,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3277 64),Z7761,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4853 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6956,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3991 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,Z5270,Z1191,Z1191⟩,⟨Z1976,Z6412,Z1976,Z1976⟩,⟨(R (R Z2839 u103 103) u127 127),Z7266,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4416,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,Z5615,Z1359,Z1359⟩,⟨(R u108 Z2269 108),(R Z6580 u35 35),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3006 63),Z7544,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z722,(R (R (R Z4781 u8 8) u72 72) u124 124),Z722,Z722⟩,⟨(R u29 Z1505 29),Z5982,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6829,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z7809,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4872 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1812 u103 103),Z6158,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2651 u20 20),Z6997,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4901 u8 8) u72 72) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1855 108),Z6218,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2743,Z7082,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4031 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1229,(R Z5440 u124 124),Z1229,Z1229⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6460 u35 35),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2869,Z7332,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z513 12),Z4556,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1410,Z5718,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,Z7663,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4820 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6030,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),Z6869,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R Z5145 u124 124),Z1125,Z1125⟩,⟨Z1924,(R Z6260 u35 35),Z1924,Z1924⟩,⟨Z2773,(R Z7139 u35 35),Z2773,Z2773⟩⟩,⟨⟨Z292,Z4202,Z292,Z292⟩,⟨(R u93 Z1293 93),(R Z5518 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2160 u44 44),(R Z6500 u35 35),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2921 113),Z7372,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4711 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z5757,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),Z6696,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7736 u35 35),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4840 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1644 80),Z6080,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2551 113),Z6918,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨Z1962,(R Z6368 u35 35),Z1962,Z1962⟩,⟨Z2797,Z7246,Z2797,Z2797⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4358 u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1344,(R Z5569 u124 124),Z1344,Z1344⟩,⟨(R (R Z2213 u35 35) u44 44),Z6548,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z2989,(R Z7522 u35 35),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4766 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5850 u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6756,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R Z7773 u35 35),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4857 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1736,Z6126,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6974,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3995 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1196,(R Z5288 u103 103),Z1196,Z1196⟩,⟨Z2031,Z6420,Z2031,Z2031⟩,⟨(R u64 Z2845 64),Z7270,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z471 12),Z4450,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1380,Z5641,Z1380,Z1380⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z6588 u35 35),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3041,Z7592,Z3041,Z3041⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4801 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z5990,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2495 49),Z6837,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,Z7844,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1817 u103 103),Z6172,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,(R Z7003 u35 35),Z2660,Z2660⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z5112 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1859 108),Z6228,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2756,Z7087,Z2756,Z2756⟩⟩,⟨⟨Z244,(R (R (R Z4038 u8 8) u72 72) u124 124),Z244,Z244⟩,⟨Z1236,(R Z5461 u124 124),Z1236,Z1236⟩,⟨(R u109 Z2110 109),Z6472,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2876,Z7345,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z522 12),Z4616,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),(R (R Z5729 u103 103) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2323 109),Z6666,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7691,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4824 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6875,Z2522,Z2522⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z5158,Z1134,Z1134⟩,⟨Z1940,Z6272,Z1940,Z1940⟩,⟨Z2777,Z7178,Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),Z4246,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1315,Z5526,Z1315,Z1315⟩,⟨(R u108 Z2166 108),Z6512,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2934 113),Z7390,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4753 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1470 29),Z5777,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z6715,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7743,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z936,(R (R Z4844 u8 8) u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6923 u35 35),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1160,Z5247,Z1160,Z1160⟩,⟨Z1968,Z6382,Z1968,Z1968⟩,⟨Z2810,Z7252,Z2810,Z2810⟩⟩,⟨⟨(R Z352 u103 103),Z4374,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1349,Z5599,Z1349,Z1349⟩,⟨(R u108 Z2219 108),Z6556,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2994 u124 124),(R Z7534 u35 35),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4773 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),Z5958,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6773,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,(R Z7784 u35 35),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4863 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1755,(R Z6136 u35 35),Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z6984,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4006 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R Z5300 u124 124),Z1200,Z1200⟩,⟨Z2038,Z6432,Z2038,Z2038⟩,⟨(R u64 Z2849 64),Z7285,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z491,Z4492,Z491,Z491⟩,⟨Z1388,Z5657,Z1388,Z1388⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6596 u35 35),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7607,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),Z5998,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6845,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3384⟩,⟨⟨(R u84 Z1032 84),(R (R Z4885 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1834,Z6186,Z1834,Z1834⟩,⟨(R u84 Z2667 84),Z7010,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z5120,Z1101,Z1101⟩,⟨Z1863,Z6244,Z1863,Z1863⟩,⟨Z2762,Z7093,Z2762,Z2762⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4043 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1245 84),Z5469,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2122 109),Z6480,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2887 u128 128),Z7356,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z551,(R Z4662 u124 124),Z551,Z551⟩,⟨(R u12 Z1423 12),(R Z5740 u124 124),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2328 109),Z6678,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3183 u61 61),(R Z7700 u35 35),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4829 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),Z6060,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6890,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z5176,Z1139,Z1139⟩,⟨Z1948,Z6280,Z1948,Z1948⟩,⟨Z2782,(R Z7206 u35 35),Z2782,Z2782⟩⟩,⟨⟨Z300,Z4319,Z300,Z300⟩,⟨Z1327,Z5540,Z1327,Z1327⟩,⟨(R u108 Z2177 108),Z6520,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2958,Z7493,Z2958,Z2958⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4758 u8 8) u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5812,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2363 109),Z6723,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7754,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4849 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6102,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6946,Z2575,Z2575⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3980 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1177,Z5259,Z1177,Z1177⟩,⟨Z1972,Z6402,Z1972,Z1972⟩,⟨(R Z2835 u127 127),(R Z7257 u35 35),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4386,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5605 u124 124),Z1355,Z1355⟩,⟨(R u108 Z2225 108),Z6564,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2998 u124 124),Z7540,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4777 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),Z5968,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6801,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3337,(R Z7794 u35 35),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1761,Z6148,Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z6990,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4014 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1210,(R Z5310 u124 124),Z1210,Z1210⟩,⟨(R Z2055 u8 8),Z6440,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2853,Z7309,Z2853,Z2853⟩⟩,⟨⟨Z504,Z4516,Z504,Z504⟩,⟨Z1395,(R Z5690 u124 124),Z1395,Z1395⟩,⟨(R u45 Z2302 45),Z6612,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3053 64),(R Z7634 u35 35),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4809 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),Z6010,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R Z6851 u35 35),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩,⟨⟨(R u84 Z1036 84),(R (R Z4890 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1847,Z6194,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7029,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1041 84),(R (R Z4896 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u108 Z1852 108),Z6212,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2726 113),Z7054,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4023 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5434,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2073,Z6454,Z2073,Z2073⟩,⟨Z2859,Z7318,Z2859,Z2859⟩⟩,⟨⟨Z510,(R Z4544 u124 124),Z510,Z510⟩,⟨Z1407,(R Z5705 u124 124),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6622,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,(R Z7655 u35 35),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4816 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),Z6020,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6859,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5135 u124 124),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z6254,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z7128 u35 35),Z2770,Z2770⟩⟩,⟨⟨Z282,(R Z4180 u124 124),Z282,Z282⟩,⟨(R u93 Z1286 93),(R Z5484 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),Z6494,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2892 u128 128),(R Z7367 u35 35),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4686,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1435 u20 20),Z5748,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2335 45),Z6690,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3208 u128 128),Z7725,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4836 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1627 u16 16),Z6070,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),(R Z6908 u35 35),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,Z5213,Z1145,Z1145⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨Z2787,(R Z7239 u35 35),Z2787,Z2787⟩⟩,⟨⟨Z340,(R Z4340 u103 103),Z340,Z340⟩,⟨Z1337,Z5555,Z1337,Z1337⟩,⟨(R (R Z2210 u35 35) u44 44),Z6538,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z2978,(R Z7513 u35 35),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4763 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5832 u103 103) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6748,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3281 64),(R Z7770 u35 35),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4854 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1726,Z6120,Z1726,Z1726⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3992 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5273,Z1193,Z1193⟩,⟨Z1987,(R Z6414 u35 35),Z1987,Z1987⟩,⟨Z2840,Z7267,Z2840,Z2840⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1360,Z5618,Z1360,Z1360⟩,⟨(R u108 Z2270 108),(R Z6582 u35 35),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3009,Z7552,Z3009,Z3009⟩⟩,⟨⟨Z724,(R (R Z4782 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1506 29),Z5984,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),(R Z6830 u35 35),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z7810,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z4873 u8 8) u72 72) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),Z6162,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2652 u20 20),Z6998,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z5069,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z6220,Z1856,Z1856⟩,⟨Z2748,Z7084,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4032 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1231,Z5441,Z1231,Z1231⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨Z2870,Z7341,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z515 12),Z4574,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1411,Z5719,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6658,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3070 64),Z7680,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4821 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z6034,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6871,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5146,Z1127,Z1127⟩,⟨Z1928,Z6262,Z1928,Z1928⟩,⟨Z2774,(R Z7143 u35 35),Z2774,Z2774⟩⟩,⟨⟨Z293,Z4213,Z293,Z293⟩,⟨(R u93 Z1299 93),Z5521,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2162 u44 44),Z6502,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2927 113),Z7375,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4714,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1450 84),(R Z5766 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2339 45),Z6704,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),(R Z7737 u35 35),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1646 80),Z6082,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2552 113),Z6919,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,Z5237,Z1154,Z1154⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨(R u63 Z2802 63),(R Z7248 u35 35),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4360 u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1345,(R Z5581 u124 124),Z1345,Z1345⟩,⟨(R (R Z2214 u35 35) u44 44),Z6550,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z2990,Z7523,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4769 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5866 u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6765,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3318,(R Z7774 u35 35),Z3318,Z3318⟩⟩,⟨⟨Z979,(R (R Z4859 u8 8) u72 72),Z979,Z979⟩,⟨Z1737,Z6128,Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z6979,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3996 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1197,Z5294,Z1197,Z1197⟩,⟨Z2032,Z6426,Z2032,Z2032⟩,⟨Z2846,Z7278,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z472 12),(R Z4458 u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1383,(R Z5650 u124 124),Z1383,Z1383⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z6590 u35 35),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3045,(R Z7597 u35 35),Z3045,Z3045⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4802 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5992,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),(R Z6839 u35 35),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,Z7846,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1029 84),(R (R (R (R Z4880 u8 8) u72 72) u103 103) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,Z6178,Z1818,Z1818⟩,⟨(R u84 Z2661 84),(R Z7004 u35 35),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z5116,Z1091,Z1091⟩,⟨Z1860,Z6238,Z1860,Z1860⟩,⟨Z2757,Z7089,Z2757,Z2757⟩⟩,⟨⟨Z247,(R (R (R Z4039 u8 8) u72 72) u124 124),Z247,Z247⟩,⟨(R u84 Z1238 84),Z5462,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),Z6474,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z7351,Z2878,Z2878⟩⟩,⟨⟨Z524,(R (R Z4640 u103 103) u124 124),Z524,Z524⟩,⟨Z1417,Z5734,Z1417,Z1417⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7695,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4826 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z6050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z6876,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,(R Z5168 u103 103),Z1135,Z1135⟩,⟨Z1943,Z6274,Z1943,Z1943⟩,⟨Z2778,(R Z7179 u35 35),Z2778,Z2778⟩⟩,⟨⟨(R Z297 u72 72),Z4314,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1321,(R Z5529 u124 124),Z1321,Z1321⟩,⟨(R u108 Z2174 108),Z6514,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2939 113),Z7393,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4755 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1473 29),Z5784,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z6718,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7744,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z953,(R (R Z4845 u8 8) u72 72),Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6090,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6924,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,Z5254,Z1165,Z1165⟩,⟨Z1969,Z6386,Z1969,Z1969⟩,⟨Z2817,Z7253,Z2817,Z2817⟩⟩,⟨⟨Z406,Z4381,Z406,Z406⟩,⟨Z1350,Z5601,Z1350,Z1350⟩,⟨(R u108 Z2220 108),Z6558,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2995 u124 124),(R Z7535 u35 35),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4774 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z5960,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6774,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,(R Z7785 u35 35),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4864 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1756,Z6138,Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6986,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3594⟩⟩,⟨⟨⟨Z141,(R (R Z4007 u8 8) u72 72),Z141,Z141⟩,⟨Z1201,Z5301,Z1201,Z1201⟩,⟨Z2042,Z6434,Z2042,Z2042⟩,⟨Z2850,Z7288,Z2850,Z2850⟩⟩,⟨⟨Z492,(R Z4502 u124 124),Z492,Z492⟩,⟨Z1389,(R Z5660 u124 124),Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6606,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),Z7608,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4806 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z6000,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6846,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1837,Z6188,Z1837,Z1837⟩,⟨(R u84 Z2673 84),Z7013,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5124 u124 124),Z1107,Z1107⟩,⟨(R u108 Z1864 108),Z6246,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2763,Z7099,Z2763,Z2763⟩⟩,⟨⟨(R Z269 u8 8),Z4130,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1251 u72 72),Z5471,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2128 109),Z6482,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2888 u128 128),Z7357,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z554,(R Z4664 u124 124),Z554,Z554⟩,⟨(R u12 Z1425 12),Z5741,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,(R Z7701 u35 35),Z3202,Z3202⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4831 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),Z6062,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6901,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z5179,Z1140,Z1140⟩,⟨Z1949,Z6284,Z1949,Z1949⟩,⟨Z2783,Z7207,Z2783,Z2783⟩⟩,⟨⟨Z314,Z4330,Z314,Z314⟩,⟨Z1329,Z5542,Z1329,Z1329⟩,⟨(R u108 Z2178 108),Z6524,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2959,Z7501,Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4759 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R Z5814 u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6725,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7757,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4850 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6948,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3982 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,Z5264,Z1180,Z1180⟩,⟨Z1973,Z6404,Z1973,Z1973⟩,⟨(R Z2836 u103 103),(R Z7259 u35 35),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4388,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5606,Z1356,Z1356⟩,⟨Z2231,(R Z6570 u35 35),Z2231,Z2231⟩,⟨Z2999,Z7541,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4778 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6810,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3341,Z7803,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1762,Z6150,Z1762,Z1762⟩,⟨Z2626,(R Z6992 u35 35),Z2626,Z2626⟩,Z3620⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4015 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1216,Z5418,Z1216,Z1216⟩,⟨(R Z2056 u8 8),Z6442,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2854 64),Z7310,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z506 u76 76),Z4538,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1396,Z5691,Z1396,Z1396⟩,⟨(R u45 Z2308 45),Z6614,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3054,Z7638,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),Z6012,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6852 u35 35),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3439⟩,⟨⟨(R u84 Z1037 84),(R (R (R Z4891 u8 8) u72 72) u124 124),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1848,(R Z6198 u35 35),Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z7037,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30833 ok30833)
