import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s32044 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 900827138327379996) (lf 548875) (lf 548875)) (node (lf 157234323775502) (lf 9371810764144247308312) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953575583) (lf 7822239238048180518958) (lf 12953575583) (lf 12953575583)) (node (lf 128108541542600) (lf 8707908129171172032550) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 900803498022609028) (lf 13691805772) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 9371756723147742019612) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9371864823832450269238) (lf 114912455598217) (lf 114912455598217)) (lf 69826975260727)) (node (node (lf 9346855575561) (lf 954842291477217296) (lf 9346855575561) (lf 9346855575561)) (node (lf 335889) (lf 8264952079822667284510) (lf 335889) (lf 335889)) (node (lf 16309215443) (lf 108860778528776) (lf 16309215443) (lf 16309215443)) (lf 3293449)) (node (node (lf 47830836387863) (lf 7895909108658213191704) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 1008918473160097832) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 101165136543766) (lf 17114587351) (lf 17114587351)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 107213926793256) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 9371909843336049639448) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 7822338317239982850094) (lf 1630403) (lf 1630403)) (node (lf 130307900154029) (lf 127556637229126) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 17047249022) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 7896107269240841109532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (lf 16577650871)) (node (node (lf 936828446616682632) (lf 95667175669776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 8265042151815214858270) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 107761266884616) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3359007)) (node (node (lf 118209782161559) (lf 810731499300388888) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9371729710346070769708) (lf 12416639129) (lf 12416639129)) (node (lf 106994141370981130044981282) (lf 108863999754296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162487))) (node (node (node (lf 4764803079) (lf 13087637548) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 810733698323644444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139654017630382)) (node (node (lf 112711552868493) (lf 8264825971336519286800) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841409253391) (lf 774706000279437342) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 8265105225299742343240) (lf 130306960629957) (lf 130306960629957)) (lf 135256306679992)) (node (node (lf 46731190509587) (lf 7822239221555506102288) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 810742494416699432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 114358605185036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359031)) (node (node (lf 31337759301653) (lf 7895981166252251250712) (lf 31337759301653) (lf 31337759301653)) (node (lf 104466222563498) (lf 9371765739143089799212) (lf 104466222563498) (lf 104466222563498)) (node (lf 6778560549) (lf 129756331606096) (lf 6778560549) (lf 6778560549)) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 13087719478) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825541159) (lf 7895981168451274506268) (lf 3825541159) (lf 3825541159)) (node (lf 40136939708425) (lf 8265105214304626065460) (lf 40136939708425) (lf 40136939708425)) (lf 1108019665060905138)) (node (node (lf 25840603750407) (lf 6641539514444890226704) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154485265) (lf 7895981169550786134046) (lf 3154485265) (lf 3154485265)) (node (lf 5436416017) (lf 139653010145376) (lf 5436416017) (lf 5436416017)) (lf 2089153)) (node (node (lf 99516339658901) (lf 117657408552976) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 12080021544) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 108861583835156) (lf 6510321693) (lf 6510321693)) (lf 3162439)) (node (node (lf 101165338624136) (lf 7896017195049270280216) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719)) (lf 1143993478645309456)))) (node (node (node (node (lf 1138821) (lf 13087506460) (lf 1138821) (lf 1138821)) (node (lf 104464276177038) (lf 112160387203096) (lf 104464276177038) (lf 104464276177038)) (node (lf 17114325175) (lf 7379562416274619760686) (lf 17114325175) (lf 17114325175)) (node (lf 15906726091) (lf 8560226100085774745656) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033287691) (lf 963882483530252364) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 100066027552796) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 139650191573046) (lf 936859236700815496) (lf 936859236700815496)) (lf 13798732086116386390102)) (node (node (lf 44531361898505) (lf 6641602564839673528336) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 6125057697579801018376) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 30238650327047) (lf 6346391613663047041048) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558553) (lf 15033172008) (lf 35737953558553) (lf 35737953558553)) (node (lf 193520556802128) (lf 8781695096670051434518) (lf 193520556802128) (lf 193520556802128)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 107214463729704) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 6420178592157042720796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 117659421818926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1067481769849749676) (lf 127557308317776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81000834017446539126980612) (lf 5756068777307456864272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (lf 140204310192311)) (node (node (lf 114358941221000) (lf 6715425569931664982032) (lf 114358941221000) (lf 114358941221000)) (node (lf 101716973740197) (lf 8265060166213724373022) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 129751499767816) (lf 65426781003799) (lf 65426781003799)) (lf 3522847)) (node (node (lf 100615985488007) (lf 918817891967893528) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 7527082324569524437036) (lf 12953526425) (lf 12953526425)) (node (lf 1876163) (lf 129754720993336) (lf 1876163) (lf 1876163)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 10469310492) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 7822284277342989189172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 909417)) (node (node (lf 112711552966797) (lf 6346382602065745772560) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971431) (lf 10603528222) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 117661435084876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711431637323710524)) (node (node (lf 46732801155093) (lf 105562780467216) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 11543085096) (lf 1499191) (lf 1499191)) (node (lf 190221686292554) (lf 1163278) (lf 190221686292554) (lf 190221686292554)) (lf 3359035)) (node (node (lf 1261038683667218452) (lf 6715398552731947221016) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362575901) (lf 7822284272944942678060) (lf 4362575901) (lf 4362575901)) (node (lf 15638241445) (lf 1933420) (lf 15638241445) (lf 15638241445)) (lf 878287698908119056))) (node (node (node (lf 79791760605869319544422404) (lf 918839882200645667) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 7084333436405832597532) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (lf 7852564533)) (node (node (lf 87420906365063) (lf 7526983229984559317008) (lf 87420906365063) (lf 87420906365063)) (node (lf 385065) (lf 7084333437505344225310) (lf 385065) (lf 385065)) (node (lf 123709085556881) (lf 7674476113383164837896) (lf 123709085556881) (lf 123709085556881)) (lf 3162371)) (node (node (lf 117110136316053) (lf 9371900831738748370960) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 918834384642424872) (lf 135801968418983) (lf 135801968418983)) (node (lf 761933) (lf 101165136543766) (lf 761933) (lf 761933)) (lf 3457357)) (node (node (lf 1279072875734867980) (lf 7379517368183718068248) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362592311) (lf 9371900847131911159852) (lf 4362592311) (lf 4362592311)) (node (lf 15638257863) (lf 129753378816036) (lf 15638257863) (lf 15638257863)) (lf 918841536568459288)))) (node (node (node (node (lf 1204359) (lf 878297595452440606) (lf 1204359) (lf 1204359)) (node (lf 999903581552427150) (lf 9371864807339775852568) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 1071986469458493610) (lf 8781695115361749106744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11476787339) (lf 1144026468625399884) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 7527136358968959959068) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249731208) (lf 9371954895824997842998) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17114783987)) (node (node (lf 5435957261) (lf 94567664025616) (lf 5435957261) (lf 5435957261)) (node (lf 16308953267) (lf 7379562407478526738462) (lf 16308953267) (lf 16308953267)) (node (lf 12544200348022960848916) (lf 8707601867903835865096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326231)) (node (node (lf 87421443301523) (lf 7084261376612771282968) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638497305) (lf 6715398563727063498796) (lf 31339638497305) (lf 31339638497305)) (node (lf 23623114832) (lf 114360215797796) (lf 23623114832) (lf 23623114832)) (lf 3228003))) (node (node (node (lf 10000375941) (lf 116561319460904) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 7379409283991684235292) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 8265096203806836424750) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735147) (lf 135253889826896) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293049483) (lf 6420151563962208682000) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 117658213859356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 9371900858127027437632) (lf 114912724082885) (lf 114912724082885)) (lf 16577896633)) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 123155906297886) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 101164465455116) (lf 135804116164807) (lf 135804116164807)) (lf 3162407)) (node (node (lf 6715326495144419672198) (lf 6420241640352802766872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 127556503011396) (lf 1990891) (lf 1990891)) (lf 3391869))) (node (node (node (lf 10134610055) (lf 878307492533633076) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652258) (lf 6420241642551826022428) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 112162266251316) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 893009)) (node (node (lf 7527046286980976582794) (lf 7084252365015470014480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 6420241643651337650206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 8265096220299510841420) (lf 1712209) (lf 1712209)) (lf 210015244697662)) (node (node (lf 83418980840614172431630340) (lf 7527172381168909221904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 864786790262095912) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 82473304375316) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 101715094462613) (lf 7822203197156533583896) (lf 101715094462613) (lf 101715094462613)) (node (lf 499765) (lf 109962706092076) (lf 499765) (lf 499765)) (node (lf 16443547845) (lf 129757942218856) (lf 16443547845) (lf 16443547845)) (lf 900799095143424016))) (node (node (node (lf 84122371432581) (lf 13087801408) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766629) (lf 7895990175650529263644) (lf 7046766629) (lf 7046766629)) (node (lf 12101532530700077006856) (lf 8265006136212335362102) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16443662517)) (node (node (lf 96217938911367) (lf 9371657637358869921808) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444841) (lf 7822203200455068467230) (lf 4362444841) (lf 4362444841)) (node (lf 123159329734800) (lf 82472499068936) (lf 123159329734800) (lf 123159329734800)) (lf 3293443)) (node (node (lf 117110136283269) (lf 6346382606463792283672) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 918839882200645672) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 127553416003606) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 103364630315148) (lf 7896026202248525037592) (lf 103364630315148) (lf 103364630315148)) (node (lf 4228309039) (lf 6715425586424339398702) (lf 4228309039) (lf 4228309039)) (node (lf 16040911015) (lf 7674674288259443916838) (lf 16040911015) (lf 16040911015)) (lf 1143997876691820568)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 139648178307096) (lf 417827) (lf 417827)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 893005) (lf 127556503011396) (lf 893005) (lf 893005))) (node (node (lf 15944059559947) (lf 14362894422) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 8265006121918684200988) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 9371846814931498893376) (lf 15772246155) (lf 15772246155)) (lf 17114783959)) (node (node (lf 114908697059469) (lf 6715398548333900709904) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 7896071241543333707806) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 8560036922513145774088) (lf 134704470204565) (lf 134704470204565)) (lf 3440925)) (node (node (lf 100615985504407) (lf 7822131139562495524888) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 95669054717996) (lf 101717107974297) (lf 101717107974297)) (node (lf 827459) (lf 101166210285606) (lf 827459) (lf 827459)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 810742494416699427) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 7895918118056491204636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 9371954891426951331886) (lf 117111747289221) (lf 117111747289221)) (node (lf 139654017663206) (lf 129757942218856) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 95117487743109) (lf 7379382255796850196496) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 117661166649416) (lf 130306155323589) (lf 130306155323589)) (lf 2007273)) (node (node (lf 945853788350218387) (lf 7084369458605781860368) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 8265105202209998159902) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 129751768203276) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309867)) (node (node (lf 7896026205551489900678) (lf 7379472332187444281368) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 7852597349) (lf 127556637229126) (lf 7852597349) (lf 7852597349)) (lf 3506557))) (node (node (node (lf 13355901063) (lf 1144021519816441908) (lf 13355901063) (lf 13355901063)) (node (lf 2751782949) (lf 7379472334386467536924) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 116560312827956) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662515)) (node (node (lf 17043571204107) (lf 9371648630159615164432) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176664227982) (lf 7379472335485979164702) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (lf 17114718431)) (node (node (lf 99516339626131) (lf 7822338300747308433424) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1144009971319816232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1212436) (lf 1810525) (lf 1810525)) (lf 3522881)) (node (node (lf 84122707067016) (lf 6715425574329711493144) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 8265060173910305767468) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 6789149506826970382372) (lf 7986815079) (lf 7986815079)) (lf 13087408144))) (node (node (node (lf 684626317392527492) (lf 13423370312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825541129) (lf 7379508363183486566428) (lf 3825541129) (lf 3825541129)) (node (lf 128107132035271) (lf 8265042165009354391606) (lf 128107132035271) (lf 128107132035271)) (lf 134705544077493)) (node (node (lf 783713206245908618) (lf 819734300642836496) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 532525) (lf 7084360459103108497438) (lf 532525) (lf 532525)) (node (lf 102158438002440724053245970) (lf 90169080578056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3449251)) (node (node (lf 7822230220957683957892) (lf 7084252369413516525592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 13422362664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 6789140491931134230550) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 990895282651824268) (lf 105563317338136) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341871) (lf 7896017207143898185774) (lf 8523341871) (lf 8523341871)) (node (lf 7047028777) (lf 108862791794726) (lf 7047028777) (lf 7047028777)) (lf 878296495806578716))))) (node (node (node (node (node (lf 286739) (lf 918820090991370268) (lf 286739) (lf 286739)) (node (lf 1288063580368977934) (lf 109961363914776) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114341567) (lf 7896026214343152943150) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 107764488110136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 954875276826345539) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 7084369465202851627036) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 116560447045686) (lf 128106595131529) (lf 128106595131529)) (lf 65428660084791)) (node (node (lf 1140973581) (lf 1008885487810969616) (lf 1140973581) (lf 1140973581)) (node (lf 532497) (lf 9371756724247253647390) (lf 532497) (lf 532497)) (node (lf 14430134419) (lf 114358336749576) (lf 14430134419) (lf 14430134419)) (lf 3326217)) (node (node (lf 47832447000599) (lf 8264843990133075312664) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813353) (lf 1144026463994478632) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038111) (lf 8560117995003019984918) (lf 14967038111) (lf 14967038111)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 107214061027368) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9371954879332323426328) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 130307497500845) (lf 129755660517446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 24740957888517) (lf 1008922877850550356) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125925) (lf 9371846795140289593372) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (lf 140204310421687)) (node (node (lf 936828446616682632) (lf 7822203192758487072784) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93089501971846011145191444) (lf 112160789856286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 108860778528776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408159)) (node (node (lf 100615985488019) (lf 819738698689347608) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 6715425585324827770924) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892581) (lf 114361557975096) (lf 1892581) (lf 1892581)) (lf 3211639))) (node (node (node (lf 1543626759) (lf 1008900885470511148) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 819740897712603164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 9371765743541136310324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976937)) (node (node (lf 95118293049477) (lf 9371630615761105649680) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049810447) (lf 783713199668396062) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 9371909869724328706120) (lf 130305886822541) (lf 130305886822541)) (lf 208914994790492)) (node (node (lf 15944596496389) (lf 8264961079325340647440) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002839869819446395028) (lf 819749693805658152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 8707800028486463782924) (lf 761939) (lf 761939)) (lf 3424567)) (node (node (lf 31337759301641) (lf 8264916047727113371672) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 7379562415175108132908) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 130855843250256) (lf 15906709733) (lf 15906709733)) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 963877534855512118) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751782921) (lf 9371720694350722990108) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 9371909858729212428340) (lf 57729796874311) (lf 57729796874311)) (lf 2007157)) (node (node (lf 9961448974183116652550) (lf 6715326490739862650896) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385069) (lf 8264916051025648255006) (lf 385069) (lf 385069)) (node (lf 6510223377) (lf 8265105231896812109908) (lf 6510223377) (lf 6510223377)) (lf 17114603713)) (node (node (lf 117108525703317) (lf 123154966773776) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 1008905279020367912) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 114359142055956) (lf 6241820749) (lf 6241820749)) (lf 3457353)) (node (node (lf 1286173) (lf 8264952076524132401176) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 8707691955289546227748) (lf 7986798631) (lf 7986798631)) (lf 1144021517400522768)))) (node (node (node (node (lf 1204357) (lf 954870333855924252) (lf 1204357) (lf 1204357)) (node (lf 122056462221454) (lf 7822338305145354944536) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819226783) (lf 7527136368864564609070) (lf 12819226783) (lf 12819226783)) (node (lf 15906726059) (lf 8781587028970692018232) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 1008918477656555596) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 7822239228152575868956) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 8265096208204882935862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13798732086116386258998)) (node (node (lf 5435957263) (lf 6715389541134645952528) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 7896026205547059920926) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 6789140484234552836104) (lf 64327135158293) (lf 64327135158293)) (lf 3457297)) (node (node (lf 47830836371463) (lf 6420178589958019465240) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772715033) (lf 17046683688) (lf 31339772715033) (lf 31339772715033)) (node (lf 193520556802128) (lf 91270471270436) (lf 193520556802128) (lf 193520556802128)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 107215269134376) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 6641539521041959993372) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 123156980039726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307833036972) (lf 129756331606096) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 86321394720907) (lf 5829855753602429288464) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884109) (lf 8265060165114212745244) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 139650862661696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9372058511608756486326)) (node (node (lf 1543675923) (lf 7084360451406527102992) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 9371864810638310735902) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 130851011411976) (lf 65426780905495) (lf 65426780905495)) (lf 3195173)) (node (node (lf 118208171532423) (lf 10200875032) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 98967589650476) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 108864805060676) (lf 1925351) (lf 1925351)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 1008901980485435427) (lf 10134560903) (lf 10134560903)) (node (lf 127005338427527) (lf 954848888546983964) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 7896071253637961613364) (lf 127008023060679) (lf 127008023060679)) (lf 909393)) (node (node (lf 6346382602072256233604) (lf 6420169578360718196752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 954849988058611742) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2089087)) (node (node (lf 29139004465157) (lf 7822284257551779889168) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772796967) (lf 963864884028997672) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 91268994875406) (lf 1827037) (lf 1827037)) (lf 3391803)) (node (node (lf 1261038683667218440) (lf 7084333434206809341976) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 532541) (lf 7896071249239915102252) (lf 532541) (lf 532541)) (node (lf 16443613413) (lf 1949806) (lf 16443613413) (lf 16443613413)) (lf 107212047712272))) (node (node (node (lf 84122371432583) (lf 918841539252813888) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 7527055294175667142684) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 105565330604086) (lf 44535120437257) (lf 44535120437257)) (lf 7852433461)) (node (node (lf 96216999387271) (lf 86871082516496) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461201) (lf 7379481342685233922078) (lf 4362461201) (lf 4362461201)) (node (lf 123709085524113) (lf 78074452492296) (lf 123709085524113) (lf 123709085524113)) (lf 3187075)) (node (node (lf 99516339626117) (lf 9371954874934276915216) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 12214255656) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241755165) (lf 108861718052886) (lf 6241755165) (lf 6241755165)) (lf 3277139)) (node (node (lf 10478164998020038557708) (lf 7527091320773662916632) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362592303) (lf 8265105209906579554348) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831)) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 810734798842003486) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1941613) (lf 9003074058645175894072) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 14227767363) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 105563585773596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328511995280900106) (lf 109964048269376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16577880279)) (node (node (lf 5435957257) (lf 7822194185559232315408) (lf 5435957257) (lf 5435957257)) (node (lf 8929043885775664726162) (lf 7527136360068471586846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 6789149491433807593480) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424537)) (node (node (lf 100615582834835) (lf 7379409281792660979736) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953443865) (lf 7084333445201925619756) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321425) (lf 1343524) (lf 15101321425) (lf 15101321425)) (lf 3260771))) (node (node (node (lf 11074117765) (lf 123151745089571) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 7526983236581629083676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 9371900848231422787630) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735087) (lf 8707908152260916215888) (lf 8523735087) (lf 8523735087))) (node (node (lf 112710479093899) (lf 6641512492847125954576) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674252) (lf 123155772080156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082829) (lf 8265105220901695832128) (lf 114912724082829) (lf 114912724082829)) (lf 2023657)) (node (node (lf 12013723795) (lf 7822230214356251344912) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 107761535320076) (lf 135804653068487) (lf 135804653068487)) (lf 3326247)) (node (node (lf 7895918115861830975622) (lf 6641602569237720039448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371881738282) (lf 9371756731943835041836) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925315) (lf 129755526299716) (lf 1925315) (lf 1925315)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 918841538447507508) (lf 11208351879) (lf 11208351879)) (node (lf 1035923583015338118) (lf 6641602571436743295004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 7896125296833490157620) (lf 963880284776317062) (lf 963880284776317062)) (lf 860241)) (node (node (lf 7527046286980775231620) (lf 7526974222785304559632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 6641602572536254922782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 9371900864724097204300) (lf 53331750395977) (lf 53331750395977)) (lf 210015244632126)) (node (node (lf 86321931657363) (lf 109960827043856) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258007) (lf 11677319208) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 82473304375316) (lf 1827019) (lf 1827019)) (lf 3375425)) (node (node (lf 101715094462601) (lf 7895990173451506008088) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 130857453863016) (lf 16443547813) (lf 16443547813)) (lf 918813493921341456))) (node (node (node (lf 110510650499205) (lf 954868679756480547) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 9371729701549977747484) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 9371810780636921724982) (lf 114912455614661) (lf 114912455614661)) (lf 16443547861)) (node (node (lf 6420178585566483398790) (lf 774698303698042896) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3020234769) (lf 7895990176750040891422) (lf 3020234769) (lf 3020234769)) (node (lf 123159329702032) (lf 6124994647185017716744) (lf 123159329702032) (lf 123159329702032)) (lf 3326211)) (node (node (lf 6641530511650192507012) (lf 6420169582758764707864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 12885426216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 129752439291926) (lf 15101304989) (lf 15101304989)) (lf 3424599)) (node (node (lf 120956816359564) (lf 8264961083723387158552) (lf 120956816359564) (lf 120956816359564)) (node (lf 4228309023) (lf 7084360467899201519662) (lf 4228309023) (lf 4228309023)) (node (lf 16577781959) (lf 101166210285606) (lf 16577781959) (lf 16577781959)) (lf 1144021517937393688)))) (node (node (node (node (lf 7158066364012550996100) (lf 963857187447791646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7896161310237346398232) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 892973) (lf 129755526299716) (lf 892973) (lf 892973))) (node (node (lf 15944059559941) (lf 15033172035) (lf 15944059559941) (lf 15944059559941)) (node (lf 3020201997) (lf 9371810766343270563868) (lf 3020201997) (lf 3020201997)) (node (lf 1053954476615417994) (lf 112163071557696) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17114783927)) (node (node (lf 114908697059465) (lf 7084333429808762830864) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638464533) (lf 8265006123018195828766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 8707610875103090622472) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3473693)) (node (node (lf 118208171548823) (lf 8264852997332330070040) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 7822203208151649861676) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 114360350015526) (lf 942183) (lf 942183)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 878300894926897196) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8264852999531353325596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 7084369478396991160372) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144045712696983726) (lf 130857453863016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112709673787525) (lf 7526956208386795044880) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154436111) (lf 9371900838335818137628) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 123158724870216) (lf 114912724033677) (lf 114912724033677)) (lf 2007225)) (node (node (lf 1220629) (lf 7379517363785671557136) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 9371909846634584522782) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 90169349013516) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457325)) (node (node (lf 7896026205551422750854) (lf 7527046284777389129752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 7822239236948668891180) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 130855172161606) (lf 7047258149) (lf 7047258149)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 7527046286976412385308) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 117659824472116) (lf 1646665) (lf 1646665)) (lf 16577880275)) (node (node (lf 17043571204103) (lf 711647908646338576) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959233624260750) (lf 7527046288075924013086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 139652204838996) (lf 5436448785) (lf 5436448785)) (lf 17114718399)) (node (node (lf 117108525670547) (lf 8265060158517142978576) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 819754091852234792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321749) (lf 8707601874500905631764) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 101165338640532) (lf 7084360455804573614104) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 9371864818334892130348) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 91270471270436) (lf 7047274567) (lf 7047274567)) (lf 954842291477176336))) (node (node (node (lf 900799099506311300) (lf 1008916280780783688) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046897705) (lf 98966515908636) (lf 7046897705) (lf 7046897705)) (node (lf 114912455614601) (lf 112162400469046) (lf 114912455614601) (lf 114912455614601)) (lf 1103514964915290292)) (node (node (lf 783713206245908614) (lf 864770297587630096) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 368657) (lf 7527082316872943042590) (lf 368657) (lf 368657)) (node (lf 14430150867) (lf 91268592222216) (lf 14430150867) (lf 14430150867)) (lf 3514795)) (node (node (lf 1237015) (lf 7526974227183351070744) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1144024264971190312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321431) (lf 90170020102166) (lf 15101321431) (lf 15101321431)) (lf 3490139)) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 7084369475098456277038) (lf 8523341855) (lf 8523341855)) (node (lf 13282128667113555558440) (lf 127554489745446) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878297595318222876))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918841536836894748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 7822320290746845429784) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 7315742763) (lf 108863999754296) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 954875284275494988) (lf 2885787659) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 117659958689846) (lf 128107132035209) (lf 128107132035209)) (lf 69826975031351)) (node (node (lf 44531361898509) (lf 1143993478645350416) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 7084369466302363254814) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1114120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3178765)) (node (node (lf 30238650327059) (lf 9371648634557661675544) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 14227767336) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587295) (lf 8781478923887937257494) (lf 17114587295) (lf 17114587295)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 98959536488483) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 711654505716105244) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9371864819434403758126) (lf 1728707) (lf 1728707)) (node (lf 130307833233612) (lf 130855172161606) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 42333143932933) (lf 1144031961552699459) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460010125) (lf 112160655638556) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (lf 140204310323415)) (node (node (lf 114358941237388) (lf 8264925050528321617936) (lf 114358941237388) (lf 114358941237388)) (node (lf 93091568025198314593337364) (lf 7822338308443889827870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 114358336749576) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3440927)) (node (node (lf 118208171532435) (lf 864774695634141208) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 1925349) (lf 1507384) (lf 1925349) (lf 1925349)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 1008913530458210348) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 864776894657396764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 7527136372163099492404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449976913)) (node (node (lf 112710479093893) (lf 5829873768000938803216) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 864777994169024542) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9371954905720602493000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 208914994659388)) (node (node (lf 29139004497941) (lf 9371765723749927010320) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 864785690750451752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 101164599672846) (lf 761931) (lf 761931)) (lf 3211577)) (node (node (lf 31337759285257) (lf 9371720692151699734552) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 134154378182736) (lf 16443580645) (lf 16443580645)) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 1008913531129298998) (lf 40134926082057) (lf 40134926082057)) (node (lf 7046766631) (lf 6641611578635998052380) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 9371954894725486215220) (lf 44535120453641) (lf 44535120453641)) (lf 7852679253)) (node (node (lf 87420906365067) (lf 7084261372214724771856) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362461225) (lf 9371720695450234617886) (lf 4362461225) (lf 4362461225)) (node (lf 123709085556937) (lf 9371954912317672259668) (lf 123709085556937) (lf 123709085556937)) (lf 1843393)) (node (node (lf 99516071190661) (lf 139647641436176) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 1144013269854748712) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 129752305074196) (lf 761941) (lf 761941)) (lf 3244363)) (node (node (lf 1279072873654419468) (lf 9371756720948718764056) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 864795044384964764) (lf 7896161321232462676012) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16040927463) (lf 108862657576996) (lf 16040927463) (lf 16040927463)) (lf 783709901133471768)))) (node (node (node (node (lf 1597573) (lf 1008913529384468508) (lf 1597573) (lf 1597573)) (node (lf 122058542669974) (lf 7896125281440327368728) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325167) (lf 105564793733166) (lf 17114325167) (lf 17114325167)) (node (lf 16040943819) (lf 135252279214136) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 1008918479804039244) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 8264961085922410414108) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 8265105215404137693238) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13798700558169410289718)) (node (node (lf 1140957193) (lf 7084324422609508073488) (lf 1140957193) (lf 1140957193)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 90169080578056) (lf 64327135043605) (lf 64327135043605)) (lf 3522833)) (node (node (lf 47832447049751) (lf 6641539518842936737816) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 1008923970718318632) (lf 35737953542185) (lf 35737953542185)) (node (lf 23623114844) (lf 101166076067876) (lf 23623114844) (lf 23623114844)) (lf 3162467))) (node (node (node (lf 11074084997) (lf 112163272884264) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 6715326497336932417564) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 139649654702126) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307430383788) (lf 130855843250256) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95117487743115) (lf 684626310882066448) (lf 95117487743115) (lf 95117487743115)) (node (lf 846771849111306380) (lf 9371864809538799108124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827885064449117683724) (lf 7896161332227578953792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023669)) (node (node (lf 10134659219) (lf 7379508356586416799760) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 1540278906820018198) (lf 8707908112678497615880) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3260709)) (node (node (lf 118209782210711) (lf 1008889885857480728) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 7822230229749414133804) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 114362363281476) (lf 1990887) (lf 1990887)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 1144021519413788718) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 1008892084880736284) (lf 127005875298439) (lf 127005875298439)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (lf 7315726417)) (node (node (lf 7526974222789667537028) (lf 6641530507245635469328) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 1008893184392364062) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 139651667968076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 210015244697710)) (node (node (lf 46731190509573) (lf 8265006115321614434320) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772698647) (lf 1008900880973791272) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 114358739402766) (lf 1810643) (lf 1810643)) (lf 3506491)) (node (node (lf 1261038683667202056) (lf 7527055291976643887128) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4094074925) (lf 8265006130714777223212) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 1998964) (lf 15906676933) (lf 15906676933)) (lf 878296495001272336))) (node (node (node (lf 110510650499207) (lf 12885426211) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825541157) (lf 95667980976156) (lf 3825541157) (lf 3825541157)) (node (lf 57729259970569) (lf 7822284278442500816950) (lf 57729259970569) (lf 57729259970569)) (lf 13724904574675183108148)) (node (node (lf 96217938927759) (lf 7822131135164449013776) (lf 96217938927759) (lf 96217938927759)) (node (lf 532527) (lf 7527055295275178770462) (lf 532527) (lf 532527)) (node (lf 123159329734856) (lf 78074452492296) (lf 123159329734856) (lf 123159329734856)) (lf 3227907)) (node (node (lf 117108525670533) (lf 5829873772398985314328) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1008906378532012072) (lf 105015642742935) (lf 105015642742935)) (node (lf 761885) (lf 114359276273686) (lf 761885) (lf 761885)) (lf 3391829)) (node (node (lf 103914386137229) (lf 100065759117336) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 8707908128071660404772) (lf 16577847527) (lf 16577847527)) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 918821190502998046) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 117657945423896) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 9371810776238875213870) (lf 106115624304824) (lf 106115624304824)) (node (lf 893035) (lf 108864805060676) (lf 893035) (lf 893035))) (node (node (lf 909820592747806859) (lf 14228676692) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1417261) (lf 7822284264148849655836) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 7896107289032050409536) (lf 15772262603) (lf 15772262603)) (lf 16577880247)) (node (node (lf 10035389073414974177288) (lf 8264916043329066860560) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 7674593206973476683784) (lf 117112149942421) (lf 117112149942421)) (lf 3375389)) (node (node (lf 118207768879251) (lf 7526983234382605828120) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 7379481350381815316524) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305041) (lf 127554355527716) (lf 15101305041) (lf 15101305041)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 123158389325864) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049378) (lf 86871887822876) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 8265105211006091182126) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773485231) (lf 8781695128555888640080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835723) (lf 6715299469142098378768) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 139648446742556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 9371909865326282195008) (lf 130305886871749) (lf 130305886871749)) (lf 2023609)) (node (node (lf 14161207443) (lf 8264952072126085890064) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 8265096195010743402526) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 114358605185036) (lf 135804116066455) (lf 135804116066455)) (lf 3162411)) (node (node (lf 7896026205551489900690) (lf 6715389545532692463640) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 7084369473998944649260) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 114362497499206) (lf 1990851) (lf 1990851)) (lf 3441021))) (node (node (node (lf 13355835527) (lf 963869282075697204) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 6715389547731715719196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 8265060178308352278580) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7986913395)) (node (node (lf 7527046286980976582788) (lf 85771570872336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 6715389548831227346974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 9371909871923351961676) (lf 5436448841) (lf 5436448841)) (lf 1720444884563640382)) (node (node (lf 99516071190675) (lf 9371846788543219826704) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 963865983540641832) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 101165002326036) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 101715094446217) (lf 8264925054926368129048) (lf 101715094446217) (lf 101715094446217)) (node (lf 499757) (lf 7822338316140471222316) (lf 499757) (lf 499757)) (node (lf 15369543845) (lf 130857722298476) (lf 15369543845) (lf 15369543845)) (lf 918841536031588368))) (node (node (node (lf 110511187370117) (lf 1144021520621748288) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999397) (lf 6715425576528734748700) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 7527172402059630149686) (lf 128106595147973) (lf 128106595147973)) (lf 16443547829)) (node (node (lf 711647915559436422) (lf 783705503087001616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 368681) (lf 8264925058224903012382) (lf 368681) (lf 368681)) (node (lf 1008921229187940496) (lf 6789077433839769534472) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 6641530511643681980440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 963875879145439272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 130851950936086) (lf 14832804045) (lf 14832804045)) (lf 3490135)) (node (node (lf 120958896808084) (lf 9371765728147973521432) (lf 120958896808084) (lf 120958896808084)) (node (lf 8523341879) (lf 7527082325669036064814) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 8560118003799113007142) (lf 16577781927) (lf 16577781927)) (lf 878288799225069596)))) (node (node (node (node (lf 872488965) (lf 1008913529518686238) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 9371900836136794882072) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 9371846805035894243374) (lf 680003) (lf 680003)) (node (lf 7315497005) (lf 130855037943876) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957921293) (lf 15033983072) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234853) (lf 7527172387765978988572) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 7822338327135587500096) (lf 1679437) (lf 1679437)) (lf 16577781975)) (node (node (lf 114908697043081) (lf 7379481334988652527632) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 9371810767442782191646) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 8560117987306438590472) (lf 990909030104334484) (lf 990909030104334484)) (lf 3490077)) (node (node (lf 100615582834823) (lf 9371657641756916432920) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 7895990184446622285868) (lf 106115288719513) (lf 106115288719513)) (node (lf 843843) (lf 1359910) (lf 843843) (lf 843843)) (lf 3178869))) (node (node (node (lf 7231862348606289805445) (lf 918828887084392492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 7527091336166825705524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407344877742) (lf 8781713156148537688168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 8265105201110486532124) (lf 7449468967) (lf 7449468967)) (node (lf 130306960662733) (lf 139651399532616) (lf 130306960662733) (lf 130306960662733)) (lf 16443580601)) (node (node (lf 15944596496403) (lf 7527091316375616405520) (lf 15944596496403) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 9371954882630858309662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 7674674273965792755724) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391797)) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7896026213243641315372) (lf 1564843) (lf 1564843)) (node (lf 7852630117) (lf 1704016) (lf 7852630117) (lf 7852630117)) (lf 3359103))) (node (node (node (lf 1122313) (lf 918841538581725238) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 94568469331996) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 123157382692916) (lf 44535120453701) (lf 44535120453701)) (lf 16577880243)) (node (node (lf 25840603766799) (lf 6346391609265000529936) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485289) (lf 94568603549726) (lf 3154485289) (lf 3154485289)) (node (lf 6510223433) (lf 123159664394326) (lf 6510223433) (lf 6510223433)) (lf 1148553160883421374)) (node (node (lf 117110136283283) (lf 9371864802941729341456) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 864790088797028392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321741) (lf 7674674278363839266836) (lf 6510321741) (lf 6510321741)) (lf 3178821)) (node (node (lf 828746454143238280) (lf 7527082313574408159256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 116559775957036) (lf 12953559197) (lf 12953559197)) (node (lf 7986864231) (lf 8560036937906308562980) (lf 7986864231) (lf 7986864231)) (lf 954870333050617872))) (node (node (node (lf 900803497552822404) (lf 1144024269602144328) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046766601) (lf 7822230220953321111580) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147913) (lf 7896125297933001785398) (lf 128106595147913) (lf 128106595147913)) (lf 2023543)) (node (node (lf 783713206178758790) (lf 918813493921382416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362412049) (lf 98966650126366) (lf 4362412049) (lf 4362412049)) (node (lf 16309199059) (lf 101164197019656) (lf 16309199059) (lf 16309199059)) (lf 3547567)) (node (node (lf 17044108140563) (lf 85772107743256) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 13690830888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114603743) (lf 8781397859094644441110) (lf 17114603743) (lf 17114603743)) (lf 3318163)) (node (node (lf 157232243326990) (lf 7896071238244798824472) (lf 157232243326990) (lf 157232243326990)) (node (lf 12953575607) (lf 7527091332868290822190) (lf 12953575607) (lf 12953575607)) (node (lf 15638257865) (lf 130853024677926) (lf 15638257865) (lf 15638257865)) (lf 878300893853155356))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (node (lf 122606218043535) (lf 9371846792941266337816) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 9371765740242601426990) (lf 12819292319) (lf 12819292319)) (node (lf 16040960235) (lf 114361557975096) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 963882476215304259) (lf 2885804043) (lf 2885804043)) (node (lf 11745468587) (lf 7527091322972686172188) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 123157516910646) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 65427854778423)) (node (node (lf 1140973577) (lf 6420241635954756255760) (lf 1140973577) (lf 1140973577)) (node (lf 3691421747) (lf 7527091324072197799966) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 47830836371475) (lf 711652306692849688) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558569) (lf 14362001448) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 108861718052886) (lf 1843297) (lf 1843297)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 98960543219752) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 6346391615862070296604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 116559910174766) (lf 1613893) (lf 1613893)) (node (lf 130307833233580) (lf 134153707094086) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 42334217805837) (lf 1144037463741677664) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 7822338307344378200092) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 117660629778496) (lf 59928820162573) (lf 59928820162573)) (lf 140204310323383)) (node (node (lf 114358941237384) (lf 9371729694952907980816) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568025198314593222676) (lf 7896125284738862252062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (lf 3490079)) (node (node (lf 118209782145171) (lf 900803493189976088) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 7379508371979579588652) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 127555697705016) (lf 1990885) (lf 1990885)) (lf 3342711))) (node (node (node (lf 2617434119) (lf 918829986596020270) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 918820090991149084) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (lf 909421)) (node (node (lf 112711552835717) (lf 702640709391581200) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 918821190502776862) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 208914457788476)) (node (node (lf 46731190542357) (lf 7527136352371890192400) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 918828887084204072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 114358739402766) (lf 680011) (lf 680011)) (lf 3277113)) (node (node (lf 1261021641035644936) (lf 6641611576436974796824) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575917) (lf 105564659515436) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 1900648) (lf 15638241477) (lf 15638241477)) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 1144021519950659638) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 6715398554930970476572) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 7379562420672666271798) (lf 57729259986953) (lf 57729259986953)) (lf 7852679221)) (node (node (lf 96216999387275) (lf 7379409277394614468624) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154452497) (lf 6715398556030482104350) (lf 3154452497) (lf 3154452497)) (node (lf 114912724066449) (lf 76974940848136) (lf 114912724066449) (lf 114912724066449)) (lf 17047486656)) (node (node (lf 117108257235077) (lf 8265096187314162008080) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 864791188308672552) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 9003074038853966594068) (lf 6241820701) (lf 6241820701)) (lf 3342667)) (node (node (lf 1279072875734867988) (lf 7084369463003828371480) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 127554355527716) (lf 16577798375) (lf 16577798375)) (lf 918817891967852568)))) (node (node (node (node (lf 1138823) (lf 1144021518205829148) (lf 1138823) (lf 1138823)) (node (lf 122058542669966) (lf 8265060162915189489688) (lf 122058542669966) (lf 122058542669966)) (node (lf 17114325151) (lf 7822284274044454305838) (lf 17114325151) (lf 17114325151)) (node (lf 16040943787) (lf 8707908139066776682552) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 1144026463994478659) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 9371765730346996776988) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 9371909859828724056118) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13798732086115580952630)) (node (node (lf 44531361882121) (lf 7527046280379342618640) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 9371765731446508404766) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 8560027915313891016712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3277077)) (node (node (lf 84023517546404981246148614) (lf 6715326495137909162008) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 1144037459110920232) (lf 35737953542169) (lf 35737953542169)) (node (lf 193520556802128) (lf 108862657576996) (lf 193520556802128) (lf 193520556802128)) (lf 3195235))) (node (node (node (lf 13221568645) (lf 1335336) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 7084261378811794538524) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 7896161322331974303790) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 134154378182736) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 6346364587667236257808) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 116558702215196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114897932) (lf 8265096213702441074752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577896681)) (node (node (lf 12013707411) (lf 7527082309176361648144) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 117658348077086) (lf 134702322573477) (lf 134702322573477)) (node (lf 1540295949585891350) (lf 78074720927756) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3326245)) (node (node (lf 118209782145159) (lf 1143997876691861528) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 7896017206044386557996) (lf 499763) (lf 499763)) (node (lf 1892547) (lf 1605700) (lf 1892547) (lf 1892547)) (lf 3375485))) (node (node (node (lf 13355786375) (lf 864790088797028387) (lf 13355786375) (lf 13355786375)) (node (lf 819750800901554310) (lf 1144000075715117084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044231) (lf 9371810779537410097204) (lf 127008023044231) (lf 127008023044231)) (lf 893033)) (node (node (lf 7527046280383705464964) (lf 6715317483540607893520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 1144001175226744862) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 7896161338824648720460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1720444884563640382)) (node (node (lf 46732801187861) (lf 9371810759746200797200) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 819750793317302312) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 3522875)) (node (node (lf 84122774184073) (lf 95667712540696) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 2015350) (lf 15906676901) (lf 15906676901)) (lf 878297594512916496))) (node (node (node (lf 110511187370119) (lf 12885450816) (lf 110511187370119) (lf 110511187370119)) (node (lf 2751766537) (lf 7822203199355556839452) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874249) (lf 7896071254737473241142) (lf 57729796874249) (lf 57729796874249)) (lf 16443662549)) (node (node (lf 96217938911371) (lf 8264852992934283558928) (lf 96217938911371) (lf 96217938911371)) (node (lf 385041) (lf 95668115193886) (lf 385041) (lf 385041)) (node (lf 114912656949392) (lf 81372987424776) (lf 114912656949392) (lf 114912656949392)) (lf 3260675)) (node (node (lf 117110136348821) (lf 702645107438092312) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 1144014369366392872) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 1228822) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 121506572181645) (lf 7822239225953552613400) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 16040911047) (lf 8781695104366632828964) (lf 16040911047) (lf 16040911047)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 565315) (lf 7527172397661583638574) (lf 565315) (lf 565315)) (node (lf 893029) (lf 114362363281476) (lf 893029) (lf 893029))) (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (node (lf 7315234859) (lf 7896071240443822080028) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (lf 17114783975)) (node (node (lf 79724190736521) (lf 9371720687753653223440) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 7822284265248361283614) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 91268592222216) (lf 121510330671253) (lf 121510330671253)) (lf 3391773)) (node (node (lf 87421443301511) (lf 86871619387416) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 7527055302971760164908) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095056) (lf 129753378816036) (lf 123709958095056) (lf 123709958095056)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 783720896249823267) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 7822131141761518780444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 9371909855430677545006) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203773452463) (lf 8781713142954398154832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321394720901) (lf 7084234350616960499728) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 7896161312436369653788) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 112163608428616) (lf 130305886871693) (lf 130305886871693)) (lf 16577798329)) (node (node (lf 14161436819) (lf 9371756716550672252944) (lf 14161436819) (lf 14161436819)) (node (lf 101716973625493) (lf 9371900839435329765406) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 1146892) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244331)) (node (node (lf 7896026202252887867526) (lf 7084324427007554584600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 7527091331768779194412) (lf 1548467) (lf 1548467)) (node (lf 8929278100447367282850) (lf 1622086) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473789))) (node (node (node (lf 11208417415) (lf 1008913530995081268) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 7084324429206577840156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 9371864822732938641460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662547)) (node (node (lf 1171471) (lf 7822122127965194256400) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 7084324430306089467934) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 117661971955796) (lf 6510223437) (lf 6510223437)) (lf 17114783983)) (node (node (lf 117108257235091) (lf 112159850332176) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 1008901980485435432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122060556353738) (lf 114359142055956) (lf 122060556353738) (lf 122060556353738)) (lf 3506497)) (node (node (lf 828746454143238280) (lf 9371729699350954491928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 7896125292435443646508) (lf 499741) (lf 499741)) (node (lf 9003074085041038983332) (lf 135255903092846) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 13422362691) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 7084360458003596869660) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 109963377180726) (lf 110514274869385) (lf 110514274869385)) (lf 16443416757)) (node (node (lf 783705509597364358) (lf 810727101253877776) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362444817) (lf 9371729702649489375262) (lf 4362444817) (lf 4362444817)) (node (lf 5839167571) (lf 82472499068936) (lf 5839167571) (lf 5839167571)) (lf 3416479)) (node (node (lf 7822230218758660702340) (lf 6715317487938654404632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 1008911876090232872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 134150485868566) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 120958896808076) (lf 7527136356769936703512) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228243487) (lf 98967723868206) (lf 4228243487) (lf 4228243487)) (node (lf 15503777959) (lf 8707691956389057855526) (lf 15503777959) (lf 15503777959)) (lf 107212853018652)))) (node (node (node (node (lf 1409359877) (lf 1144001175226966046) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 8265105198911463276568) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 112161863598126) (lf 1614019) (lf 1614019)) (node (lf 7315497005) (lf 114362497499206) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143965709) (lf 17046683715) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315234829) (lf 109961632350236) (lf 7315234829) (lf 7315234829)) (node (lf 44535388921925) (lf 7896125303430559924288) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943)) (node (node (lf 79724123619464) (lf 7527055287578597376016) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864341) (lf 109961766567966) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 8707691939896383438856) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3522845)) (node (node (lf 118207768879239) (lf 774702701744554008) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526455) (lf 8264925065921484406828) (lf 12953526455) (lf 12953526455)) (node (lf 942147) (lf 127554489745446) (lf 942147) (lf 942147)) (lf 3228021))) (node (node (node (lf 2617319431) (lf 918841537910636588) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 774704900767809564) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 100067638165556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139654017663150)) (node (node (lf 112710479126669) (lf 7822104113566684741648) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468943) (lf 9371909845535072895004) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323533) (lf 8265096218100487585864) (lf 130306155323533) (lf 130306155323533)) (lf 1908921)) (node (node (lf 29139004465171) (lf 100065222246416) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 783720896249823272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 108861046964236) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3424565)) (node (node (lf 13745439023113) (lf 7822194189957278826520) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 127557308317776) (lf 7852564517) (lf 7852564517)) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 12214255651) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 7822194192156302082076) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 139650057355316) (lf 57729259987013) (lf 57729259987013)) (lf 16309182643)) (node (node (lf 25840603750411) (lf 6420178585559972954128) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362461229) (lf 7822194193255813709854) (lf 4362461229) (lf 4362461229)) (node (lf 53331750363153) (lf 139652339056726) (lf 53331750363153) (lf 53331750363153)) (lf 2089185)) (node (node (lf 86321931657349) (lf 116557896908816) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730988573316399126) (lf 900818886352863272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794717) (lf 8707691946493453205524) (lf 794717) (lf 794717)) (lf 3342661)) (node (node (lf 101165338640520) (lf 98966247473176) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058221) (lf 117659287601196) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 8707610890496253411364) (lf 7449927751) (lf 7449927751)) (lf 1008913528579162128))) (node (node (node (lf 900803498022609030) (lf 13690830915) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57728185999369) (lf 8264952078723155656732) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 8265060179407863906358) (lf 128107132035269) (lf 128107132035269)) (lf 69826975260759)) (node (node (lf 1187857) (lf 9664004112) (lf 1187857) (lf 1187857)) (node (lf 532521) (lf 7896017198347805163550) (lf 532521) (lf 532521)) (node (lf 14295916691) (lf 107761266884616) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 30238650343447) (lf 7822122132363240767512) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 963882476215304232) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 7674674279463350894614) (lf 15101321375) (lf 15101321375)) (lf 3375457)) (node (node (lf 157234323775510) (lf 8265006119719660945432) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953575599) (lf 100067235512366) (lf 12953575599) (lf 12953575599)) (node (lf 15638241481) (lf 135251071254566) (lf 15638241481) (lf 15638241481)) (lf 878301993364799516))))))
set_option maxRecDepth 524288 in
private def p32044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e243a647338ea21cca792c5811de93b3e03c800901ed3ade10e83711d9d0d9610e83650bea0942316c5790c59143e28787810edb1ecc3b646578cae155c09a85049d5b016c75b45178a2e3d3a121c21504851eb610e83631d591e8e04785568f1f015475c47118c0e3c92346c6090aad14ce30386248a6314cc29844558aea147a0c7c421009e1152001c5dd0c061a343d187a70f5a1d443c787110b42000c0c74f91802a03f23a4c7bf0e920eca7c7c5b10c793e3621085e908fa11527c5c21d1d593e2635083788a4b073c03e45218a4215342924f878d4214f2221c41f08853e162bb81f29f07169431e4f818aaa154c29b4f7f877e0b427bec3b905a13dee1fe8373076e10527bcc3510d19177e20f80350bbd0cd619a832b07810aae15586269eef0d841e045df89861102298c5310aad11262ef84489eeb06840ef436f8d2216da1b4c36906de0f027b9c4750c011e863ce87ab0f413dc6303863c9dcb07447724f6f8bca18f27b6c7170e451a3e14783c08d1707b40bc459b8d1e166c34547978bd63bb212ac21d04a91ca6207853f8b0a083229ec53d0aa214fa380c05b0e51190627d853a8bb7107c32040698bb601043cb80690efa1c021bdc04b00f90de61bc83bb06f53dae01481171e7516ee10985ba8e131e943844f698016001c0d84f67800e06ca228c42108a10d1e02a845486870d1c1db83429ecb15bc7b1c57b0b2d3ab602d8eac9ec3066c2c1853a9ebf058c2bb851e9ebb0f2c1ea8ba4837336940e28d58836b06e400881b49eb73d6c7ae8d9504e6369a7aec27704fe36327adcd0719fa09d467c4f59843600cc1194f5787220e0c1c689e69eab35646d281c11add3d4e09681728e7715bc2cb462d802a02cc731462b8c5a169431545fb8f361cea2edc5db0bf53d462ea823a9e9f14542ab4f4d8116032a7a5c3b51e9315fc1074f47880a0dca7a2c12d03653d0e2d185a50c753d0627184db19953cfe09681769e7b022c07b4f3b8116033a3d8c3b30f621eba73cce790aad3cc60ad8f309e730ffc2574f37883e15bc2b884448e9f1f1c1d9875b0e9d3cd61ac8f338f861d0e3d487429e6315dc0fa4f2f86e21b02796c57f0b2d3cae04580cc9e5313f43304f27811603d2792c6d70c713c8e10f828900353c861ff8414889310642244f1f86120f0237fc21d0be216da31fc63f0dfd1b6636c80fa9e3b004400a80f49e370a1c1684f1989c623fa78bc50f0f6a1dbe3d4876e8f631efc3a446f78f621bdc78ac7810b193c4e1e484129e23157c361442b882e10aa3b0c7ab0ec13c3e7878d9f04b23652787c27104ca362a786c63d050e0f0232bc6570aad16ee18d85bb004a089a785cf0b0222040c6a34f0b9a5e042c69a40d5825a05d2068c0d100120352398c4070e613c262ba842d098d3c1e1f9817f03fd3c161ea861f0d8d3c0e3c387890ead12be14382d6895b12b42a284ae9e03156c2c440818df21c9203fc081000e01fa77fc039087d116602c84589dfb163c77dc6d31df31ef43bf4ef78f061c4e3d4871288b3108429a85f308b13bd620686dc9de7171c21e4ef18b921802777c21d04a53bb610e8eec8bef08742fb82529ddb0d8c12a4eeb843a17ac1294ee98cee1b02773c30906e91d1601c81768e571cac3a24ee5825a06da3a3c7990e8d093e10e824e9dc713ec2ab4ee18b9a13042224edf8baa00ec220472b8f5a1caa23cc4791dbb17a476d472f825e0f0237ac6f50e5d1dd604980f48e431dd439044538842114a76dc42108a93b462f785f705a51ca62108ed08dfb1ca42c786fd0f153b0676087209db318bc16b4ed78efe163a76ac01503613b4e303863884af095c2f885f50db93b462fb84549d9f17d412a4ecd843a095a765c13303613b2609681b09d8f13942cb4ec58ae63912761c3e31c853b063df877e9d7f05b40ad801a9d7b055c0b3801a9c8715dc7214ebb8aea147275cc42108b13aa6754858e9d6f10842fb84589d6b08742fb82569d6713ec29147078f4a1c1a758c3a9135d1c3e3cc870e9d5f15c42634ead8bee09523b8c7bf0ee13aae38b87809d5339543c047758f7e1eba3b9c7890ee91be637c87729d4f15e4752c3dd03ed3a8e1ed8e809c8f15e47234ea19d2a3a7e30386269d3b1cfc3d487b49d3737443238dd29d330a1c1694e978b5a16c431c4e958b46169431c4e938df61ee2748c0970c263a02747c17108721492738c3d31ce13a363de87ae9d170f6c20a4e8987463932743c3bf05b53a1606281f69d07087c11083c09d030a1c1594e7f809201ec00480f49cc30fa47304e7d9cce104a39ac7550e2f1ecc38b46eb8dd61cd41424e7b81e2083a73cc13504191cf63d9873c9cef108c21285569ceb13dc2974e738276198c28f4e718ada186c3634e6f861239b614383df078139ae2b681e69cd304ec0e44e679caa1d52732c3e102c207d2731c1f703e60f840bb4e61860e0d6272fc56d0d8939760b481e08e63066410646418ba2110a31fc7ab0e6103ee31f85ab0c8103e607c800f01f51d6637e87588f1b1bac3c685a09cb706740ef4e59825a006a72bc4fb0a3d39563d987b09ca71d4c728c7bf0e41393e3e287278f121c9a3dec7bf0f7939361ec84149c970f7c1574e498f7a1efc3a94e47819239161f181f68df71bec38e4e4382c607d2720c5610792079a71fc3ed03fd) (ReplayFast.packedGroup 6 0x16c433d449f8ba608ea16cc547093e144216ac2d9077a0b5285ac1631f09427e1f0909e9e0b15747548f04a0eb41d436350b382c61472858c19f03bd42be2b98e64a15b02fc0f950ab87fe0b4a854c5f504a1429e2818138a14b014c12745138a261ed2851c63321430fec369509f82c207c282bc13b20ad42761ff8e88a13715a4363465b8cb6141276cc0d71db1426602b824e846b173c11a5097827607c284ac0bf1d4d424e2b48f04a1231ad429e508f8cd63a72289c76f0a253d1e1238f46a11b01c4094508b87de1b427e1c3fd1f8542261e8866b0d8914be3b9852ea10f0f8c05e81f102a6057c0358f2320c5421627485710b2d41fe05c907ea1070a1c20682d6a10318cc369507f815a006a83ec49720f7132c83cc4c720ef173422150758e961ee2839c67d02f60de2799cf330da141c60b4851ea0df15cc76281f5006202c40a9801a9d3b0f4474e86c48e4b1d0c392506d8ba21102834c3e320d141ae27f8138a0d315cc811506787521052831c0bd03e2418c1595065a0c20ab2831c2ad02be41862e78238a0bf0f5c2b6905d8c261b1a82dc1610681416627d8538a0af198c1a05055817a07c2829ce85099541460b48340a033169c80c504f809203f2826c7510b11412e19b9049806e08e2823c3fd073e1052822c57f0e61410e34283070d9d40b6205902ca0830fec368903f9c9e080281ec613056540ee0a281e69d3b3a741925039868a0efc1575037877a0aba81ac16f03e940ce74686c4a0630ffc16b502f8d0a1b4218bc5510a350a8618b82a08ac70f342b180a7029e07aa816c0ed1e9140ae07682d6a0533a543bb50278bd609423b9c7730f8940962f9818ea04702f40fb5021855a407e1458624a03b147c28d901b80721e9280cc5b10c49405e1fe83971c9908ce01b8232a02b0fec10186d1202705ec33e8376a02315cc0fb500f80b2114a806c1cf1e89402e2e4863f805a08da22bc47d08ad089e113831d0c7d07be018817903de155a72cc0511cb1402609783129f2301447c881baa00f0154737478780a61e1a345c0310d1605e474187989f1f16b47c75005806608da801c5d304693dce2e38f729ff317547fc50018b06083a7ffc0070471196632c83128d1700c43454ffd806a10fa7fdc5d500761112307c60f05253fe601d844288ff171c23f87788a3300e428c4779806a1de27fac5c71fe9089e18e82268b83016476e442b8b8210aa113c5bf044d3fde24a86108e570c241bb463f8e560e52120c0670c7e09027fac47508813fce374870501513fc6184840506ed3fbe2a5853a9fdb0f7c7404feb818213227f4c19502713f9e02581d300f93f96016804d1fb53f8e2e482369fc315442cb4fdf839e01e27eec04b00f53f6e2f585c91fb3095477782390e9a08da7ebc5d504713f561ed84151fa70ef415946cf8e9e1b3a7e8c02f090201ea7e7c5d5046d3f3602581d300f13f2e01682329f93013403c4f8d809e3e327e3c04900f13f160b084cf87c215e40fa44c98992153c2674deb8be23b3215bc12d056e3d123c3c2cd0f0d35ee6f58d7a9f870e7420a4fc18b1a1ce43c04fbf86120cf27dec3111e513eee14785b69f7316ac312408d8c1e02341494fb788120f027dac7171c813ece1dc81f69f6317bc75c4faf881e3eb62c2820e9f5715c42624fa982ba04e2376c7470009038e37680e29f4f00bc7d2c5c708813e8e20582089f430f740fa4f9f880208226f5c52b1bd53e7618581389f370c3c09c47898f1237841328dd88e1315e40f946ed8e121bb27cac5751d1f14742aa84c69d0b154c2cb4e7b8afe082a28cc5190bb53986027845288af013c22b4def8b0a08423dfc49701291ece2e186008f57194c3258dee8f5309846c547a58b9a11023cdc5e50c021b7c74a47998156006a3cac7c10f27395473847918ae607ca3c4c27b04c237723c3c5f11ddd1df6387800488af17a422b477b8ac2163232bce770cad01a6233806884af087412b4779883e3e523bbc5e50c011dae2ba8e8e845315e47424213842608a2113c213044d09161c08e60842b08541224241842a09023adc40b1cf51c7e3ad871e8e1b1d6c386474b8f121d2a3a8c7890f0d1bce3a886f28e071d4438146f18efa1bc23b4c79b0ed11d8e3cd87628e171e6c385473f8f521cfa39cc7b30e710ece3d983b28a931efc2a447418f7e1d0227cc79909f11cde3d287368ddf1e9437746e98f561ba22d0c7950b411d9e3c985a08ecb1e442d045498eee15223a5c77b0a911ce63bc854889f31dac27c44938ece124a39bc76509250ece3a583b2850b1ce414246ef8e6e0a12002c6ef00091bb637680048dd31ba400246f18de20012379c6f3000911262d88626808b01142244f998ae63cb21a3c421068d3d4610d8f508b7709d42dd4eff883e3bfa7cbc3ff1d153b8620f8ee09de7107c7794eed80ae3bb2149c21f0525094610e82508937108c24d423b843608ea11cc21b047108d610d8234846f086c11b443f883e10fa222c41f0889115e2108456862708841894505884a1412119c21b0465397e1eb8e5e8883107c220443d883e10f275bc0571d6d1e5e02b87969d6b016c75a4edf883e3b7a7cac4bb0881094e00d85af04a53e4e0c8801a856f039400d42b185620ee415b4f4f809e39be2f78eda8bbf17342ef474d880a39ba38ec71d0766)) (q (ReplayFast.packedGroup 6 0x461e2bb9186a45315a425386c6a44f001c12750a9a1523ad412780570a7948961f48389082545ee7358e5f027645ea911d22307260e245b6522393e60e1c4d6522187961b1290fc6a90db9487633e9140a43719dc0b48342a43318dc77a51bb8c6e18d48dd52178bea462212bc40f0b0a095a90ac04900a20762909d1750f8d48467c5853ca41f067c226853ca41b393c0ff5013a282404c0ff520b8a9a1554266422184424702904c6cb0dcd47de1f791f69db3428476c8200a0bb395482e52079d264492902c69b02f60dda901ce550e2e15b489286c7012e184c7f652019caa1c5c1ef856d20ae4494363903d877e40f28ffc0531ddd47f62ac8e64a3f70a2c1e051f987be08b433a833ea3ef1ebc3dd913da27a45d27c9c1971f2547d6024807aa37303248dc503d812e40f28f9c19120d53f760f08fdd03b547c627d8f5ea3df15b436351ed9caa1b1a8f5c30b1cd9478e2b683d723c6079a8f4c5ff2379471e07891c6a3cf08ac0b28342a18f05ac86351e581ba0fdc10051e39d26397a8f0c6630d89477e107808b233547762c28730a3b70f041078091233547660ac816b0035475e2a581f8a3ab0fac1f68af4a3a7438410651d1836e08327d6c4972335095e12b80531f593e0e2d18f82a39f17c48e6c0571ddd10be311842ea3970efc1dc8fbaa3930efc1dc833ea38f03bc00d51c582aa006a73cc20d1cf206da646c9f3191a060458651c38aca1b22034c30d0cc1007e00f81c504fe01a2422c33f068200dc11b4843908621142db4bd98c362f62792c6991e494706185801aa37f172c2e186c0a37b19d436051bb87be39b4741830d0b6d45962ba842d22ca146a8dcc57903f145ee33183448d4f1a9c8bd50358af20f8481a822903ea1d6c31691b782b2006a8dac2fd05ee2d328d9c2d3234e0b5a8d8c495092e0a4a8d7cdbf1b22097c6cd51ad806a12428d2c1f5234a07da7ddce831f760f028d5c3ed07d22c328d4c0550919469e0298254a34b00c406751a383ee07d40188f3aa3430c341e0519f81ba08028c6c3df231946762fb8f06a3370834107805101ed466601a8444a32f00540db519585fa0bac5ab5193809212d28c8c3031951463e026824ea31b0abc8c5c329078146262c2840f0db9461e0b781f8a30b0cdc15851839caa46061e5909aa2ff18dc2db517d86520ad28bdc6a30b6d45262bb91489fef0a2c7fb51798276198c8ae517787d239f28bac759082545ce72f91718276198c290516f87da08028b6c6351fed45ae20383c0a2d30f8481a5167831a07fa8b2c5550989458e1ef816f019207e284dc619213545860b48520813b15b404e515f850e392a217c42f0bad45762168520a2b739c42b68e93013945662db869f04920dd28abc32d05691a7e34a869f0b6d421e1f081f48a8b44ec84342d98a8a0b62875c3cb21d518b6004862ca20719dc881508187f242028aac4fb2165416e1f0905aa0770f3c81d44f9883a13e2142c21705091bae10b86ea8ddf085c377473788361cda249c41b092543be1e990eea05f0fd4817512587ae4492215c027085542262b29088a01b012c806502387c6408a81ac5772069454e2008f48a2a30f74721412f866204ba7e7c03b1f9d3e9e2418fa69ea300ec7a8514f880243428a6c55d09ae163a877c56b21dd452e76f85df055945260fa81f701163afa8a3c16d03f1440e184816f220545161e5855f0d8a1ebc72887bd0402450e15f90a0a2830fec368505787ae15b438b8e5503ce415c72f513f8aca051c1eb81e6a27b39443de81ff06a21b42260c56b098141be1f1906ea27702f484f5139817e42d289bc17f1c7d44d634d8376a2670f84721477d810600843be5131830207fa897c58f1dfa1dfc3178e511e72035c100512d8b1a44ae77c86d0a253152c2a890718cee41c2893c199080e0dca892c56d03d137be01c851720ed19662bc81f68983027c0f4436f8d2e0dba25ac40f1bdd0d7625a84c10aad0d6e1ae83b106b504be0978658a247012c09681cf036d44862c386e6a23f014407e511da23a22cc0a388cca23b053c0a488a8a2373aa436344b989723b7a88bc033222d44662d58626a22f173c1548236a22b121c03d46b18d6214ea889c47d0a6d43ce26e8c189f9b074c8798fcca2230474014807aa21f001c07e510d846e3642885c56d07ae1b1a2fbce530825016e02d85f6a213170c3bb477d8efa0542883c6990a6d43e62e6802f090243e2882c6070b8618927b7c6071edd1c46303871080cf0bd40334f738bd23dca881c39b06811c462e186268bdb17b4388510180723d4a87fc6070dfd43f620f8421091943ee11582aca1f312e422050f78106040c05450f58c322d1a879c3631ed143c61f68412a1df029c0f450ed8b9a172c28d50eb8abe39f436350e98b061a840d6853aa1cf18342ab421f843e087416850e58aee024c2ab50e38ac240ea870c1a50356006a86fc4fb0a39437620f84230989436e2038583035a083286cc491091217a475c50d78ac2027286ac40703320822869c5830336082a868c58303360832867c40703520822866c561013a3aac2c650cb8ac20274864ceab0b1d1c36386878aa18f03140fc50c58aaa154c29d50c384024306760858c813b0f4c04e81e8a17f025c85ec0d7024942ee304849aa17305841a150b79a2237b41358dde8a8f) (ReplayFast.packedGroup 6 0x77a392c7250405474e2c191d2a3730f8c8dc530f82fe4c3a980c3db07fe4c029aad08919b1451e2bb83e30186451a36ac3f50da9467e1fc919ea6a7160c3205351880a4c0a9a7d003046a3d647a88233257934c66988f591b190c961e28324a69b03140f9534b8332076a9a4c3cb0d8d3eb62a98faca68f0fcc1fd8c90a68b0a0c1e683b2a6873a542994bd98c322f6259ccb39142d4d0622a855526694bbe04993349cd74bbc73553358aea133499a84caa67f0ab430385cf0c494cf600a801101ed4cee21c803ca6731a6432053378d361b7299ac42d09e54cce30982b0a6631aa432052e787ae4b9a997ce910ea94cb632f85030625484e1f79212a657147428f867308814ca63e386d2a64f39443de8ed8a64b19ac2b281491d394c467358e5f02764c42991c3d121354c869768e9321111f1e1eb87c6a63f0e3c93a903a8f8f1f043e39175a24e45d2833c40120cd4c76670863318554c6e0c18f34a6330c3c1bb53178d0a091298ac18103910a6614c8748a43f102490f5313876e0dda8ffc40723fd4c463318e56a61f0fcc3a08e5106ae080c97bc23d01ae0b4293bd2770e31449e1eb92f689fb13fc27e83128c1f0f04165c2cb0c1d410e1f8863320853dee0cc8f7a9e6b0fd43428f35205d344e86a81991a26449a986c5cf26094c2e1438e81055e4c2601993078b9208e2982c02d04714c0e72887bd20260efc76c5301850e3a443e087231db14bfe35081a125fb3e2402d853ca5f7172415852f98c8a1b1a97bc7171caa39ac18fc31f1cbd4bd6339866f22fd4bce2f591a6a5e304ec72b52ef8642397a976c3cf0ace053c0f352eb8ada053c84752e987d2104a748c3d70ada1c5c72a8e909db30fec76c52e7a4ca3a4c84d516787e6459a748d1251d221b1a972c19106254b8e38b81e6a5c300ec7eb52df8e321cfc19152dd809203da96dd2db18820e3463852db87060e1c62652d98f721bec81d52d78016004403c52d58ce616da364c56d07ae1b24892526fa4de369a969c553098d4b46212841f0a354b3e019803106794a069408752a2ff18d48bf52cd800e05d2965c341006e0cfa964c2d705a6014c79352c7801e001c06752c5802e003406552c387f607fa960c3fb04014afe1d286e6a573102c95c52bd8aea13342aa8522a5770f849154e4d8816393295cd25501e24ade0258208a56b083c7b581e0a54b4a84016833ca4570584802909ea36b46d41d2922aa447488c63889ff07162dda923c3d91e4148ae91591b5a48e46d2915d2a507c23c8491552a5a48e4a92959c04f00f54ac614680b30f7d4abe2e485c506854a965f0915b156546d68da92a517992ce60c1817f16714ab631780d705a94aae27d92a9885a3aea0d4c1a91e8d4a9e2e58626a54b0bcc5bb423182d608c41a152a380ae0b52909d2130da540fe85083fb207d4a8619e85d3046d1b5634286d4a53f0c2433a867122b14a7627d8575085a146a94dc7bd253618bc850529b87e639443de820106a6035c3a4828105ad4a660d481a300354a5e947929580ae0b42949c5751cad0d4e1fa914106a607fa948c03100660d0a947c2d705a24a362f882549dc715d4771528b881e477a944c00701ed183e048860ea18f15e41f090c6a50f140c2ab528586a2071a915c2ef245549de38981c8a36f45a41f085791f8a08a431691b6a457491c93b51b7a36e421a446c4072455222e445888d003505be33b857702dd40162e990050679404e1fd8e510f7a404a2e9c33d0ba60d028b5c30922d505be0b78e56a36346c41e05283805605d2940c7bd228149fe02881b0a4fb160c108527b9cce397a93cc401041d498e2ba84c4a3ff160c0d682109a33100474446c98e3e1b22689d1ff06ed34266898d0904ea34626cfcd9f24c633f293bcb5705e62e7a1a5c5e5069549d639a8412a4e3159c93852738ace0f24938c14703cd49be12f8d98a4db012402682d0a4bb06747a35195a32a497292dc3df0652496a935c4451ff600d4156526987be08ac91e5267801e093a924c55301620252923c3032492491c1ff8ca8a4cb0f5c260526384fa098c6fa52478606492492384031951491e1819247195114061eb8e6a80d31404349867100d1491e924840107fa0c0492352618d6a4622906c3fb241a4282924c303249232a2918c3fb2461480e1eb9202a4bf0c241b9525d98260b9c5bb51938096464a8bdc3d722f5491604b92448d931eec364525b85460f02924c3a5249149661068051041d495e1ef816b018607c292ac079249600ac0f852538f5e49463de902ea49f1544106524d9e7a0822925c02900f1179e02581b08697179c36e42c186960b02924c30307be105465451638aee458a8ffc5f523fd48ce0248f3c9b170fec817818d241933ee1fb923299f333e413982671b1533e667d825b19f1367e6cf826904ce341a6cfcd9f04fe33ea923cb5716da2b345c783f12465190e6e48dcb0c86371a367c32d07810b061f8834f05821b3a767c0491d9d491637d9124a4870c2434d8374a483012c0db520187ae480291fc74306b548f601482aca4630a1c1688e9901ae18bc9188200a477100420a51db8b0a476a91cc2d705a217c491bc04d04a9393e72790809bd701346f5523580560d0a919c633233e48c672790a0a37710348dd522f881639b2916c17b1ce948ae35081ad06ed))) (q (q (ReplayFast.packedGroup 6 0x503620f8daea1bb108c20f90dd098e184ca05c097240f481c88552638846107c21285750a36498c26386630c26025c36451ad805246b2a04c6070c160b5aa03c1d3248150161ea861b0abe1b1aa01c3dd229150066e38dbd08c636da9ffcdc704f6369265bc4d7196d3f7e138826d1b4d39f61368e0898ef4b8433b8ff898330f5c73e910a8f3f0e6c7744241997232f463b8d8b163d04360258fde807f098c086803f04811e7608b924a8e0f1c1c60c478d8c321f52383c633197900063ce879f0f1a1c1c00080a8a7fb1a7429b53fb9ff213947fd4d3b853a34ea9fcc4d70c32446a9fbc3dd03e10cb61969008a7eb051c93b9270a7e718cc77e53ef89c603749f753f187aa186c88d53ef8abe4e529f6c75727d71d443bd53e9828e14042dfceab0ef5084e2bf84010419009601285bf042539b61ef8e6d23f618f2292c04b005614929f3c303123135761908d5c99f333e46c68d9904ba33f29f2ce5522154ed69da908aa7c715bc28d4ef982761482139c58f1df24502133c5550a9e146a12dc2671a22347c12d8d1a84cf4f8c13982671bbd4f8e6f1825d1bed4f862ba851a92a313742718950a7bf013477752cd80224b328e9c40123a54f760bf83f306654f6e2b78e56a2fb0f7c1df917ca7b30024003807526e51a36876868d0c493db62808f6d03fd4f5e81d8f6d22614c6e183931aa7ab102c2c28faf041a06448e353d38bd211429e8c56111a91d3e141874f21014f3e844866b0a254f361e781e6a797014c775420387f6080a9e4c3f922593ffe128824f0b463ffa7bdc39d1ef5490e1cd9242a16715dc859537987e64de28f9c15723e545b6147916ca2070f8488150e3879e438a897c3fb225d41d61e59074a0c70f8c83142b780a20ada8a2c3f92289446e2af911aa78f0f848ec822106894f161fa8bfaa7770f249dd481187f2204277dcefb0b194f0e1f783eb07d2301a6a7cd2108d2349a6a5cdfd1a960af46a753c187aa1b129dfc3d303d13e1e0d08f86a77b2c148178b1ca3db0f2c8f6521b874e486a129c21d04a54eee93a81e89beb05546fa53b98ba211129c7c0dd271d3d1674990929e270fb48984dfb80ae3d12697c717224a025c1ef82b3077e415a684c3ed1e2533b6684858e99d7404c3d74103820633ac0868d2e898700d422041078986041a308ceb70a6d044e14886108217042c6fd811319d937ee0858d4c9a2f37ec69382651a2d4ede2aa854f0a3d4ed682687c4a25744ac2c753b385d60bdc5d053b182c207829d7c0150016033a69ac4a91a69345612c826f1a294eb61f78efca7574a44795409181220f029d4c3bf061246ca185c00b06160574950518787c2461a7d4c4ff1f514e9e27f81baa74b01840e553a388da385a415c82b10460bac3e553a1a3b207d29cdc09727270f240f44de1a7264e6c17e8de0a7374e6c46d4df58a0637d29cfc55d0ab625626a1c29d0536350a8e2cedf087a3bfc2e883428b8b17142e4833e9bf7098c13e8dfaa333171c2214f3380720d0a1afc3f51e660d7a8c5c917124e0b7c4a74aa78ac215742ad8aa6a1830e9c0f0503987c208841a0833f043647627f4c57909893ede1e590f0817702ec00d4fa986163ea2760c5cf0c7d37d61858fe89bcf3f3c2914de191ba0bc49c94ddd876a1b726edc0312389376638b90ee9a3b387c71484671a49339e1ef9038821f173421e41078b9a4662082c02b238a01f2081c1070206339a080c10f020a040469a4109831a0cca080c1011a050416082810919cd343e027802d00f5342676081fe821f351c697810f19d50cce86081fe84ff0ccc8c5426b86123eda134cd0f04d209ac12f82771a1109a6687827f04d23422135cd0b04d63762687cd0f1a3a096c1398d089a3b37d412e8d1c9a1f37846ee82671a1d34366f38d0d04be09dc68b4d0d9a1a09ac6ed4de79bce349c12e8dfa8223044469a810d1a050446088811319cd4e761df83b90689497e028805324bd4e6e17b8ac096a34e145a851c187c23a0e74191c107814dfe02781268217041c0858d2496a32d4416ed37f05ba2d125a8cb9316a20bcc48d4dfd857e0aec6fe5385a70a4e029ccd39b27320bac17e8ac2a737237c47282e511b54e6657482e71589196605f8658a72f0fb49cac58f1d8208029c9cac515ae0bcc47253918bee08029c7c3f721850b7616e82e111f54e362a68138a7174e2c56182df15814e2e17282f115a14e261f690c2a70f0e4c1c488f8a7034e0448382f111e94e1617b82eb05fa2cfa9c1c3e91281465e0079196a7030b7c17288f2a6ff0b9c16e890c9db31ef47288287080a3b629bec57720454dee008800702f14de60c68202a5ab19bc96a537787ee44c29bac2b3006e41829b9cebd03c147be1eb87171caa44948f7809726654dc68408e8d21354dbe74686c6a5b315b496c8e708a8f151c3125345860e4d121bcc19d048e0de29b6cf59046607c2646c16303f12ce659c8c8ca2ab15dc8aa536b8aee07da93fc0571d9908ee7a8823b0b9e1312079c0f324fd4b6e96d8b6d16c60e045bb535f8186057c0f8436b86d64d7a944c00925114da6004800701e94d9e96b9240a6cb00b403c40f3802a0044079536384b636429b0c48d09e54d7e099865d8cba0c4a9a6c57902be4d32828c67720a14d769298e70a6b7063479a53598f5e39c29abc19f0092) (ReplayFast.packedGroup 6 0xf2c9fc518782ea1fea4a8c4d712a14586370887091131da43c247e987da157c44487e9228b060419951079e06104a6eccdd90f0142e67559270a167053c6ac50ad8a96148a73ec2711cf939de2bc8e769b7715d42914d7987ee4f5a683c67722c1228e00c800d07c6228a307c3130c1d229e05f84c6914702f49be817703e121f605f918690f713c46e0486589e2370a42ed10b1d1a428242bc579017e07e2429c26f1af120261ec88089077103c86848358af242b2418d09b0c321edc3b484ac905b0c24204913490571184683482987520782406c40f2335202e03b81e08e6b1cd40f3480986120e5c1a0480587964892400c309072e0ff41b947ff9d5616423fec3f91df516d6271858e85fb0bf443885b50f9f0aac44e45b58abe441c3e783d10b6a05d43fe858f0f02395484486c51016198ca0c909b10091ff6210841f09a2122403b84e30f911fde0ba880e8b6b16a400687cf062a08e41d485b5083e1094859867b0fbf37346d2831d1b251f3e6dd887905fa21c40ba83a90f9e0aac42b87df10191f3e0ba85b30b52108c20f87cf09a2505c40492631fd11f3e6de81750f9e0ea415585af0b52004c00687f7100213c403b8f2127623bbc3ff47f78ffa1fdc84e82e90ff520067e28e4727e220ea3ffc23919f220a23e7c3dd07b21ff217ec2fd07960aac211841f0f9e215c2af81750ffa16343c08e550d8e184c9fc861b10a620ec2bc80c909991f3e40083cb02ea1f3c3fb838d25d2104c87887ff07de1fd48ee880e90030f2c17e87cf1002157c20f842521660bfc418881d8dee4222400c2ab10ae20d41c692e9082643c443283ef103a477445347cf85fa0aac20f84250eaa395444a87cb10ae42cc84488a28f971d5c3a8870b8abe163217ec17505561c2c406855f05fa1286250875685fb1c2c0ba87f707960bf41c392e88e170e9ca098019002605843ef87cf0cc6416c18481db03760e9c3ef87cf0cc6416c400805d001a42e42d48237227605848dc83bb0abe0f8484f81f5012e152c10780d70b1a0f2c3c2878b0e161d6417e92e9070e20b43e584d9022920060b090c08fbf0c541558dbb10f6506c3ef47cf8abe1bdc91044a18ea2163217ec3a702ea217425082fd05fe1fda17ec309062a1044155800d07c2058482d92a12696198c89d874d0fbe4e64415914505fa1f3a250c30902ea36ec2d785a900260034250880110fa0f840b092431fb20cf2250c3cb02ea0aac210841f094201dc9d88489101a139c9fc8804894310440ba84a10fee0bf43e444a1861216bc2d48013001a0f840b092a1067a3f643a6924309422132921c409248521761e58175055616a400688650ffe157c0b0858d0f0239549108663217208dc8dc93f910b9506e03b93b0a82733b420882ab0dcd503e26c858ea81b1acc8c453ef81ea3ce2968c52b1b01498e7238626907f186430d883ea2e715ec29c51079b7621e2800c40120013c6e1ff8f1a9e8b102c8684e938a9607d26ebc2611b4936ee2108db708b616bc2d48601083e371c22f8dae9a8316042ab4ced8b02441a44cc3f319d922560ba880890eb102c10742ab82ea0aac2b988088557498c0ba8875281e36f42d985af0842107c2cb8f2d090e18e42bd86b3112a0aac3258dd6912b16cc2d786390842192c6dd42ab8842107c24485b30b52202444c852b1b9635bc322900d1b9207cc15581f4910b1ae4968487590f2498c2108875280122062ca855682eb107c6d7817510ea220422f8dc6910310846db487588b616bc2d486009087108420f88431b56118c6d8484388ba11a46dc47e39d2614023eecf4521dd142610b8219076512a61fb93ee89431f8c175887482eb225444e817510f212842758dbc894305d425085951b79128600681e3002e21e442180cd02ea1f746a08881281a15b425484a122161ebc3dc86fb0a0214242a447dd90f2210c8b987dd1109350621184250aae164c6a047dda5ce1f729f1c3d906120e5c82b5173912a4f8c44e510788421094883489582ea15b42c7941b22e6503420f87810e2e3954a098501224a397c885813b012e198c30992bd1129506ea06941b0f021c5c72a91250952442aa0dc1750ada163a8b9c1750ada163ca06841f0f02504c8b98884a83315d4968541587ae4fe2931c5930b2a39da86ec6fb111704ec280484389ca210a0bac17510f11fbe38c876f0a211f561f7841282eb1f54268841f08421224009800d283601e43f78175108715c486e41758b6616a431281e3003200349f1817507ae210c38f87bb213622143f481471ab1210e8928097108644fca0c87e89087506444247ef89a216cc2d480190026003420f80170fde210c312888b282a3fae30c8e1a908716cc2d785a90b6a107c93188a3227e1c7c3dd910b1ce2184c7f58842a837134420f84210faa122403b941b21ba15c43ef932124c6228aa0dc1e30b6616a400680170c4a03344409419a82a50623efc7df236a215aa0cc41f283236ce2538db2a833107c69947d589a2107c21084890ef61e0438b8e5522e648a4892910b012e184c2648885227e138c3f480770fa948a61eb87171caa48a4892541789ae22028b9c7171caa45cc2805415894a128c9034e939d26442aa09c7171caa14042868e5ea7c7107c212856f27c61474a08c6630276478a9f1c41f084a4f8aa07c57d1ced)) (q (ReplayFast.packedGroup 6 0x376a082c00d02093af600691d89cef003496a4e4f801a4a626b4c00d1f25347e006929e9a2300348bf4cb7801a4bd2451c00d236d22860069034913b00348e34895801a46ea448c00d1f75221600691ca8d4f0034353487b801a45221b7c00d06dd21e600690fe90cf00348374865801a456234fc00d0d3d218e00690e090c3003475e4859801a3afa345c00d0d152136006907e8a8b00342a242b7801a0ada424c00d1e451bfe00686fe8b6f00342db401b801a006a000c0010cd9210608d91f4907f157ca13482389ee20862b293ce903300bc21f48119d1a4502407c7590ff70e0497447f9a04a14e23fbc61b0c322ea23fac02b009604b40db8f6502ed1fce2f592368fb3092431c403f8d76147a00ec2bd003a00fa3eaccdf0c6630a23e7c3b503e91f261c787cc8f330efc1dc833c807700ec7e78fed1fad02ee00680af01751e2600680b70f311d866b48cfd037e35523afc00d0b9e43fa3aec00b1ecd1b8e26e8cb68c530e647f845b381da43522d7c67d1ce916a62b0858d1e06004a212cfb50f010aae076840b095d06ce1e2838f082503d6205902a804f137400c40178b0621d2006c7cf0366161c00686e680270f243ea400d804e0aac00b86e301ea00342a08013084a16ba009c02701ea004c2d985a9017a425431283a91fa903d6013801307b616cc2d480f5017a42543128fd30c5103d63af8017103203d43ae86e5113a005c371858f0efe1ef43c48761210222823c4c0f50eba1b9444e86e30b1e1e0438b877f1ca2009c89787f31e0e438c433901710b11d863de884d109220423afc0f50eba1b9444e80170dc6163c3bf87bd004e203c3fa9081225e1fea3aec6e50abe22723a7c625056118a601380130b6616a405e909510b6228c9fb8625230916be9d887f7230e393c96040f580261b9444e9417212a225200bc895002616cc2d490950c4a1004013801307b610542d480bd27ee412c15840138fb21b9444e81b30b5e009c1558013002e4fbc3a780f50b5f1b9444e81b30b5e1b943e4889c8b5f1b942d985a90b5e1d74312862910f51d760138e470fed16be3ae80271c8e100401383db055616bc3a78287208e46ca3aec75d10921b9415588648ebb009c20083db0b6616a43128895231a216a3a7c6e5113a138c2af87f70032461a314c619112103d61558027002e004c07a8f390dca22743e48e4709e2508c6a3404587fa0112129c3971dcd00661fc93f2801b009c15585af001a0ffc143941d2365003600c8013001a005c129454187fe3a62212c2ab1bfa461a0bac0bd055901060bf8898804f05d4372889d00821fe4013841f89a24fc217ec3d324e101161cb872a80830bf4022800d083e010400c83dd0af207d40bb8421874a491a20fc045212a0bf40208e770af20f742d980190026003400b829301ee07d40bb841f0b063e7c8b581b6883f005c00980f72846352212dc25b1bc609e4688425b84da09bc68f40458dca009c276804500820f7417e80270032004c0068017285a4fdc0bb83a5248e50bc20a404587ba411c41f86e500820bf401382ab0b5e16a421080190026003420f84f104b6123408e93f7046e09540bb82d5074a10ac022425b8b6616a431382ab0b5e004c00684851fc6095416a80450d7e096a020c0270a8215dc752811d0c52107c21280410a361ae487e470387f644c2314d0950a8315dc442801305fa003403c80270dca108420f936088571e24136926e88470fe43a74067a64e3b5a022c82105c6208a020c0270dca13b2013c8410c521b9444e8027112a21843e440278c52010473b802710c5010631485b30b52108c20f854b0c4e1312013c62923a2150422d849d055616a4210800d083e36b46da8dc3221a03fc21580270eba1d7c3b08703008a351c08b8d030082019a2a0c8790b5e16a42a051d1883e4744264516187ba3f0a314c5b30b5218a48b086e5282e2272a17c40101f950b600680170232033aa15c78128533954a0254278dee1b1a2a0c6010a81509606084c6909318cc42454239032212406e87d89a2b34546c854218aca13dc0a493cea31b10042d4800d050e0abc8c68238a83f03b48ff4811a1422044369541d873a3e5aa0cc3f51df9504e3ff90e290eb03b443a53d787b6419a9b7d36f21414b1604b8124894b12942518d3890c3108c20f8860a3a316cc2d48626a2c320fc6e04e539c8e13c2428c0d7012e048a371c6e310a134d66d68d351b81354e1fd8efa99db0ffc16888a787723c82438c3d3053e07a2155c5b30b5e0aac31c486b87ba1afc79048638b6616a420f92c50c4e1322430c579114d216e1ee841485570aac428c1b31139210e03b84ec8f1b07146a941b399da06cc207858505fa16cc2d7801900261e34421863d23121a6c8e8484383661fa60768fae8f9b3c4c72990f0836706cc370878d05fa33b440c88950f9a0f2c1e888508f9b1f349fc87e910d51f36211841f017e15e426684c70c26134488d45419086108420f8dad1b6a117c6df41b385fa1b8400c80130a820064009839b105a33b40d9454183621f3421084250b021a642a047ed8abe4f723e6c8190fda216c72987cc90b721c440288608f9b3c1c3e683ed10b51f36783913110c51e363e4878d22c11f2627187d88f1b0c0c1e5817527e2446c3e487cd1c8e1e329d8c1750fe9498e86492eca44b) (q (ReplayFast.packedGroup 6 0x3d9a76bc21b1e053af610d8ed69bb7086c6ed41058436041273bc21b1d79393e10d8e769ad3086c7274d1f843635a2688c21b1a3d32de10d8d109147086c65b48a18436228a44ec21b114121ee10d889c8d4f086c3534867843621ea1b7c21b06dd219610d88648d3f086c34f48638436218a430c21b10c1216610d8858909b086c42645e18436219a15bc21b056d16de10d85b68037086c00d401d8bc20072417c5710b2e154c89c80bf20f250da10dc21b105d42de0f881f3076a34b62a5820c9a371a648c4427789ce04a212fc5731ec5097685b825f1c020974696425f84ee097c68d4d3387c21962252c4a51a6536ce69a84a51b6541ce1fc93f29fb30fe42af93f29d27138c9f84b838abe3aa48444b6587be09aa527ce510f7a4b0c83991408dd339dc3744a25806e14824d7c6bf1a2d1ba62bb88591cad18467c5861080c717e4031847086db0db41b383c08a4b04ac02186e881c7010c04180e2840b3a4c10640f38056149400d81310a75024602880f301ee081404849a1805e013c23b807a904f1a5418883768d9b13ec87445bf841608242a5910c8493002c00381b6843f101410f828705a2091c9ec84af0e9a472c31783c107b6092481686cd21aa209c4d785bf134a1bb44d049af948a29341f7855f1df516fe2b685bf16ba2d8c1f78efa8b7f15b48dd903b0b7e2dda413cb65149e2e3c4d788258b7e438a376c3ef26511b363f48249880a087c14382d1048e472c1e083db16e62b24202821f050e0b4412391cb27b2092452492050d9a1b7c5c446cd8ada0a96a238e3e8493101410f828705a2091c8e582a507820f0c9ec84af0c5e092452790130f5e1b345268125213613a452346cd8abe4eb432886c68493101410f828705a212bc3a68247239618bc12483ed0692483485090130f8a1f1c38a87530e4e209441391250a02004c9608083025600840e0839500861bb2124c56d07da101414382d1048e0a94257874d04922d9498f89af023e3a5c74a807127423f6415842a5880a087c14382d1048e472c42683c107b60a941e180b9015a030404b93d9095e1d343179135144a40b472784b506ee19f43668a4727f22932366d1ef240e1f04366861917052896512944b158d44d689a861916f944d6a2683ed080a481c5238a4121361ebc3dd93510eb2293c0d9896f032644d2a26cb71148a512e30c92069cfb39f46c851cb880a0edc1878311109a472aa24c07703bd500e2c09402a88f1c8c7288e550efe4d24328858e9a3f0e6c68f5063a276418a3e4c3c50f914c6e1c2931aa807068499851d18742500a086c02b0219454e2c191d09cb3002c8a9425387fa094a416c39b105900961908024910b0ef444244b7896e3962988c5c926093fde3108ff69e9f11ec7a742c587ae4c42160c2c5058139e692c8e7891433f144504865880a2192735c3cf1cd5347e2028d1e9ecf0f847b353a987764ea2828c3a720a151161888660a4374d443a951d982c646e229fc53f23b23eba683d21b1f9e341a883d1070b19510e26c8898a88347b43aa543f881a0f020bac3e302e9450e8a192c0a87b13ac79653ef860e4d6a10ec56b2775086e10d821d27de1afc78753ef843a086c9f7826d0f510c961c08307064950ee1cd833e89830f3c26053f389c64fca97fc3a125fd50e61eb8387082550ce3319432a86f13a48294d3b8ae23cb269cc57f21090c5e39d856f062d0a7e38b90e285370a6c69c829f1a75399e73383b1264950d61839324a4f749ec2095275879249d493952ada5824ab4850543382764f6aa18c20101ae048aa17c3d527f1359e2af93c08f63501414187b08e3b1c742b14d5f874a10526adcd5f1ace0c746ad542d885220c2829c57120a5509e38b8e55224e39ac6c646058af64212142c60505091ac62b784fb0d62395aa11c30725d5505e1f68e67a112399c0d94de59b6e373c2958d6e9af735ec6f2540383423e2298fc3cf263d4ce62c0933885370a7c14d8d96a7df087410d8d8d04b236629ecc405050e0b5c1f183c1061e0c443af80b10186006a794c6a90b023ca46888ef4a7ab22747d7495389ba254a9e7c61b0c32243a9e3c4e311794ec626b8a08a7430b5c43c82d0a6e71c342c740cd801e001c06645f78bee07fa97acd071dbe486a937c00f000e49ba96ac30907320d0294fc40b1e914a6620580ed041120362c2880ca4e3102c8c6526f8afe35a4074820aa3b30394006421387ba15cc808821303e9474e107925910f5474628181a50a75454e00a80111e45084e109915922a520762ad881c8ebf0a1c3af51cb850e12bc3afc2d11d021d7c15651c7874e076a39ac3c90e6a004a8e0c7171caa4c42880c51f2202146a8ddc3ef236f0f142b6931ea31b15fc7a4800d041939ce38b8e550a0239cc36251878f2e1eb4243518586c6463a151c2a3054e0f028bfc07500de006a8acc08b006200328a4c20f221b0ed40fb50ff8b560e6c18485ad0b46219287ec3431f9e4af2870c2871d320ed4157507f80aa114a837c6070bde16da81cc55b0b1940d63e087c50e2e1c9c100877d8a021df4892502b8326067405d4e598c12023c24d400d801a39627ebc00d28053eee00693d49f6b00348e94f93801a4f627b3c00d27413c8e00690389e0700349e34221801a088276bc00d26e53a0e0068e829d7f00348e04ddb801a) (ReplayFast.packedGroup 6 0x329a57fd44f0d8909ce66e86e115fe258413994611442157c2718e93225e2702a30c27315fe2584a308f97073e157ca338c8f09c60102a33c55f28cb138c897546192c23a4c5ef4aff92c209cc2af946109c60f6c57f858f1472518e748878084e725843708272a33f0c2482b427384e65194a3794631c8e51c4a35877f1ca21ef48cf92c328ce4504611817b0cfa4fe402283d117f151965798fd9167509cea34946f28da157c67d8a7109c609cc2c7867d0efe1e0472887172586519c81d817b28c951a651c8b3b0ada51a25c3c05f170d51d60648ea2a8e73a04156875f06220a8aa38c4a913a551be2548c3695ff51ac3c08e5528de0f442108afea8df426c7238b26a8db33ec4e9546b8abe16d2a34d07315e5519e8cf8f07180551960228bf8a8c751847498cfb173951867498ae085c30b845ce82f316a90b8617082e71695517e1848d129bf7429412780571f3d094e0228dfb04a548763de921ca8bb15cc80881f500624ca6203932901163d221b3c36728b704cca2cc057036d515e8f193ad8c8e4eb2a2ac04328a7037c7f9c7171caa02041eb856d0a0207a484d812b00423fca1a9c3fb1ca21ef41a98748a8a34b8429054418efe4532a19c15b255137666ec914c9d1f1c8c3e09141258619f40bd80448be715d405d84391d1d11662f98458a82f05ec99c538d8cee4a72989c6771011116675c845900aa12d28f6c69d0d2616da86fc13b216f198c96a50759006083a82ac3c9031a17da351c4090d461b72829c4fb0b0a14ea7cec19b267120be2008583105e4002452c3e3017a07e244fc19d112d08462c188630421226ea2081b2912f02cc062801a912710b42738267098d223e72183b521a1221e2bb81ab10c6216486f488387a24fe2409ce43216a0edc1da80b70156204a3d0c835017e15e49a681530f4121fe1c08fb290df05846fa909f0f12067c03581d8908f211c869815f02a6200a3d1c58309f615dc10591490f46218a42ac3e320a9211e0cd90d121a642dc1dd83b501d207d49c68788907b0c6c6d2482fa2b2083240fc3e9220d206e28181a502b23e7240bc3e303e120560c9819d0f11204e8f988031a3e08222dfc8030b7d1e860fb83b5100608248a481970f42347a401c0e91005201e86a841b1007039400d47ef82c6390c9a690b5076e02cc8f98d1f00360ed490a82088fd7102c43d8208883b106c20385770412083c0d185530f1236cc3db441b81d2433a040c081083a106c2af8fc08faf12ac7d747b790b23e123d0c5531b6512ae07484aa8e970f742008fd68e7310046968fa08103020444d435b847e0d6a336c17b26250206040886e8b3313a47b244ab81ca216441a44739caa1c5c28094331cbd105e430801b08721472040c739095611cc04084170e9621fc20cd34d105d105e36f889f100e0fbc2b6907481031ce43f584170b3210642b884e91ec61b7c4528081103d106625584188b3312ac69c84198dbe223a20bc4190e96105c2b88f630cda205a20cc74b1a76105e3a584170956200c20c88150afe1cec3f788828833105c2558803083a106c2b685490b321c5493944178fd615cc255874b1ec6105c7cc87b70ae61d2c2cb855120d211cc20c80bf20a643b431385ab08a236da20bc8930ae61d2c7b184ab082e1e843dbc887010220523d0c4170ae61d2c7b1865907c215943d080810f6e204a3d0c81b282e215220bc5730dbe1d2c7b184ab082e221c2b286590f6e0f8442a4417a05a15fc8348573095611cc20b84190a4e1e8405f88350cb218b48a483b5221a03a401c84531b551e8641e888f108e42042b2861b23da1f023a5c4ab09d221fa39cc3030fad19b604088968b3f15b4a28459d88a2114c2d18007088116661e5841b083a1d2c3dc86c507de1ce439187570b3e166489881b30b3a1e843364f178eb2004a43bc3e31d8a02c40fa80c322691ede20b841d211219ac78b476989de3e62296cf610a721a741a340818a5a020478944ab88e6105c20d86190ad20f2c84d87b70ed212ac26a8876a81701dc0cd8f610d6a077a86fc43521bd1fbe20b841d0ace051c3f79272911b0c244465177885a45dc331916504ce184ca058f08a8a30fbc1e58735286649eaa27c6630d8e184c8b24ec78ae23b1a7bcc07703b116761f6859f0b3a1f043918755228207fc7bc90f088e7105c20c8db71b5e11d42398dc7289b194c6de486f8dca21baa25c07703b9503e30c910aa0eb107420d874b20ea1f1432386d28a5b107420c81810a594fce02f839103994f661ec8f1ea7ab1a7c395536b90f608428a1ce510f7a450a30ecb7f0c3a2d2a922d27124433aac26051e387ae446a8bbc57523c6397c09d87b9248a3a3a7d9c3cb22ee48826d9c7891f660252252cdb3094916e60a98788803f16e400f53298afe35a410647ff8ffe44fa938c55d281d49be1248fe6a40b0a3404a51d3803605cc0bb80b126d5472e01b9306a11f0c1c8474e8787763a1a8ddc0ed05a91ba62e586090b6d086e10d86e881e7086c079453f843614fa8acc21b22b1463610d926e9e53086c794517f843645fa815c21b205541be10d906ea26b086c938510d8436463287fc21b27a941e610d90fe9faf086c8e942138436084a3c4c21b0f1102ee10d80ba801b086c0064fbb84363f5a7dac21b1f753e4e10d8fb49ecf086c7c94f038436))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec36043318c324d220bbd12129f205da134cedf0b8e09a20bbc1772242160434c8e4512a10c4615982b1006e21220bbd1210662205c2c38e4709e225440bb816b24ae3b24226804b0912123c2ff844482ef04b42c083e30e8a52640bb94f11d921a04015844b243e53b418886da902f53dc2a6833107c607c472394c9273e448434c817b0b0214dc02c86810266254422586db0dba0f9c19988ea8db71b6c8fd8f0c88eb168ca7e4331a2421a648c481ab23da0694207858107c6161c40b895129ba394ca7785ef0e8a11d4736833106561b02a77ce4729dd205e8f68816a9ff220c4ac54fd8b4e16941898f0ca9f7014476449518b0e391c27a89511b7953e699c86990b0213ec29b80590aee05bc8a383e329ee056c8e954f787c607d2a7ac6990b025372a70c4f10221140e34c85811fde14ec28194e0a9935324a79c4e31b79495e1cd9256a9e3043424454c99c8e161c2784e458a763914a6454d79f1e535c31e54ef8d32454c8c4840f29de17fc23e94ed0b6201a431291cb056153be248802b109205dc19a83c106621b02a6ed1ed29ba14daa76c4910bfe17f483794eb85160acaa74c60d29cf024c24d525788121aa41f1925704d61cac14481af034e006aa72c78729b144f67c38f038e024742446c3ef0efe44f43c546ef87362232161c2c3010e1bba722c53d1fde11347818e44a9c714f47f7805529c31a0472254dfa9be45527f7c54d1fdd537e83691f0a9bb153472254db926220744af5157877e455aa6cc30906f9188631186210b6d534ea69801a9bdf4c1c970848c898f13cc2638def0995534635686b506814f161f783f9278947b605894d08baf175c8f645fd8bfa17fc2db536b88164daaa6bc31323f5393e27d8e4f23da535621b93e0a9a721243df54d18186218aa67c54f0129401e38090071d3153360589496a957068431447fb878a1feaa4bc19f29551a0605894968b431a042d054cb833e14e402781d8a9930f8c2a685031c8a07d40618176a98f136466654c589e2042aa61cc9d21123112a60c38f220d52fe1de9259109152f62c1840b041e08340d2887aa977136464d54b99caa422465254b78ab6157459254b589b22c8a7d9c3810cd63eca780c4dd1e0152ce11f8356a96313ec2ba9070a95f006c90786b5216152b60ef804f0a7952ae0ca801aa95302c415654a7889a1222a52c19502a6076aa50d2572941528e42483c0a163006c8bf90b0a94305846fa909f0162006c0cf91c6a03f0ab415885c3203d527e05880950a9e3912a1ac38528693c0e0588f02a93b0e0447c549ba6be434c0cd853d22a63d8402a854d0036022c72254998022001c0bb488981f6370a256c55d0852162c44484aca92f030c00d543389fe50ca958c4b5256235a2a4ac14903913fc61cd8ff09697017c1c881ca901f015c17046fd8dfa47923a5c3c5101d09ce13986e50e9528e674b831284e72584139830105f62d2a139c96104e60c045c642738e9609cc4b08a3912c20bbc1808b54a9270f2c89390f09e2f1e043c591271e2d49c69328eab24e14926205828707c64d7c10287eb10f6347c924820e840b06440a98204a47f48fc3e15491879e07a2224c5a70891523e2b885930aad412e14383db1d460ab42e7904b28a103360668f26a91b184c9055341812e04ec9a0548b8fd615440a98f9aa9130fb45975487886213229afc3e326bd521626884caa9070ea47cb548187ba419aa3fd0811d1a4222a32c5791d4e4d347d080b302a6347c3f54a398abe0ea41ff83db20ce216c3708a391d221e042da4a399472519455f547d812e04ec3319340a8f71c8484446ef8dde1d92a3cc613266945f631e9188a09305840ed432d82be030c9fb42b5881a0a1c8dc80c907c60cb415a85a723424122196c3e3019246e41e0832d05693cc609c801a96170fb458542739e6209ca43bc57310ed14968be8e6c8103020429240e38102038a81ac08120691df6040877c800b020400246f381021bca001c08100051d9604087648b4302042d0476781021d9a378c0810de13dde1f1945c9a6b0ffc1ed82871eee3e5a252c4a51a6909ce65386e504e551de7fe8eff0f2151c61f0945ca6e715b481d4f31860625825c3c87b256109ce139874b92c20c0c65342e1a3d61d340db427399ba28544b082e128e2138c1398e470c3b13c46de427385c22584a3884e305c209cc1ee89610abe100442d90470d760e9435f936d0c3a4dcc3a5461d89e218ac6df8d911b8209c430e474b8802216c1ee8ea70af208a404b80b303ea2e1c3a588591e62154407887eb280e4f8425d810a970f05dc0968f9f01ae2e1c08a547189c651c41ed8ab11d221e04a3054719d26298427192e728c21ffc5eb91e30f022f9430987171caa438c89285011cbe2ebc04b813b0cc60e9487e546f9d4e08a479880b31ad21faaa36c4d91e0951a6317941885c31b841705467812e4cd2170c2e104e5513e268917685c328544b082e1289e519c72384e328d20bbc61b5469a8d22fe44418c22a8d3157c00c546789c6157ca338abf2826318aa33c58f0f021c5c00c8a7121c62fe2a27c9610abe3a4c271944e85c3138c1d2840110b60e941ec8ab105c251843c0903d8e2e395482b9125207a442aa30c55f0b1d513e5f68019173909ce4b0830304e546761c4919c96170fa4585427384e6) (ReplayFast.packedGroup 6 0xd941b1853ca47700bc22240478aba011a386d1ff24ce1c32767c0250dc2040c1ed855f24c6411c854927f1d9e03e44d7923aa4ff040c8a5526391ea24143fec6330ff93bc66cf8ef119f148f622690808cbb1974a5152278dc200928a5c0fb1a96248277bcedf22960aba31dc8490559181e30385e50c75357677b93a48de3036c06c86f0863b0c746ae4ecb80a23b2a8f4c2471e35375e6eb8d9ca35f09fc156515fa6ca3c3a88ec5c325f53c367b88f0ca0df160490f50599b364d8c6d15021a4164f82386d1ff244e084208ac5910e1a04527fbc02f00561472786d4eb0c793406025804f20b133be26c8c5098cf0acc37a86248d3b2ccc06e8c2c8d27371c1328d9c8bdb15342a593fc8bcf121c247802f277108560e18cee8207009437083db02060a1c21083ff042a3c349b485d725923c9c74a805500a208e429e85ed055d175e14383db20ca3a8a10ac0250206175c07782151f2e15062c183ff08420a1c37083db073e1ad432a8537041a3e4c30880c70a823a8c37a8e9720dd08562eb8103004a340414380f101de161c2788f97229e0f6c35f8f93235a04449b282ac8207040c07c8103004a453c9448fc70206009420083db0bce1054944933d0802160c1ed839f074a3e4c8ef94bf0126044432a82150565179e08192892992161c2788f2b022111f622686d2837306e46824103804a1b84081914f0602319a081c0250dc2040c1ed904725ae42a42eb8c670bce11f49b2804f0a7a1acc35a93fe8207009437080fb0d3a3fdc68083db208e42a48008c670206345c4d7869319f11a762c394c48d274c2403485fc8baf4004012447d804a1b848008c6701f634042c3847d0a7a1ab4359869d0d26138c8d784f109023fdc31085d688fb11f423d84e3235d319e2718c66a00f13449ca4fb98b463ee27c4c6c10b4e16b43004f6f850e49b403d802d24793d0e14385830caa401c29b4f0d9e723c6c2f88f97073e1ad4785ceed242138de728877f0ef5319e2af8c670dfa2d4a71acd591b9a14346d74e339e861dda6abcd471c66192471b4d478c8e193c71a4a39a0420ac237fc3ff07b63ce478d8a391d2e3a5434786fe94730ffc143928f1e72004451c4c67959e006456147a7891a37bc08382ae8deb0acc2e782ac8d13091c0d78f888cab4cb41e0462380361a0404a45d98c662cca217c289293d0cd67838bfe843b3ad435985eb24fe14f20bbc56124c5011e26b8018804b05dc4a49121008e10343658287043a0a5429380691e4a1a6465b822d0cea188c2ff91e91b9e10bc2c384e309e236446e28dbf066a19542ec8d570d12009437a87a68c4705dc2c3911d09be324a226d3eb0f890ca607c86231a8d02466368c690852319a023c04702ee2522023c587043a0ca43738355012211342718046889b20ec6fa920f01f21132023c58706520244373883b0d960d54023409182ee024407c8d490c473c2c58a40918b0e0874373858106aa0242194c17706522522281c487005e123a194c58709e253ca0bbc1772241067e18486a1080a0e6ca55872b06824b2c06a4177833e0874181817700d23c9465b822d050e188c11693d11dea163c3c08e5522be184c9a4419fa242504410e8699065237d41d3883b01f211340cf94ac889b0e9c1ef8f0d0456031c0b2879905590ca634c858128220874034817706064f44a4c832901f211340bd8503273111367f790c50a7a14ec943844d08963c3431080c70862482a194c21d0d321604048c3df21b63ebc2078729231202448ef83bf07be0ab41598329065e3dbc36054998606161c4a9911ca8230c0c2c384f11dea36f233cc67929a9500e27d853700b21902875c3ef07d22c3a311c6231c9543a61f783eb185922ce1f483eb17fd129e4318728843b52844a481772942235449894d327a2087447583ed263e22f489083ed078a500c99c893f02f60e042fb421d82ee528446a89311166534c27d93d103f643a4a4c893f28220fa41c08957043a129c87554d382ee528449888d52642257aa50d4a1060622cc0bb8a9328224b9c64d54a182ee0c0ca4e8ca526422a4aa4ec303188d504694e9411255522ce68089491a02254c0bb8d01293a4f442c7877f1ca238fc3c587590f021c5c459949311a922ce0bd88cd07923904878813b06fe07040ed88b2a93b05dc680893111aa4f44a4cc8eb2642257c27d90e9127e1fec826d04d0ead50fe3248dc29e17037460640478b0e13cc07c8047032a067c78680c71e153c0e29d8537033e39ba023c58709e6011c781853c9c9f4d4c34e8e4ea73f053c39a52579ff20ac288ec4f31b7914b60cd85830a5934062c384f329e533fe3c0878b0eb2524a2cdc59b12d120ae21a848c8e6700bc3d245e391a24bb4495459b91b24c8449b44bd897a166c22f882a8b3736e42368d00897b36ac6d8846719fd0d5634c86e6848700bc01c81d8842b12f42ab40479ada149c6e7853d1d6a366c02385e306aa166c3d38733042a0b9c1214f0da9a602d400d4933a23a235c45f814512653bd626b89569ca712242e3844492a30a1ca1f450386660fb41fb891a82ef05dc89089511f0e06848e88503048e016a4a8c177294205dc8908699107616041f18951241e140c0ca86811c8e4d7c4249497293e03e42068ef50c6a11d43128e809c8b3914a4e88f69c8b0e341c38928902f)) (q (ReplayFast.packedGroup 6 0x3c1c9a2839f26a250bc5315345a85e2952540c6e107fe0a1c210934511062a029a2d3272881310e3bf87811ca21c5c783903b18851c6e04b91ae8d93213437a45fb85d22b3a150c3d50c3e43bc05387150e361b243a485fb05413db60bd8f6ca6130f7405e817526ea4fda1adc38b06b54bf61fc93449a6f40ec5d44bf3819a2f4a012c3db208d00765f9801d0bda00925f9c01d183e29962af87fc8e1b2fd481d8a6a8bdb1b84666401d89ae0072225c44b0bd9007600e853f819a18ac30c8dc8866b3cfc0f842bd9e0a242a10ed09315c900760128335057a2bbc37080fb284e10042c1820d20020394431807321b6116c6e5801d0c9208746e3401d9b7a34146ce8dcb0232007469b42bd804a1b8415e80250dc20cd42ae8bf2857b03ec20090db0e1a0af219ac0250dc214fc2ae858f0efe394419a83fd073e216c1fe855d0b1e1e043bf8a6507b20c2480993a5207a29ca19ac335139d14fe2ae858f0efe394401283f703fe05ec37093091e0e14fc00c8c888a7f1a841cf92fc857f0afc29f4a658aba163c3c08e55281e220c53254278b0e4ff29f5d3eb1339504e54793dd130914fe06b853e94570f5c5155411a81e28f2515c3d1145514fe15d853ea7ff503c4b842bd9b3a0af46e553fd89da36f29f5ca3d28262c0a9ecca8f21de2f029d2cba11bb229ca984c55d2611353671682bf1a994e6660393dd15ed4c2698489ce884b07042124a9d89ba2a72996d4bb12911a7634e89648c472124311505587e64152449c575112549be0e9926e80c7138403146b18af61ac2733c38f1ccd4c7e181915e80b7016c8544d478ca2351a77ac4e312a51b3e2718ef486770cec36750498746412297fc3fd27b143ae1f690eaa5d30334139479d80921e7283cc40520f146be7cb828707fe0f6c8d7527b87ae509a8e0c3d7238149a61e4927a8bef0fb42fb47f5839e1fd290fc3e92871089e13a8226a2af0fac1f48bfc9d970fac1f783ed15ed243e066890e8db7157c7654025804a1b6c89bc2ed183d413675590389ee7531c4b24f5d8ac20f24883402589ae009274ec38925d137ae64d84d31925366e8778bc68db70094172c4d719350096172802505fe2d4a172cc0d004b157c00c86db004a0b945c54bf380322cca36dc55f24d2009636d802507da2fcc2af858f0efe1e043c58e511caa1d640ff817b1b3644dc0d9918117fa20b45fa4d9b8abe163c3c08e5523022732697c12b01c500960128aef17e70bb436dc0250abe1b6c60589cb15d2163c3bf8e511e0e2fec9fc8883075a2fcc0ff8a2582f620b24e3c88313b51c3e8498bb4800b1c3c00246db8abe00942c7877f1ca21b6c58a83f703fe326c0bd8883105a311a36dc55f004a163c3bf8e510db627e238ec4090d52160490f830904d605ac0ac8e6d109217c40d794d88ddf28bc81d8af88db731ac7838b148a7f049c6e18deb1b35149605c82b11dbe2892253c9f71e0a26da081c2830e39009697f8103004a129c612855f139a0fbc2c7878b0eb206cc4028bf50dde2ff2253c2e516f900960818c1f02064bfc012847585f22f4a012c40f02064bfc0128a0908ea0f8c40d87291a36436c0d294d70bde53d223ac4a707d6103c2c1855f154a4c7c3ff8c51198e0f7c27d86991a3619dc29b85ef0db63dc429291570d823dcc2904103a5fe040c23a853f1e0a2e6229fc55d0a7e271c2c74bf19eba259229fc3eb0a7d271e3c08e5521260bac48848b385be2f7223ad2ff02061574012937d1036436c23a93c30a7e22cc82681b3100a2fc2459c9d1138e3ecc4e4453fa1b6206c2ae8e9d0b1e1e2c3ac81b3100a30fa23ac02507c602f40f890db1036103c394853f1a36069401b84751471040e08188b305be1b361728b488207040c2ae8d2f139e43a43668a6c9a5f4cb469782e5149134be1f5855d0d9b1ffc2c7931f07921e043c58e550eb24d2420988050c260dfc6978c590d9a30fa459cb990fba29b2081c2ed14da273c3ff8c27020622cc5ff838926c7186460c532d85ca26aa984c01914314ba61e492e8a5ff4bec64d8f05178e00949be881b20a54bee64d927fa82a2a4a253c0b9015a129a934c01919553a762c18e9d0f4603a407288670f6e0ed405b886304193a7640d90db1d3a425e4f6838113bd3a7616f89ed13be284c4de866b060e0f8c05e90971d39499e2c184fb0f46439407481190f6d1e8e2bb85830f4602dc8a45053994a2e0c623481b8b06206c82980b70156200c431820aa0a7160c40d92630b7e218c40190528e3b0f4c183871ca4c70f840b581f0a44f2574319891ea35b24843198964a2bf0bec5e3514b85f62f12829c20f077a533c8a4504b80d219d42db41138932044a7aec2f717c53d0e0d58e6e9d9f0f447ae4ecb8796441a6a0c6b50a751bfe74888ce819b009476794830199150632a8d40819b009476784210199040e0d686a920a5033601283db208e040c01284fb1d9e0ffc14383db019a3e5c72386bb20961154063872f02e503362a08103004a1b8476783ff050e0f6c7cb86b50d760f0437f904b1d963c74a7180cc8a83040c0128ecf07fe0f6c2c38f97297a400435a86bb0d7e00247a1904b0a8213c48d64103804a3b3c210810329b51c36852870c9a2f457c68b4799805a00ac3cc92689d9f040c0128ecf229e489c07c914b06cb4bfc854405b80b6) (ReplayFast.packedGroup 6 0x1e043de8e552102303407694731a051a262ae868909ae157458c914d00321dfc6088ed917960bd45ba4c63880202f481193f70a96216c92c8ee50419300e06983dd0aba0074601847509ae453400c877f0f061ef43898c63205e2ffc43a92991e42152c0bd837f1cd23e82631c4d70aba00641ee8c2910ea4a64790854b1f423b9402b91bb28d23212601c55d08ea135c8a680190efe39443de8c03086640bc57391af2871300e26b855d0032007460191af18c64fc45704c6389ae3c1c9f88bbc9807300c7838af288eb0f7482340d381a611d238dd29505c111d6a0a8ab481a71c6c23a80d324fd229e3de8f2881a710042ae801d0b1a1e0c3898c63268a03b494c890f02f609248cb80d3023e01740e58ff506fe229a9a2c55d0b1a1dfc3de8d35a10232d68178bfe98c7505480b8c43910629ea5d7c7bd101f4204536471b803a337c23a855d003a1c6c54b84d71bb2163c00c8bcb0f02304438b840b01da4a64143903b05a2203c625471b88ea00742ae871b09ae453400c87810e2e30a44878bdf21de2ac2487c401050e3fd238dc55d09ae0064558914d0f021c5c2ae8dd920761c6c94c90171a6a2eba38dd01717f111d62ae801d08ea243c2c6871b0f02528454d471b8aba16343c08e5518c650442ae858d0f021c5c8a2836128264d1462183ad27321c6c0f44c6398c6135c80b93ea98c715742c687811caa45141d6909a921f157465a8abf167645343bf87811ca21c5c783903b191e405c6314475803a1574487937509ae15742c4877f0f7a1e0472a843329c6503c23a54e38aba16243c08e55202e28ac84d5375803a50545584ff581da4a5c94c4f29a05e2a22681d093178d2fce8178c6a921f329c344c4331629146e1dc929688eb10cc8178a2c88670fec8a2436187ee451214bd359079647dc1a98297221500762538a09094e4dd400e80cd08e900769ba8bf3094e007400b94eb29c60f2c1b094d90abe441c1c4890e86c308c41b0843307da2c947338afa8867157c1e594c105f22ea21b0c6991e4a160427d85772672228c28f85372806146c0b68e6f1fea10cc36083611e5116de26e8590867f0e3c68142318d4210141f0839b20f20c240348ff10d121a3c2db81a71a22174c118801b067e0a3419d54eb803a2fcca718f250c6a533aa71c5ed224153661f483ed160d535e1f6919ca4fb157c9ee8c6897e7129c5f980cd08ea4dd25f9c01d29ae4dd42538475081603b493e81ab23fe2fcaa6bd375094e2a945918425879215841f6858d220e109419953758bda129c64d52b9a0763112681c38918792fce143928e921f0be45db43c787da0f1c8ce45ed894e282400e85ed002e129c2c3890f07ba1b3c27894d72572340c02f8b7c921f005c367890e958f017c1c581ca921f005c48780cd17a6432c552490fa7e2243a2f6c4a70bda1b3c9f88bf28bdb129c2f6801d07fe129ca6c885b074a4dd4a718ac705ea2b6aa71c3ff10b60e949ba86b507ba411c90887af280a2f4aa6cc4a71646157c00e84a7154a5364a718c7b1e0e05fc391920d07ae395497c54e3873e4d4498087af1ce22f4aa6cc58f225e1e043c98bd2a92b28cc81d8afa9a6f34dc52d53ff937622ec865897aa4e70e14a4a4a77a81e29da253c4a70d9e49ca400d2ff058e2002939c4a729d52a0627894e2938f232481d8908894f129c2c18875003914fe5dd927314a9129e2538a81132d129e29f8a8127fe1b849d889c70aba163c3c08e550662129a4e3c01d0aba2a049ff93b10b1e1e0472a86e11e4a18d4a6789c707be0cc4a6c49c7a7621b842ae858f0f02395419889c6a7ff4ffc540855d29da2804a78d14d0f02395419854ed95024ffca7694ef937a0be44fc54ed950253b43bf87bd228219f400e8ed924214ffe54093fea9d703342c394eaa7ff28649d894ed0efe00743c08e550f7a450433e83ff264e0a1c9ff885b073e48429ffcf0527fd53b62ae93b10b1d5366748897895032a04066858729b21364a75c4f10c56538e30c8dc0a9b32a0436794d8a9af03342c384f129ad537656b94db85fe2b02a6cc587150213c406694d78c5653569e78dc0a55b40e447652118f7a394496192ad02f6484278fc4051e3d534e7828bc0a99f0f8c05e8e810c4a52661f18287017a1bd20bac28702e950e67828ad495032a048a651d3880a0f8c14380bd0e9a05d4a3981f1006e03ac39791d2950315743c08e5506622a04a4c542782da056c829c0e701d6006a540d14d20a62a0417f877f1ca23c1c5b54a81a0a62a04a13877ea0a7453482983ed287200743bf878b1ca21d6471f8201036605ec06b94730d423fc4a56c2f905fe2d02a39c40507c60a1c05e9473095d414ea1c8a81003a4534a6787811caa0b94a56874d20a5533e0b794c4a9930f8c14380bd228e05d4a63d0611d0153164418c46a97b3954a56d405178d528e40e8ca4a9433954a07549fa1262952a4cca81162950e6540914d0aba1e0472a8331281e2a4a377c717145e480c37754279ca23c1c63553d9876a3a429d2c2f914a52a0600e83ff15020f7442d9047074a1afc9ba936d0c564e9430c84d71bd238e41388f0515814e968a6877f0f02394472a8f0721262ee29bac287261146be1439309017a46ba9a2c77f0f02394438b8f0727b12a0600e941515024fe42108a2a95031b8454094411ca2))) (q (q (ReplayFast.packedGroup 6 0x10400e882d0abe05ec554914507da326a554c2a5193d29ae2af801d00820d6c3438cc90dc216343c08e55280a2aa457d8b1315b650841768a6b164a53245764aa98b1a1dfc72880411e26326a343c0410c3a1a1c5488a4785fe291a343c55f00820d6c30e858d0d0e2aa43c08e5516ca2dfc3c08e551ce20bfc5a34b7fa80a2f125b2c30924a20f7c8bd4aa98abe01042c687810e2e40ec62846878abe0074020861d199216343c08717207639543bf8e510d0e442c30d886707be2b6c7898bc48d0f311478994948d071a6c8c492430be20c242048e6c8c3b1b841adc0410c3a3332000c35b0d061a1c000454387ea1a142978543225929ae3e4830311d11c36020870c912b138c47447b7984250845fa470d803a332230ec55f0b0e1b9c386801d00821edc664858d0efe1ef481787811caa161c44a9405176e318c367861c912b11d4386c01d008233242c6877f0f7a40bc3c08e550e1a22545bf8c68912b395438b9081280a2dfc44a8c0b0e9a2f12386c01d008233242c6877f0f7a40bc3c08e550e2e1c3454391251ce2442c8408097176e184c7518bfc8e1b01042c687811caa1dfc3de9081280a0e7c38683d910ce296c3a68a6a8e1b395402094050e2e34dc7cb870c8f6f157c02087b7155210cc2c687811caa2d945898b7f87de4d245bac6471df52d9621980410b1a1dfc3de87811caa501456d83e3205e411c5834aa9808200745548c9f05fe2dfa554c01d00821edc5938aa927ba31f2554c3dd073e3c845bf82e918451ede2af804115521edc219858d0efe1e043de87171caa40bca4a8e71160e2b6c582c3df10cd2aa62af8041003a2aa459383d727d210946678c9f15f240ec2808c5302764c4c1d281b51ea92be638a87170e3e1ef43c087bb21424be42c7452fa05e060c2974ac78f861be473a4a77851a006a44ad2b91521219e1cd919e8f6f2ab42198a328e372ad48778be28e33051493b46ef9b362a4a2a4c1830d0a39d220ec41b083a039443387b710b20edc05b87891ad241aa10ec7150e3208742a446c3938e2b3a2c5c0c3016235a49b54041a44a01021d7c2f929b50cf617c8ad0856f0f8c05e82b6866b103c14391eb01da1d3425a945905a10af61f581b2845b0bb461440419cd208b40208e69057a157407f92e909b2162c3c1871318d6271c5b942bd85de30343a694c484af0a245b29196849b04ec0b6815b039205ec9b54041808239a4116c55d057a1632020c55d003a08b41268e6904ae01041398939030616343bf87810f061d0472a871321360eb41d788fb0716072c131835680830f7c020801d017a0cd415bc7291f5e092415b81f0866b0074020855d066a16343bf87810e82395419e8287081a5264a6788950b5646ca19ec55d067a060c9ee8ae921360ebc56286a787e22b1a12bc22d049a39a4020855d003a095c49c93dd11ca103c2c2872924b2465c170919a84af010400e86a70e52103c12b828701da1c6a12bc2570aba1b0c2c687810f06395438986ef14ee2c141c581cb15f2098c6f94b05a81e291257cc05d135d29dea078a828ddf060c63546c3a82a2a5a353c3df0aba007435382e50b221e0436193dd0ddd1b0e7488a828d4f157419a858d0f0239548dd43358aba135c5ba424d845a01042ae801d1cd209341f18ca70b1a1e0c3898335127224ac0c193dd24e623944a5840f0b0a3f5a19ac55d0b1a1e0472a833518d64f749918af8867b2fec1b08b04866b02f41f1872926fa092419a424d8aba16343c08e5514ed08b6775874d1dd639a4361822d12360ba447d422d808210241ef830907820a24116839b105a490c19e91cd049a39da116c0bd08120f7c18483c1051247ec11686a707361cac77391cd049a17c473b91d70db91b0e7348eeb003a329c020855d0b1a1e0472a830907be46ec92886190d86198ca1d517b9caa1c5c8bd51bb8aba503c8dd525187be45ac1448409061247ec116822b0d4e35a48c494e5096946ee5348361145d3baea628e698dc2010253bd32314ed340e1468f1e98873b2c0d94c0388163fd23b7c41122410b661df83b9068101062c3804108221b9a15ec7811caa340a10ec76f05b101068908041043a0af259dc18103950af600e82bd04e62cec23a8b8b0aba16343c18713138e322259dc55d003a0af4139858d0f0239543bf8741110624dc210892708ea426c4a283ad075e060c4828ac7871652ca4e3c183158d17ee3c0871722490af615e84d90aba162c3c0871724ca2ad215ed41511b1087602082bd043914be342852e857b0af426c85870c390af600e82730aba16343bf87bd205e11d449f421d808217ec2ae858d0f02395410e84d92452424c464421d808208742ae858d0efe1ef481785fb057a49c47828a5c8dff16343c0871724c90af62ae858d0f021c5c15e8f05138e4f8c464468980ae3baa2fdc4d7043a15742c4877f0f7a40bc3c083db004a17ec37f92710842310a2fdc55d0bf649c400c8a668bf7006448c421d803a09ca069c39f1f2d0106069868919560074020847518c6135c7828be28083157400e847509ae16243c08e55008246bc10e855d27ba534a020c55d08ea135c020939906c217ea020cb3b0082323a344c55d003a300c34484d7194e16243bf87bd17e531be928877e96eb2c640208c6e8d13300c069855d003a1a2417285890efe) (ReplayFast.packedGroup 6 0x75a395c39b0e5549f633b92928e571a6c39547cb87d21f2a93bc57523813d4e7a98031806200ac08f52738b023c9434c86372806086a775c5811e4a1a644518eeaa4c7221416942998ada4d6460c82992775494620085b324a2419a20bc575082d49461dc8ff4a43b40ac83580ba9e6301c40ea8f30846b3d6411a4f719ee2168c74f51c383264c62289c3d10cd615948e184f70a25486e1d081dca4231fa437351d78af2408a8e1c66b23851e8e25587a2a39f0edc09c4d4f9a9e3492887c03908811dce004910e80e701cc036801a8dab38ec3298e2c8a9315243b986d4a397086460982e916ed05ce00381728a5714ac0e451bb833a064c42651b380ae077a8d2d0d31bea200a6edcd1f0a9a152c106820b077603a44018ddb0271467e95281d6a2f721c476d506b861e055c835516ba502004a8b2c2f105be2d5a81dc4070836082481d8124a1370e2c9fa507f9eb23f2c08f4f7587423dd211fcc2b047e2e2281dc1a301753f5e2739164846b3d4411a84cc9ebb08840aa83408d473e3c3514eeba53a3c0a773c0df18550df67bf837c9d7f0e64203945e8a5b14b48694e73877e0c349d04e6da436104a734c28720c5300e1438c028b7f02f440185bf032e188a6f9c15f03e5374e056884d292e01ac0ef4d9b874220540ef4d378336077a052c3c907de004c3aa8509014915ae90e9210814b0f242b583ef00264eec2fb87350ea602940958e5101c60802697d1cb03c1333e85a8163102a076a601c5b31805314e2049336988b01ac00d482786124aea395c4091dce1cac8e786dc82ab05540b2801a8d931a6c2068287104e0ddc65b83b7061e1b2261ec2f917c1086617f82ed16ad085e10b82190e912ff64b6818d12ed2fd61eb83d512e12dfe115801a96d3494c8494b658c664dba5a5c2ed05c626da4b7c96f071a25d2593c56f0a3d2c2e9978fb6960f0f5c7394a6ba0d225f250fc3b9051a46924d4c9a908a1283e1f0908702b2275e3c481f693a70be418188ae9393192c6e943479db60d1c9bf49a9a0fe21c2402c805139d261e4bc89fb029e276a438c5ef0e020b522f4c4910bd21222402c63314311f9617682e913490a5e50b86e5052d1ece3d980a1013e25c23d9c8a9014e22ba3bec633139d1c662e186250b561eca14bc297142d1c36095877c8b3f0dfc7db42978dbe0a5a2c5c3e312a10a5e14b858b1446280418182f9118641a44e2458b93f220144fc829714120f2c1f7909b05f21ebc3dd82ed05fe1ef43ac841306fe167c386858b002e1c622c5c3ef05f20f2c84d87af05da0bfc3dd875908260dfc38687e520d226d42c589888fcb266c2c589f28e1b167c3f29351133641a44c4459f93aa41a44d8429794320a5c2cf88050e1a27da2cfc59f13fe27dc4bc940f0fba1ebc4db87bd10e226448169081139521c63de8ed92146272a2cfc59f10d30bfc4d4459f87960fbc30c909b05f21ebc3dc87bb05da0bfc37d875908260dfc3f2896f0ad2481c0f380a50b3d1f964e7902d01da087c4e1459f9ca203fc2cf9351132d167e4c587e5258634bc960429794120a5c2cf8a2314020c0c461902d05da275a2cfc59f0e1a201618182ff1159167e14b859f10091c66434902f0e3227ca434ca1f205a274a402c98312f240b417689728e3340b44e4459f93f2503c3dd875900260bb4911902d139d0a5e2cf82968e1b22dc97389788b3f167c4c882ff130d167e2cf89e705fe268a2cfca1913f2162e2b483cb23ee0cc214bca0f13ee28444bd89eb132a15b414b83d707de362c4dd82ed23ee28344e693490c26162c4ee8fed012e26a41c393ba8b174c841c0859f14150cfea028b9685931c6481d400180020104164861d14d6157c2c6878b0eb2201464d4001867e0b241ad8041003a1874000858b0d0f0f842078585056e1ca492c8faf232e09241108ebf1cee0b2ca6891888b171a1c2c594d90e1a1f2e1c486da8e1b2c1c2af91448d0f31f464f8b2716160f2c8ce40018e1a157c30e82c9008216343bf878b1ca21d643e58687030616343c587590f02395438b877f0e8203fc19f831506b6010400e8805152221a49f491250a02442c72f81430b7a2dfc30d8615066a302c0008b708d0f0104164861d0e1a157c2c6877f1ca21e2c3ac87cb0f02395438b8c69150e4d24343839316d11a1e19f82c906b6010400e86871eb91f2e2c58afb1c7e20145834687a2ae21c419a8bb6867f007434382c9008218743e58c3d188a157c1e5833e8f9709cc535818316961f2c3fd4b4b8abe251c2c687830e262d2c5b84a6b98d20c0c49e433f867e207a343c35b0d0e161443a82c906b601043708c9b067e455c36d468785920d6c0208a6b0dc2162ca6c833f0d0d2bee0c18181160d29ae61e87ed15f51a1e1e2855f220d162e93e8b1285930d6c3438a6b0b160f848b5869b105a490c8c482c9239d2aa6394841b1f5e068c3c4926310051ede271891e8b171874535868706b6010400e8aa916ca157c2c687810f1639543ac94c30b16161443a82ed0f6d2d9620e870b0f021e2c72a87591936162e2c58b258abe4d222c5cb250c26162c18193ce8b1716141f189511d020c3c2c54b25964a0bb45fa4b2583660fac181891e955309cc629841d103a333a535c61d14d601045548b130abe16343c08e55280a0bb456d874d15d92aa630e8a6b06b6)) (q (ReplayFast.packedGroup 6 0x241c2718af90c62163c9ca911b224a14043c986170042050448c86f10b412d668668920895712ac1d38a6d1f8a058475a8b5910161b8a75acba1285e3092255c4ab22be3f140b08b591bff135c3db4b598abe163c3bf8e51258605ec8e34aeb874e2b441ea8e93268a50149fc88df15d61ee45768fc510161bec4458a28969f1b841524a6789c6490248ccb9122b62462528c64b0ca24dba152c2a522410d466c5818d124e510c61242a5838e06ac5288aef181a0a945a78b5922760fb42af83510212299a1a8c69906920fb42af83330db605ec1a8834d0a7a3ad46ff4b59a5d2157c5ac4bfba88e459a5acc3ed066605ec0c6882d27cd2d561f9855f0b1a0ccc861878103121c5c7f98083224929c618483e102c2427c40ac815233d299e5aa8a7094a3303417c8b98919715841f6877f0f02394438b8e3f040239049c9814d0282038a256c4d309591c36021870d03cd18760aa81e084d70e8c1ec81ff040205ec06b81d7233e01ac03883bf0f7e08820e3cbf7035609ac4e786e115de071c30e44ab8956232a30ec3a50abe163430e87938f021dfc1d283d907fa0c24433901314e518762af858d0f024f741ec8793207a299a0e3c61d0abe42542c693dd0f061c4c52892e923720604219813b038e249c02f8b5894a3157c2c6877f1ca2457c1fd912d258619f40bd8045123221f67498b908f27157c9ee858d24662e443c9878084d7273c0d5826b14a23b2c5fd842507da29cc2af83cb10f92fee94583df17f53b2e5748a2915ee3b2c2b0847d0c96515a528c1ab04d62bbc52883df17f6109491982a5905a157c0bd82a497f729a42af8bfb2577219c78a4a5194a24a2e2af86f7257529462128a5084d709ac8904b7587262d4a43ecb75107d09ae00090c707c206ac945885710fa05646af8aef0b1a1dfc3c08e511caa2fec416826b248605ec02b8e3f10924aeea028b9297f74f745fd8b4f85fe2d3a945c00124ff391c5a85241831a2262919ca290fda299a8afc9271d262e824d8c2f91361294617c8a509abf156c613472b8efe1e043de8e55205e39c45c841ab8e5606ac5fb8d5f18191c7e38f87bb280912ae7498a50835706ac1748b6082431074255815b04124904090465da6be0f8c102873124b24a2ca5f865d03e20f048c48f8f201144fe34381de8cbf197c189509b9d26294a837d0cd17553ec63708c4695534f0472f8a528d0f48cc7cf42e788563f2c6cf42578802216a0d5c2e703562aa412b468388b23ec48c4425785ce1b8412b872b035625241ef86831c86138c54985610b1e1e041d392008d070e9c93f8a93194a48043c0903884af0b9c370872b1a3106b68af894883570b9c39582570dc227e40d586e10e5205ec207858524b206b434380010d0606dc95d909a835b1b84394817b103600740d6906f21372a4c6358ca516e60f5c84d41ab8dc227e437081ab0d0e2a4c3bd94bd0f0106ae370881b003a346c8378f71035644fc3c0859126fb1374649513f95261c5c89f506f8b0a346c34c906ea27f44fc65242fd976a0bf463650b9a17240e29bad3f913754dae892910b012e52329acce9312e1095e12b86e105cd464e6cf842b23264d929a2c4dd27e1095e1738585081e1cac394919b266e095c68c5337819a34664a48e93178d0b9e1738d192241433e5c282f517b93afe1718bb88e1f1dfc3c087bd1caa40bc3878c6885cf1cac75f82e71abe433a92fce551413282484989bca19f27e41ad8d3315250b9e75f872b219e25241738b72a19f10041d290cf10b625f28bed405115d433e1ec800122fa497c8b4882f114209cc8679337235a24fc2a4895ea66f150c641855b20e5497e8be8fd911a945f60008ab51c8e2f8c74989648bdb20bc2f650cf88020e5c92f90ce91935014464482f8af23e8441781f6a1fb395438b83d7224a140436380970276184c87e4ebf8e563afc1ad917ca65f40bc4f34ebf8e563afc8becd5f13f13afe3958ebf1abe45f49f48ca4a2fb1584840801909ba0f5c3e084d122fa324a8f9d0db194d3afe6558d5f88021d9e1ec8d5e89f31d9c3b284f90e6e3f023b7d3e917d11cae39582ed17ed16fe42a902326be054c2a785be8be703a407291f310c217cc401472b85da4a04395876f265e376c5548a6d1d7e30a43bd877f0f7a0bfc5a7902f16b12d569f6921f16a94cbe3b7932f266e1a1c0008972a66f0d6c4e7532f879200049fc89cc8edf469400e472ba5021cac3b78aa9881e1614554472ba5020bb43958d3314d91cae176876f0b0a1cac3bd878b0eb2273c74e8bfea1df135c55250c1a1de2702554cfaf0e52496407281551a3e01c4860468795521a1a98cc2f914b9454e17c8bde8897139c8bb443185f226f2148c2f917b906ae68d869909ce454c8ff84b5035602ec264843110c6125c3df82910996112c31e51ff89ce03a440180bb290d41be771938d280639bc7c046a983463ea20d6c40f23fe41bc35481ad29c94be67948ab0a5bb0a243df52bb8cee4ae627f815d08a90b162ba82c4a54b007450a4ddb9cca427c05b80ab1bb546968d28165234a066c03881d8a2fb395457f480d8d0a2b1c81746918e5206447d7883b0b0a15e43f7880d0126155c28285ad0b621a448be52958d0a44aa949ca63205e2952940c30305da0bfc47a527f82c2427c84380c30162152c68f820b25ba) (q (ReplayFast.packedGroup 6 0x45dc4c948a9a2d2157c37ec6fd20721dfc55687bd21022672445c6e1074a2c3c44583fd06122b1438a877f20722b3c98991030276157c280938f1151222e587888b1ca2157c3bf93c70b1d2c3e4558fd913392b3e45f8cfb14392b16728901323ca230a37ec6fd13312ab61fb858d06661dfc0c687bd210227d2445d16723ca22d23c6cde706851b0e3c68cf68d4f182c313469f872e09dc44581e9035609dc1cb86a70dc20c2400083a507b2149c2af858d0efe1e0482b87bd0d861a7c8408a3c8d3f0c241d291f907fa0f648dc91fb0d3e094a361c58d0f0239543fe940515c91a9e00081e9035609dc1cb83a50dc2157c2c687811caa1dfc3a083d90d861ff45878183280a2b948b18a3d20ae0c143538ace8d87157c2c687fd0f062cdc587871327d228f484a86c311e12a96a028ade88e3501456a41e9872e09dc0d58aa50fca0bb40008aad0abe0d842c68a2f0f021e149f483d70e2e39543b18b1703ce07a436386c50276025c3098663257a2b14213842d1622137403285f908e12afe4c8916713cd2ab67238000954b0e5c13b81ab06a2222c5a54aa185f226fa54ec9b71503157c37bc6f72809222e2af83608e3727ac6c58a108dfb27bc6c58a1c8d3b00048a68a0a8957000450a439784ee06ac25581d7165e0e5c34e83d925d23a241d18403169e1bf438d914d008e1e0481e8abe8e37157c48c923d19a91bf65a7855f25d20e8c744840307760f64060826b1faa184c37e905723c61f0426e90a319851bf655f802715411a7634e849d0082011c3708a208d3b0f645b284a70dc22ac41d28cdf210240f43e0439784ee075c1cb44a7a12a09ca1cbc2e317bd075e13b86fd09560e5c24e84a707460f6444581d71f86127425380cd07ee15742c384d7229a4e543bf82bf1ca207fc0bd884303bd075e24e84a707461a740eb871a8d3b12742ae869c8e37011c8a687810e2e1c6a445c6e1095521b624e93cf1caa442c46446fd89560e5c13b81ab0dfa1b84023941514791bf62558397093a129c1d18b4f03ae1274315858709ae2a0230fc127024a01ac05d439789560e5c30f82770dfa1b8444583a303ae21b248ccaad0c6600649068a9d02f65122436caa510da3332445c0fb0746075c2af83f71116030460e8fd506ca184c6fe8201272a1c8c26e8e5522162a7a445c3a303ae157c1fb8c21123218cc851920d0f8205ec38b888b238d24665f19345123232f2610cab507aa29720ebcdf502c2427c05580b70f12525c03581d68dfb09dc255861f072e1bf4370855f18424e3c436896498434e3c46a46fd819a39947e285590d3b18ac2c386cf09e21bf4a6a43978956187c34e8277003a425407f86e1072d217e57c81e6872f157c2c6877f0f021ef41cb885f27ba2e821cbc3d907fa0c241cb901320ae2ad25d0d0811431217e42f879315111a76255827703561b842af83f7271e430c34e91ad1aa5187e25582770356187c6108ba0988b01c46224c2190de1b842ec8b3307f21b4c2268a3497432c8c7e280cd0dc2176456e8ba111e223141fc847c983b202c273807704d6049c60bd15903bd187e25582770356187c370801d212a157c3fe801d133a28f49f48b37180f15d45e5d1c11e29187e370855f019a1ff430f8ae49743138c8658a348c3f1ff474988f0895b0e9c139913b213e2f2c04b861f095a506c64a4b65800228325acc3d721860ccc2c68eab0e192d3e89d92e895d704948278128895712ac13b82ed194d12ae13b82ed095522562c7914d1129248e17c8910920f501451344ab84ee06ac58a84ab120d24760aa8342920f0074483886f25f5241e066855f271e2434a178946895706ac13b8b15266e12ac890486d889a428a255c0ff095621bc4368793152512ae365879f0abe20dc1ef89f9194a4fa454984ab10ad1e7e2c0869926724e3427d927d280614dc7648edd0f3d20de5e38ca5285640e21eac61b07aa2d923dbc0c105611e4e2b083f70666430c2c6804301be1e0472a8e711fe51cae1748b728e3b137458f44ab93f24f741f08cab0e3a31aa1a8c2ed05c62b5a152c4e311d509de0828bf684d701dc13b41c78abe13749a2858918de2e42082c1c703560a945a7826b07b20e9c2af835115de0fec255913b14da40f4391878125864b042c7817b01ae13440ed81df024a246403580ad020912ae57783510abe12ac135463190ce3a3a255c4ab25d1168618490508957362c1fd84aa86a3157c13583d9074e2bdc1a88a7307ae4fe461285a1004a0304603903d07e61c8c3c082010b1e035c26881248b43157c974892709c6163c3bf87931ca2459c60343519f8a44ec8b092e906a2301a255c333225a05ec33e804517fd09ae1d38aeb09560f5c13585a10c62341c5cd93f9106e30822d0c26b0956157c8af85a1120e2e6c93884e302d22e5c2c7931329621cac13945a18fba4fc426887b71d264d144919177123909ae25583d7074e1684318826b16b24fe45cb4b5987f60e9c3ee93f109ba246460b426b874e12ac2d0863107f60f5c2af8b5915f244942808097027609ac4058e51172a1dfc7804b59874e12ac2d088370c612466405807702763db40ef483787f60f5c2af861b1ce22be490387af0a02025c728813b04d518c65d093451ce230743dc90dd101516865ac844d22be42848a085dd07f60f5c0f1855f106e) (ReplayFast.packedGroup 6 0x1714184819f1d1e404c4228e550efe198c33b90390abe297c1eb86c48b8b171493e813b0abe17c42fec55f07ae217a2e2c55f0b8a17c69ee8a548b8b4fa45dd817f1e0e226490687230c8a4f9229fc61b107d148e1ec80790abe148c54092bb144d067e3508309074a0f6433a85c51dd2067a291c0790abe11f437b8ae115aa150c572447d80f2157c23e8a2727d22b7c33b8575253a13ec5838ad90f0213742c7447d80f211f433b929d09171c749f8447d946a4fa459643c78002007438d8b64866b0bfc51f42fd85fa40e4652842515160f1c52f42fd8efe1e0472887171e0e0bf417c853e85fb0bf454142cb93d6424c4da42c780020074506942f13810aae00e8b6521822602147c28d01ce125c0578094842b139c0398127025203ac05d421189ce3c220d4c0eb1ce505c667a827d1b05032e17a890c80f30c540f480790196084400e858702e20cd46784171803a1d341ef82870cee102c0d480ef01e2085413f82ad02e2451c76b41719e5605c41248035041a1544856421581e203bc10a91471e4508561ef8287275643ec10a41a98e9a06a2108c31503d2032c03c840b0cee1d3410882870eb64ae443d421587be0a1c20581a901de03c474142118aea10e40b88eb30a460924927415d87de11f2067d2e30f01032e065831503d21fa46a840cb819e01e48b480790cee0c540f4840b0b0e08540ae839b25721dac3f5887b0422465c107875b019615442a9828f0cf2189c99a415d80f20c540f485870556057435482c682bb01e415585750cee0c540f482cb07721d6c43d84ff02ba1e32165c31503d201e42c382ab06160b1e87f86e6842319dc2058583257221ec1088ee2855719dc3b54215862a07a41d28e4c81ab000406a40cf80022d3c06740d5842a271203cc31503d201e406a82c708160a1c1ef91a101da0aac3af80b90e9a007419a82d10be218e48fd91eb28b61faa163c0d5184108560008f05142106a6143875a819f157c60e407981aa000400e831503d2161c5a78079035213d403f80cf1a4a03c435f84531a3a38a413e89a68353035400e807907360c540f4840b0b0e06a4278821501e23f1c9b2802b058e4e7417086bf0a050b1e35d8078842b4d9c7d141a981aa007403c831503d2102c2c380cf01e213c40d48587003a00045a784f1050e0b1c86c8ffb1a2a2ab20d4c2e10d7e123a067c07907360e9406a801d062a07a42c384f103521d6c0008287051a033c08088b705f222ba0d4c40b0492082203cc0d500022d3c00e831503d2161c03c84f5238a01fc0d480f108a6385c7038d251622387a0d4c07f0002042c70b88bb117e10a445c407981aa00045a7801d062a07a42c3807901de03c427881a91f8e088410a8f231e5648bc55693ff0f6634f413c8ce8842b4ee486c41a981aa000418a81e900f2161c27880f1169e06a43ce93650f3208546c886630abe18ac2c78d430f0226ec72a86191e2106a606a8587062a07a403c84f101e200740d482cb21b10b86768878e85973fec79941a981aa000400e831503d201e42c384f101e22d3c33a86710abe163c3c08e5503520b2c27883df24d64362165c001141106a6143828f059618ac2fe8d5680f30c540f4840b03520b8495b807885c303543cc8c20835303540008b4f003a0c540f4840b0b0e0b84278899303520b447568e530b0e13c40008b4f09163fec73e89aa83530a1c14681a92392033c7fd8101091622b47568d9e932719d433893b913260b44756848893270a1c146828f046e033c2fe81011cfa22b2170c0d500020c540f4840b0b0e001c278899305c24a4494781010e9a22b417a88ae93270354000801d0b0e0c540f484f1169e157c139858f0efe1ef44c9874d1841264e33880070816092494784b5077e0ee4143828f110a33dc96789930bfa122c6a18ffb1b2122862328e20912319c4448480184f209f46d347ff8d1e34423adc40b252e08220d4c3bf077206a2170c3bf07724b2a0d4c5c51089035618a81e90b0e0b84184839b0352228406a86e70b0a3ebc92182cd18a503561cd830908160f643478d1110124b2c06a880104110b8618a81e91aa216143f48faf0e5222743ad82e11aa61afc5628d170ffd354e18a81e91aa22b3c2c2889d062a07a43f487290b0a1d6c1708faf08162b143ff9193281a0d2c31a8d53042a01e26a9ccf91de23f8c2fe806904910b8620580cd05c12b3e33a86710d5a2b3a678d2bf19e11ffe3ff8aac9aa3161c95f831503d2161c678d2470dcd08569b29234803f1d8400f81c18382085200fcd771ae235ac678801f1aa133de4da902f1389330e9978a008fff3c643ff82fb169129de53b928e992b0f4c2b081e698df13447848ef4910b3ab444282d4984300042af93b1183b163c92f8780969f135c27188ba962309e423089a6961f40e43bd8aae861b0efc1868cb705a5241647c902f120912fe09384bf023d2b3e65b9188958b0b3490b91a68423125c10847ff92021ffc4634aad915a0bec4cf488585a23a5c74a85ef1109264ea0492a691170a1c1ef90fa8d07016434147f189c6259237ece7703e11a7e2d385a30d5507a60d58277072e07a434f86e1111603fc37e855f13261ff43f887931309264e4ce923d12d91bf623a86fc91532844a1789c48dfb22a42af86fd155a157c4ce896d008e00644ca84d109ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6e11b82f9000601e411b823100d209cc2af83ed0666063423e423182c20f8418484050ffe4b52034c23705f208dc03c800302c201a443782311bea0e9c1f0855f0b7a15ac3bf858f05b61b3a2dec303122d08de03c8003074e05841f08237213e02ac05b922b0443088403581e0846f01e400191fd02c208dc370806904e6191420683a702c20f84184907925aa174c448423780f2000c16c91fd046e16f4338942b2072163c271894a8b7b000c13982d900f219c45e783fb225a362c199867d0b7a2ed2338c3a702c24fdc7e292c7275e209c0dd9048846f08dc68c42dba18e15e495081f907760efc0598897292e49b40ee423780f2000c11883a702c20f842c38e6527ee3f141ff90490a9a152c80281e102f618441df8f6b00520b6c317920d1d2a1b3c2788237113241645b746658c322f6a322c58d0c731dfc318ce5122ce31aa314c39914e118768a68bd28b7b05ec31440039502000c16c8adc80072a0452e80030abe0ae418a8079037a0614142c3ed07ae16349c483330f021c5c28488cb0e1906165408079213a2f1a034c3a700d21a6479286370c6a32dc82592af0d81027e90f88da80073a4c52e8e930c62157c2c687810efe01e407f83a7060618e40018273013e0c249f1840520262f3a04fc58d0efe39448b387811caa17ec5e0809f09c6478c72f83d70b7a0222001c6390c623a4c2af8079074e0ae4293861d22420f642c687811caa1c5c3bf8e5100f206f472f910b07ae449482b85bd01360264182818517822eec1fd912d1df64b04961866501b6000a0c2c58d0f021dfc1f98333218614243a481850de20a1231cce9306061b845e3463185b23a4c56e461d8d4252aa2f8d2c301c64b022e2c77b2072297a2d7c303119d14fe74693c08a5306342fb4523806a41b2287cf8b04aa17ac24744cf861249746818154867701449514335860623ca197d09f1f8a4ebc96381ba84971fa4125430da532065c0c885b301da102c0388a7685b3102c03c824b074e47745678faf01de03c40aa834305b20c3480586c10d2e1b5c91b82d2861b092c7d78079074e03bc078861c8497092c89042fd994640bc63442538ab640e427b850e8497102c744807882df527c543407982de0c540f4874d065e05bc18a81e90496007c1ef80791aa206a42af93b10b1e1dfc3c08e5104a6533c2c585ab0c6a4ea2129ce550abe007417e8253058e38fc8b3830d17f90cc60c684d711310cbe18a842103d10c36a0789ea85fb3a444c0424b82de0c540f4874d04950b1e198899484970c540f4816f08424ba400f80790abe092c16389e714ce22da163c55f06062fec45a4253957e25e4748872284972644115c3031155007e0b7831503d21d3418a81e902de00046a881a91c8e007a0d4c40d23d60f7c0d48950803f01e40b780cd036a4ba418a81e90842354400083df003e025c11581811add08ae2af858d0f021c5c12993930f9628b200fc40d07be0a1c15986f5055a25448d0862124b639cc186822b065e0cec7688fc704963f6c00f42539d2228ba0d4c3df050e0304147888b05661bd40d4801a811316343bf8e510f020fec77d912d25824b0c28486030bba19fc29487651f82022439b419fa50a07320b7c16f033e000454e83cb05f24dd20cfc6e1033e45a40b78079058e094c18a81e907fe0e9400088a91b160bf418490130efe40e434e42fd8e3650bc4da425380022654a178988833f01e40b780010dc200740cf85231151067e4ca896d1bb226220b7c19f02de34cc19a416f82de094c2c3819f099e0bf42af93dd02b2431c1f0831503d214fc2af858d0efe1e047288e55280a2ef47898bb48a7f3c7c146801b048e490c37342fd862a07a40cf816f04a608c469987ed05fa2ed423ec3031215094e129819f212a0cd21d6c3fb07e627d219ac55f278e163c3c08e55280a26f2129c19f066a129c0b780790abe10cc8a2858d27ba0eb43bf87810ee23954a0286c50cc6094c8818bb884a706045dc86e110122fa42d78252866b067c84a816f062a07a4118855f27ba2ee417ece93127d05be03c816f0abe16343c08e55280a53720b7c079132e067c84a90c700f20c540f4855f02de129c2c6877f0f021e0c3b88e550e26501446e82fd08e2271c56042fd87fe0e941f0830922061a3c17e8aa482df425403c816f15ba50143dc87511d264ab217ecd1110123c7c72c8253051a006c33e922d1e8d067e17e819f29dd0bf60cf82fd08fa157c19a853f14ae2984a238f12866b157c21293e915022f243bd867727ba1e0419a8bb488fb01e40cf855f0dee2b5c513877b27d21f2c3c08adf15aa19dc19ac39b21f90bf60cf847d0abe0bf419a853f14ae298c1e583ed233a511c71f8a2514a90cd603c842527d20cd45e7879f17910cd69f494050f721bec280813b24fa329217ec47d033e0bf429f833514ad14fe17c8a9285fb0c540f484250bfa4fa409d927d05fa2f242028309073633aca02452387b22fd429f89c112e2362c31889b4833f1b840cf89bd00f2265c50c831503d20ffc5fa94050f5e3954747929b13d9067e1ec8523033e2a042e285f114c61dec2af93dd0f02219c5e045f18abe10cc53085fd02764c4c9ee8bbc8b8b157c2e284330ede298a2e2ca6127d22f920cfc5231502067c531855f27d2301c5f4419f862a07a41ff83a507b2) (ReplayFast.packedGroup 6 0x200c0af878927ee0b742e988b31949174e0818671184e0b762e98103095a16f437086750cfe1a2c17582dc8d17307ca368b988cff12b433a86e10ba64e044a44675820612b439481911f5e200c038840f0b0a49643c485d303562e0c314c4d10251174e08184ad0fd216f436785d3170612b437080032939174e3678b830ba516f63d082050d2112b608184ad29020a4465244ad895a19d42de86291e8a09cc2ad867f0d161b3c5c1468b8206000c67785890f023954a4080030d16530c8498ba48d17000c2e2467f89ee174c84488210f5e04ec3de902f127e0e849a546758c52040c2bc82050cfe434c868933d076a07dc44b804900aa066c33a467f820618a413984f7040a06ac33f8205269a15e438481f501660ed468f8209242a493233ad0911a6d08169a6820503222e1c68f420588161fac1068153040a15448e745bd8cea18a47b98b830b7919d631481030af219d4869819b21a23d1499e83b503ee19de44b935700aa424233ac57904e613dc33a8677035632ac7d0867f8276208233bd465195519d69a684110cee19d49d9918a8cef19dc84487bb0e96322233bc003126e0bdc5d946758e620664a4546298206211c33b8bdd19ae040c33b867519b6501431487ae8cef040c33887a10cee06ac5e984d7170519de08186710356211c33f867728fe337a33fc67f020619d43458697290231aa34bc55b0f421a5c34293c88d2f50bc666468b820619d43388bff0cfe040c3388c0d07ba10041028c2d101a05ec39c8f9f02be200a33fc10305f219c433cc6cd173119de3388847185119d633887310836101c1d0854b1a260edc18789d68ce321d494c80ed0a96154c0cb81910f1236cc6f9801a85b30c0c16c460f9d26297a16cc2f91225040e30782d9020643345ee410385b2040c4af460f955e0b6608182d90c1e191682692ec8c3f138c4a4460f800624c4001906e8b8b0bdc5d545bd8006317a256c81d03550b66001881d14f5087654d902f1505040e081821d05b2104432242d9843a040c65287e905da309a10ec1030fd206ac99081030fd20b6a081c21d05b2040c1ce82df880e1712081c21d020632944598c2685b312b410e810305b2453c66b8103095a336c16f8cc7190615841fa8685205e44ac91487c085bf040c10e84ad05b216f425642d985be32940d58cdb05b20e0464142d9a1a20eec0cd90d30ac21cd409d90a705b2076216fc1ab194a183c5f282df185d183e66d8c830ad740bc72487fa895b040c557421d8206000c7a2830d253203b42d9817b043a158462c8127023e134404b858f1d56524210eca7d15762a2c55b83071e6a0e0c5254103820606ac990821c85b301c4401421d85b6040e2ad830d01da0b64081856b043a187c09392ed09a24322081c2d9253206440cb80ed061a156c25681030ab640e43c087172736047a16cc0030c1e4a640c881971e8a16cc076830d095a0b62322c6e119490a8614183f1054118a63de902f1905187e8a785638006316a10ec21d029f053c411421d800606ac186929901da16cc0bd812709a208744068c3e843b000c5d98f0518ad040e10e8cab0c3e47cc001856319362f1c9e28c6b0206303230fcf45194d158e0d58f45189508760018c47029e13dc30f8c9b178e08742b1461f8b121e0464d8bc70e2e158a307c401061a4a6407681970322047c345882885b32ac455390ef0b121dfc3de82d91e520be454d45d3800624c22dec5bd219d17160cc81df1a2601c418788068b7b16f42b581ab229e053ca3f882109ee337a2dec56b184e15ac0d5914f029e208c614456b861a4a640768197032212b605d811e87b33e3c30742db94da0b8c52e42d9a5262982165d23f205d08de3bf87810f7a395481782ca842b0a3c10a4221a05e24fa084c28f0c3e03ac05d908d0035000e2af8109062a000c16d410982120c5400181ab04421b849c58ad68443042418a800303562b9418a80030ffa0412084c07905b247f411b822102120f6211bc22102120c5403c82d902c20f84001810507ee0e5c293938f066616340c687811caa0b7c2569133106a18a411b44ad927242dc6b3422184420c54001810507ee0e5c199817b031a20b45dc4221862a01e416c816107c2000c08283f7074e4e3c199858d02f61dfc256909f233e02ac05b8220895b450c48b4109862a01e416c8003020a0e9c370882705c6042216cc55f05b10f6618a8003020a0fdc1cb833302f6063441682df18d50b6618a800305b20b6e171810485b30c54001810507ee0b6416d882d02f60cca16dc2d922420c2403c83a707b241442e283fd07b20c243bf87812026219c53142d982120c540018105072e1b841fb8333031a0bb45da4109862a000c1cb810507ee04243fe8bc0830b137454f40698d9e457477a400380f2341c16c806900f2000c16d8161106a061417c855f29e22b6a16dc2d900d20b6c23ec2f90606237216dc2d900d201e4001855f04620e9c0b083e105b6399437093f71f8a15342a58671200a07848e38f6b0c223a1c317847d28560a942c7447d91ba2b5457284e328310b6e56b8e9311c908de23e823705b631ca23ec079193e12b465642db87e6042211bcd8b0e1e40e4636406980f2000c11b806904620b6c17c807902c220d423e807902c220d42b59225176d15ae03c8e650ab22fea23ed22517ad)) (q (ReplayFast.packedGroup 6 0x5ec09d831b012e0dfca2584ed0dc6010a002c0031752135c8a693970efe1e047288717000a38fa1bcc31d067a4c6417c83790692158426e8cff0b1d0de62258bd086d713745e8415189f63baa021cd911f96048a002c04300064e9441c8e41272600840958151010600121acc02715b90cf619e8ca5067a2a4c0018351a642311a1a4c00317550a661e4830705310cfe1c08528867b4c6419e82f926422f7219ec00329590c7601383ae86270d4419e42db804e28d20e3c717258a5242081d2ed194903c61d08379080a470c00d40d19ac60c84717408da00600f2013c1c70dc2009c5a881c7020602340b18fb5216a00d4189408d811a009c367858709e20b6c078810301de21840e380d11f6a00bc189c521061b1ab4451918881a30234013862b01a20444a6a42df8dde326a16dcfaf038d0a8653c892d21ae2e9a046c1c70dc2040c01381c70b0a103c1508f9d01190a8685a820523bd08ee9058eba811b08ec0e3808d00060f940138729081e0dac8ed423b838e023422c800307ca009c0e3840f0b0a040c2c387290aea065c0c8836b04761a3c1e08555051a218468f84390a421abc9539335098a00a49b0408d804e071c08180030b0e0a848c483e5081e3dc47c7808d05b612d499e91dd06250b6e0cc92e4811b0f048d8808d26690a860e391890206228c0b78fb4847715d42ab8497082d071e01381c705b6040c0e3802704e6160c0cd8641054208ec16f830d09b252ec17b8bd2861b157c33e86a1276a44ac1fa8c6a85bf0a8408181c7004e09cc2af80031d9e160c0cd86410cfa08ec86883e70da21f0472a93cf0d8d0b6e8a782728477009c15081c704e6040c7b9888f05b608ec53142db804e0a847b98f0519990a8608181c7004e09cc2ba8583033613ec29c86411c9e1254298428382c615dc7af851d0ce6130a11dc5610006245c5ed8bb32442163a107d2bd1ea249ea0e3c1030b0e071c8a886e6838f071c01386cf0b0e13c400191210abe0ea4315820f0b1e368c6e08781224e1fda107c1c70abe009c367800311aa163c84d87811caa50a49918a5a838f040c3f79121038e1cc42a98551073a08ec86a41c7841e15840e381030aea009c2c3893f0b6a1e042fd8e55160e025c88582458aaa51e211dc199020615d40138587048a077c1508f4d00924cd487686270b560a0a107d1210752040c0e380270006161c122820f1512066439890d50542154c7a693350c262ad42af823a85073bbc7bd423b94ba0f343638baf0f5d083e0d58a7503320a82103c4e3126104be27e812f1d75071e0e385610692009c08180030b0e44841d4824505b6081c331849f1bf61ae42158f191d52397a103c1c705b606ac01391210802040c1d48561040e08340ed855102764f842168ef5041d081e16d81ab004e44842008fad0b0e040c1d48245038e158429381971a3e081c216915d0276073c86c84d1041f0b7c9e64207879e15842ba80030b0e13cc77a823b1b220b7c10782070116131c18e8dc4841f083c2a8845527c204ec21b81eb012e0a0a16fc56121910b6e2c38103004e44841d4824508020d241508197032221ec53b41c7838e0b6a141d3350d4e1efa0e3c103004e0d24293858722420ea412282a1038e0a0a150c7eb02ae076a0e3c40b032e0644891887b041e15440e342838b0e040c0139121075209141a481df0322347c43d828d0eb50916004800702ce10e47b38ebd09e600a47ca41c7a55201ea0b7c16708721482013c0270e523ebc0728d1f00e21fa4081881300061ca40c8840f0b0a49648ee8faf0dc23af41f283d924c1009e0b781c7004e040c16e823518fa323c12282a082df05bc12281c7004e08d41418c7b054306ac1e8937117fd0a0e5e087dd190105be0e380270206204c11a8a8f02de229c3d741c782060b7401381c7048a06ac4098ab105060f441508bd726e22e72150c3f503560f4418382a121261ebc3de87d50da50a862118c2285072fb466a82a1186d09162c392510dcd071e0e381ab07a2157c122902f0f82395436383f5060e18640d583d1004e39541d9833f05062f4a122c1c717c60b8c61641c7848a071a11ac5b304690b7627d940b0959091616e8307205e1f0c3a187c10e2e1a141fa8103004e21d494c80ed0ce20c342a9817b032e09141ac837f070649440f08ebd02760a3404a809716e229142ae83cf03d50b7600181ab24a22eac17c8c46846b0e8416f41c797c6494417c8caa804f08d408182dd004e071c66f83f90faa1b4c3e0942917bd08d608181c7004e0b7461441c7895a139c2964027838e009c0818003046a3afa013c1030f42000c16e823503560f441f881c70b7a157c81787c11caa4bf472f86c70cc6184c7eb802717a116f6293855f25f21f043e28e550ea21b1c36286130cc63f5c0c28588838f040c3d0800305ba08d40d583d107e229b465a855f0f82395472f86c70cc6184c7eb861b038e2e521f8c003020608d464481030b7a0b740d58be307e20c1c1e887b085330e0414c45bd82060b7461642358aea1cc486a841b0332154c072921d20d608d400d886100e24cea296d0d121a60eec2f944ad89f614b216ec87525320a3c2a881970322105a081c103095a174c2de82dd0dc21b3c33a8ca51e0a0c0c489467592b22f5417b8c9c8ba7040c256840f0b0a496439481911f5e) (ReplayFast.packedGroup 6 0x184c7ea80c112310a8e2af8a33147a28ac06090811faa41743e041d7854629b20c2c005025e0ca453d8a89000a04bc15180990dc20ea451a81d7065203ec13b818500ee077c84c8f911a9506160c282770abe122c920824489170ba452042a3800a520c097c005054644ec723812f188e059e4418c9a825f0a8c00280bd204615647238e6902ce161c89b84d7272e035c0974325a44a31420b3c2a3000a02f41f181f1027639a42df8545064a0bb40028ec302cd0a8e54982a3093e157c24583c5000a131487793970b1e035c17f878b0eb243c43fd837f043e220c54344c5800a0fb406084c509a2061403b94472861131600283c5272e163c06b82ff0f161d6487887fb06fe087c521449f891600146018a34854748941518a7a89270f2c2af84c5275a446a151c2a3064b0bb413b42a3800a44840d48a4682cf2bc4844866b10461ed4579873f1eea0c94573412f823e210c092403d82ce10e40b7803d047604bc151448b85da29b2165c685059511361cc84ce88471594847441f9cd2474a15bc5bf056d106689c852887a70ea4405439787ba17b21b5cb4f052d0d6e9d8829686b30f7479041d78a4e075a1a4c3dd105d0ca61ed8fc285b7157c14b4027852a009a00fc1bd003d07a618a81e8848b0c541cb4137826e197a0f3c0b525b9041618a810482af06f41ad4041893a0102000c1bd0001050607f832882571584a2b40e389d2106204ccc0303550016013800501324544095800301c645343c0871710da49944418a52825717ec1ac812b00ee0014013800301c60504a208e51258605ec29640e3804e038c5e9414191062eca095c0e30b0e1b8c9fe40e3813204ac07185610b0e1dec3c08e550e2e15d41eb91250d8e2c1c04b8244825700141d4809901c6009c225856100060d24095878106d6163a095c5750e2e3954583812b24f5038e01380050132454452e402781c60264013814127e2053626891770d9d050607183d30ac200141d48027101604ec38f81e6804f038c866802682573d449b54027804e254c9f840278bf603fc013800301c615841e982f5268a2d7c0958b7a81c7001404c915105ea292206dc11b2471009e04c802701c6036c0a090cd0846513c9f84141800a02648a882da81c7036c002809922a2009c9a285f311cd036e0028099004e000c1d485f1091601dc7b3880b03be055c06d85bd19f21a247ad40dba0a6107c093409ba2fe396c00d409981322a045ee409981322a042ad80031222138c24f40999502026404d8349000a0ea41ee8f21212a036c1e893711731036ea3f8b9681372a0400286e117c50266540835901324c8452e40998006294c71b83d727f220e42ad800501c62424271858f22361e0430a87171caa44940f38aa9013602640a0850b1f820534960849301b61bca071c0031072001407f80e3029b1b845d940e3889a38dc1eb855b0bfa420457c92c1258605040a680e322490d6654083588bf71b8400245f3a19a28c22f8c2331f9607822eccc1703c104ae30d94050bfa0f540959206819f033c2c645d39eea47447c380770e0116f61718ac28a5b0ea40ef431d87ba0a0e1d48f20800b0a0c0028bc6850750bc141431387f6430a141c0050626326a002c2f9063a00141e5831317a60d248a6878b0eb243c41c68334800b48942de800505f20c4c0018ba90abe0a0c03b852d17aa19ac43f8f75176d0a0e001831305f22ea40028283103a2f522ded2250b79127e2c7849f0f0116f600183cb063a0be4189800517522f5c19f881d176e131c5ea452d82c645542968f85086a02aca4b45b5a6a21eba296c16309f6390c7c281db03b20edc055806b1e610a0e0b184fb05063e12294c16322aa3e1401a80ab29be525c7bc44fd903a23b2263c3a1199d0c4e26383131a31131e1818313124513162af8a50893f39545d5908917b9105e1f791068627001489c8837000a19641dc883502a64d3405f91390af2009c18983ed0abe105c06b9053272a1344135812900d641f407e44178f7e105a22cc6bf1b290c4e0138005106a054c9a680bf06260a3c8298417803601ac08f439d95e2422413b42df8bb22bba0d6ccb12642313a046c561272a163c1fb87810e2e12b2002c4590ac2105c00282e505bd001620b81ad093e0e7420b84590ac2001406b8003188e4c8465284c3272a4fc41f983f7176a02345c944c389a245dc9be408d81ce03ac90e8861011912b613b92ed181d127e1ce841708b2158400280d70006311c990849f09a24df48bb8ca4893f4fc49ca83fb179d0e7620b839c88b3105c54944238fba23a220bd319000a0c7406b83ed04021c8c728875305f2000ca498baa87e3064c83543b39606420413b433da1122a2a16fc58f0f021c5c16f429987d20a62002c00507660fc419e8bc687e32a4c1d9c0050606248a19ed0cd1291001619e8005082e0eca19ec005178e001419e83f10765028e2b0858d0ffa028a20bcbc71bb2326a1f8c44b268a324a095c021027e0f943d7408d851e1a6c0788071087202340b740a38efe394496187810e2e15841e98c95277e028c09583e59ca20fec10b85f087b30e840ce81dc87670014549439d804e2c521bcc2f90cf1010e34d80f0800b0c7419e8507037a0de498c856105f200141e485610006161c30e877f0f021e2c72887170eb238fc720939321e2))) (q (q (ReplayFast.packedGroup 6 0x284206ac03d0002265c01e80790002277c14181a910ea152c81187e9007a00041ad82db254a03542c78237083a05da0d4c03d0002020c141801d22421614394840f24b207f40d48b4a850700f403c80010506276c4ba89dd07924fe2141c03d000208bc129c88313ed08be01e8001110621a20fec883139907964bd8973008e26120e3c6ed143105de000835b038e00041ad817683af00f44cb41a990aa0adc09681a90311071e0008b83141506a63c4885507c63c347dc831083131614629417797063c144df412f807a3084070c025121d02364f4902f140d021e00e84aa810707a40d5898c807b0014097802107b60ea420a83bb077a0f9c01e80c1055a0acc0418087261a0234268812501ae080482b8722811b001401083db0dc20a0c1d48415077a00f406082ad0566021c98681050652463c097808307ce15849ca80fb1bf9021e0978083000a00841ed83a9082a0ef401e80c105660f9c2b084bf0252035c8034083800a00841ed83a9082a0ef401e80c10566184c1f386e10506419c097910b0f5e1ef416f86d31665019e0ed81df00d6218201ec00500420f6c1d4841507ce04bc2b0803d00ce01dc1e981df027605ec0ff87231ca21c5c3bf81e50a16163a033c03d004200141ed83a9082a0f9c2c38283065204bc2b084ed0dc6163c9ca81d70f02035c0e38276807b001401086e107b60a0c07d9067075204bc2b082df00ce01dc1e9849f0276163c01e878080cf161c26984ed1b8500f672a871707ae442c0f58613012e3f52010c083000a0234010812f007a0384060806700ee139c09180d7010e06a41a88ca4810f32ac71b92c080cf001404680e1051e020c010803d025e158401380ff26fa163c3c087171caa019c0d491ef1d22397c7fc83b7054e198c9b5916d03fa021c0bb82a2810f15842c787811caa397c38b850107ae1dfc4398c4918da0c641f9889903121d249ca80871fe507f61d0869b01e21984117886480cf15842c7878100ce480c0d64067850e15842c7806727b21e02070c12f0ac20084172858f0f0239540418005011a3a441ef940f2985020e002808301c203042de40e1800a0234010812f0ac20b942c787810e2e395474891ef0a02397c1ef8528810700140468021025e158404185590f0207f2046c08d004200f4097856101fe16341eb877f0f021c5c25683f7042e1e4a046c005011a03042de803d011a15d4010812f0ac2094c65584350efe03841428630886b0084097856103f90a1634d83a10aea1e0438b8e55160e397c2a8936b0cc6314c21b87770d81094e2c3920883fb130c2c740e18f024704653408d804207f4172812f07ae008401e8561004e03fc2c7808d0efe1e047288717095a0fdc06f80e103fe085c7f941fd84a6008414282e5025e01dc010803d0ac200142c7877f0f02394438b8e550a02449472f813b012e198c9db8521086a32ac0fe8c6b1132459c0bd9339194d07f61f8921b07b205ec00d884903fa035c04a4285804200f4097856107f6122a129c021007a04bc2b080051bd6163c3bf87811ca21db40418c9b192632942148177188e0f7c12284f722ce094c28890df18d5020e0978561004237ac2c787811caa1c5c2c392f51cbe1404331813b0a423b7c2768d910642311a010c03d025e15840029121098a0304010808309a217a4a23840d050e0fb471f820102f6035c2f6908281070ae40978561037a03fc142858e804304bc01082ed0b7e09da010c03d004e04bc89084c5093a0084176808189a245dc879402187da0f242b093970b1e1dfc3c08e510e2e38fc9c98e410042020c87b87050a120202262c4d7000a13142068287025e15842c393970b1e035c3bf87810f16420c72887170eb238fc9c98e411a1205ec04b813b06fe512c27685ed824601ac36492388b7f4c8461344c58b7e1b8c03b82ed025e0fb4268856104ee13142b08651269116fe0978561037a03fc2c782ed0509135e26b85be850b0fb42b084cf050917a61f6812f079215841bf9391217e4eea2dfc2ff16f916f603b84e7085a224c10884c90bd219bc37441918c6632aa04cd3f915d900f6002803d18062c54002803d180604bc0c885bd165a4c8457e83df0e9a3a445848099159116f6002812f18061584225871d0ab21e042c745598aea030438b8e551d2247bc58382a700764daa0c8c12f0792001401e8c0327f22c8a04cc755243d00f6890803d162a0bb4577403d800a02647d787291076103c8ee831501ca03a40c88d1f109a01c409485590b7a00f46529321025d16f626887291a3e1a0c2c384ed0b7a2e0c65245bd90c23af421a882b0d7a14822acc071025213440028099062a04bc2b08559007a16f41f584cf0b1d16f62b0858f0f02133c38b83e925da30022acc4d1000a02642c384ed025e15842c7812f079e1e042ac8e552646455a2acc12f0f021e2c38b87591c82104c09d837f1015134e59184d3163d14a697091708a17025c31444cf879e1e048ba878a898b1ebc3dc8e510df608044289490893f134426b812901822c8a245c2e51dfa0afe3198c0c8547213c5aa8c3a80cf158403341d7857e4e520c2c11f056201c411c412f825e00140c2913b0752216c1de9308830b0a8c0c2812f0dc2075c1e8937115690a8e002812f030a0c541d483db20ce1b840eb82a30abe0f4455a863326de) (ReplayFast.packedGroup 6 0x157c294888309c6490463440698a7e14a2032c069010e019440e80990fae391c148409980ca02641c78069010e034410d80c929121b6a064c06501321f2406483ae81a3026440e806501a22cb404c881d00ca01a40438579017e335c34c838f0abe0f141f690f10bee226c3ab817b0c261d4486294850b1d034640e87c901920d8204cc069010e00f437080990b0a21d47238b4b07a502660348087007a0264068821b1429034604c855f00d2021c2bc80bf007a0194097828f20460f1c50a83ed0b021a647928aa10c6e42243d787b91ca21d440ff916f0b1e05ec06b84d1218a14f4091928700e6063a04cc069010e019418a809901a204dc1e383ed05f201a401e8065133e0e3436d4137817e0f8c8a394c702e9034603280d105da0f4a068c43500d1026640e8069010e15e401e80651332408c1a5406980ca0c0c03281370132144445e838f06a200042af8585078a0c5437085870b1a1e043c18e550e261b1436386630c262d44126815b22ba01a47a884f301a2364209bc06501920c0c09b40c98abe0f14000838f0b1a46e406486db0f0204ec1d8873d1caa0c8c3638223266504de0fc80990a22019418a888311760bb4458830d056903367618004813303340328099026e11f2163c2f911b904de002806513a60f141c787c90bee505c1394099819a01941e2831507c6391c8a380010d9e157c2c787811caa1b14331836f05ee0b1c1758311013202c47af858b008604da1b7c6cf0abe163c3c58759078a43c41c6888316f90bde44188e8819b0bdc066835d00c90d8617c8ade86bb0c0c1a8c2f9103a244a17bc27300ca20740fc834b11da0bdc56f434b800a1f2455041f99c8e019440e830329fd01960fc808700ca156410dc6990b0213ec7718537092a125ca01821b10b217bc6ee885680cb07e40438579017e00f418a86e100ca161420787d710ea1ca47d792591c8e20d4341812d1e7e06dc3a2802b006e06243518f710a0a47fc873863d05360d2c25e8bc280cb07e42ac86e106a2329c370803d13f20f442af858d0f021e0c72a87130d8a198ca0280870dc22b5c5a28391262a2cec09d806522ba2f0a1a8c6e1194e1b840fc8087017e0f441f180d50abe16343c08e550d8e184c7408b1506c230320fcc1f90b0a0d7434c8d1b003a0d447719339092e3e044438f4286bb156437081f90a220c54129836f061a0ad468c415b861a099c062835d02b643fa1aecdbb22ba15542798fe8856b16148dc858b228e056c43d92b1026e0ad41ae93e089631b844a4436f8dc2346437081f904e6144412985590b0e46e4064813b1292138c2af83d10b1e446c3c087830c26395438993350d8a12543318267086e12c41b791890c7a17942f786c106fe27e4718852b1c3d156637094a28a23103c2c28315000a492432e41f98dc207e4288825283f31b841a88577062a00140b191d907c6157c8a381f90a524cb4058853f0b1e162c3c08e55008604dc7af83d123c1094e00082528a7f220c589938f181514a6441894686a31b841a885119c8e3462284c6e10a12137a285ce47000914262af881d162e4e3c60744df903a252a1a8c6e1062a157c1a887811caa220ca6144d79c8e0002269c0d722dd08ee5348c090ac24f34a48842d0276025c11d44c595122ac42c09330893f0c0c46242118422125c24f44bf800a262200ec01d019a0012256c005136e43344bc44ab8bc6252a24fd2ab085a50cc03994a710b1122e452942728e510d6723808687a700144e743cda12a021a1e3c005132d0d6e8f38fb4864f35741934351a65a1622198c71729210c9e26f8588862315dc646426784ce4cd215bc913044a2402141c3cf062a088c9708ef905050a9e7ac823303e50a8e6c9883d1ab10a161e6822507220c9a141d2df2799092e229900f00aa0822105cd1f041508de7308453045f015408f41fd83263e6a0e3c38f07d61b6a0bbc03d02ee06ac12589de82ef05dc046803d03531b844fc4177811a1fa401e812f85da273a046c08d010e4254890408d82ee0c5401e81a9029e071c0768875253215442a580d501c23d4c097808d137a07f44f6408d8abe021c01e8a1d138a4d1404641fda4a65012046d1012552198c4dc853f011904be0708087007a04bc0f284e7137e4d1450241e581c221d42a9854b25320a3c20d9047034635a41dc80bb087203d475084cc838f05dc1e8855f010e00f44fc8a19139e2e843e08e55280a1b1c4de861307b6009406082b313da0a0482141a9807a25f20bbc03d12fa28640e3864b025504be076903a824319641da8835017e048206ac03d13f1028e01e89ce810f020c37080d4810700f4043803d00f2000416d80d5010606a41ff80a313ba2794198914d13b21dfc1cf93028147000401e817701aa06a405183dd06b2411c8d7812e814703540418001007a03fc441897b01464c044dd41a9807a01e400081a913ba279402382768353000401e8177007a000404181fd01aa06a40f2822f08ea0f1a117c03d0002011c0fe41a9810600f400082db01fe011c3f3863321460f5490687c10316514c189412f81aa0dfc0418001007a04bc4e282f51d6104be00093ef13460bd44da40d5807a00044fc803d045e01e4000922513b9020e01e8001132e035409780d50dc200f4000835b01060b6c0fe858f0efe1ef484081779106)) (q (ReplayFast.packedGroup 6 0x397a044c027008d010e0018027008604147ec804780422cca021c003004e010c2af907304ee2074578404380422cdc40e8b028033006401080010006009c0218b2b15ee267497382ed147a454458e40439fb2000413b898b15da49141818a2922a22ba200cc0210006009ca5b88950efe1e043de8e55003204148398b32803300841d9801921020e7200cc02111062caa001c027004223c446f8047210223a43e2875100322384001903911da458c3bd88c48033008401388df11e242043e287510f82395402388e9207223b42af83d10032134426e8aff11cd009e0138105095204141fb8315048a000c1ef801f00f2022428381690086362c02390810c661f14906872702f6062c0c392c11f52035c06f916303ce4f4400c84dd029a059c1d181dd22fe1f4481a4167804244820a6c5a1119d037e001807907be168449e404380f20224283810507ee007c001831500421f842af804322c62d6446c4043804225749fc83d7079623648a880428113000c14a8245020a01e404490810c661f043e2920d0e4e1d440bd818b258240e406f87db09263fcc4a5904911ad0226082807900421f844b480890f26142c46c4089804209142ad810507ee0ccc0c689450fc201e44ae92250f26010c8b088d8804f053404f802725d23a4c5cc4027813e138c0b3814d04ee009c24e855f07a2446c30b808882df09dc40e8a6e82cf05340adc02118590536254809e8283008455a409f813e248209bd1d90009027e532808b80422592013c01d004e12a413b8dff0abe0f44139858f0f02395436286c70cd2022c4418088811709dc01088831849009e01382771106247a013c0d10abe00744b080210116009c04f8137125e489c3e9881d210248344ac87c10626062c8a880df1fe6234a09bc04701a300844ae8883126d027e17680428117000401088c3008e22ea021c021129e251c023891a806f0f8c3408e808043010c01b800300f2034401b86e100f2008409b808b207251ac04c93d10b1e134477a88d522ee257a04cc6cf28c1022e09b8043006e01e404c8003081a47ac04586e100424ba4181878b0eb21dfc728814122ce027c462414185fe23e209bc043006e01e404c8003081a47ac04586e100424ba472386cf28c20c0c3c08e550efe3944097916705fe236a097d181127902660218037000601e404c80d1874e2b3c1ad4099808600dc001840d23d601e404586e10042157c06880991629034630f858e8133008431c92e881170f7c1cc8d03089a0c247df925d16fd00de0458037295a0344021808b0132103407684b5050e0b4402b928f01da0d8c17f821e8133034401e80370132022c4ef8afd084a29ea068c0370116032617f830311ed026601b8099010e475c0644099811600dc04c85c512610326a56808a8133391c04580370649022e01b8fb080cb00f44ef4043806e09dc17680370dc2010c01e81e9188d010e37080370356157c58a803704ee4e3c25840378086209406480d1025e0c3404580430abe0be404c80ed000201942c687cb0f023954592861314ba00dc544412f903a019455740d18116010c03281c714d90326064806514690326032808b078a010c1c7881d155e1f24a6b85f702f6131201bc1e7096a03046b48439257a00dc1584099808602641c780d10e5205ec0648561059103260328587008603447d780c901de0004394817b01320e3c097830d0f961c2c2d787810f061a6c0c48d691f7a395438986370392072c09b88c90276018417c915d14b104de21c80c70c42099a097c38f037a0c5458787830e26072418189328193019402180d10b0a103c04c80011f5a477c000858701924cd463786130b221e0472a8b248193207406440d1808620940218001025e02640de8065062a03441398f25026e15d427d93391146440209bc0d125d20d72097c043104a010c04c80650dc203449748b5081a31f2424f4099808620940454043826e02643f480428133034404c812e826f03441818099117903460d480998086034404c412387d2133a068c13723ba03442b086e100420f142c3881d11060c0c0a0830d0246446c2c786130f02133c38b83e9279a52449a0893c82831dec9c184ce826f1b8401092808247053477a40d18dc20084032830311a9032618188d681331b8404583d10abe528c010858702ce15d4261911b01a2163a045c6e100ca2a4a034d4b511d5010e021803d132e157c021806901164c8467f858f09ba021c01e8a130896280a045c03d00ca25f2021c06900ca010c9e3822b0abe163c3c58759078a0c5467f896f21e1010e2af83c500ca026406482a50b1e1e043c58e550eb21b1436387fb0cc6184c1818005103a161c17b88ed11c605bc045804281930c0c064806511a9026609183030131048e18188d5019333fc3bd409985da237a034c6e100d203549748005136e3a4c45b40698dc203543708b150dc2019404c806907a2157c37085591292138c2c7911b0efe1e043098e5122ce27e41e8855f1caa1b1433187170aea01943708587000a05bc045804301922a0a045c1e701164bba068c7810c261c5c064cb0729221554a3340998b0e157c17284f10132163c129888307421e0454891271b4501a637080650a122c542af80690b0e0f444a484e3028212a42c7911b09e61e04309845b0e2e08ea04cc8831626) (q (ReplayFast.packedGroup 6 0xc49580a3010209cc2a1892881a3009c00c801f02d1027e03483030032007c013808b0006102c034802102ae15e40de809907ba391c7d084e31d4e08a404b8f3f0412035c08a805f05f62d0204cc019003e009c623408b8abe009c00c801f00d2022c04c843325d23a4c5d540998032007c01380690042055c7498e4715a5022e01081571d26391c5d94069804e006400f8930804f009c2088166808f0be448b402787a2006440e855f008e059c013802102ae15e4001858d107e1e043c186131caa1c4ca3a86c50cc619a433380690116129c0518041154a11c494e83f5163e44b403092f1033d01062c6877f0f7a39440de804107f64b0496190a12282085c06c817d0bba180c27c408b80d2000c010801902ae059c1e88027107e184ca3a855f0b1a1e0c38980470af24c6c7d08e9302764fcc5a140698006008400c815702ce157c2c687811caa0f4441f861328ea0e7c1e8855f0d8a198c00c83dd003e4db43ef404782ce0f34010801902ae000c1e8883f0c2651d42af858d0f023954a0289108087135c00c40278086009c00c802102ae391c0ba4027879a022a00cc047004e026400c404780d2011c0138079003203fc97484e3013e27642af83f52529027e00c80ff25d2011c01384e31c8e0b6c2c7877f0f7a40bc44189ea80d30064013806901333a4c4de408187ba51ba034ce4700320c0c034802705b6006407f836b183901a6013801901fe0dac16d804700f2000c03489db073e44bc12b898c80d3000c143802705b6011c00c80ff06d6163c3bf840504a60e7c993825711062652023c105004f006401383030a16000c00292490102138c023806881031574a5b9151162501a60908003000a4924010858f0efe1ef4a4193bc808f000c002924922c22c52013c50b0032157c0138005000600842c384e3225e1b9a013c3030042009c8b08caa804f04840028003290600846518c7309b2490200cc003003200f40138069132e005c50a4027808e00640438579007a01e41e6800302ee01a44c689910ad6009c4c782f9091612fa034c0470926035400c4047829a006645e8003000a048492494830032011c04083ef01322384723874d0abe238c34280692255026609080470006001492494830032124c040c92b11ca1d346c58938808f000c0029483003204849248021126e23c4723874d0abe25140c68f73113100660018005249200641e28315008e02042af83e302c60a1c78a8e550d8e1b14309866328a20aba040c4fd024215ac1f783c5000620744a083a11cda0e344804019808e000c00292490242137c00c88e4808f0c54010881d12d204dc0684003804202640ab8047000606ac04f856121c61c5c3c090390b1e0204613409f82de059c1e68003014609cc0d5809902b64c6c01081571c8e011c04f887d08ea059a04fc167079a027a04cc0470132273c090c005007a4ba204cc047139e06240018167080205dc0d585870242053c04f84e3075202647d6816f0ac2163c3c087171caa524404b905f2669026627180030356161c27880991b461dfc3c087bd224e203a0a7c0030312011c0a781aa8243011c00181ab0042161c5398121124e1fc42b0858f0f021c5ca4884c1012e30947d693350c26478a0c4c167008e273ca40800282df011c536414f82de053c613415b808e056a090c047000606ac0108c33029e29ca023ca65008d037e64e9245152903363d181208147453c1cb4047800606ac02380df019a000c0d5855f0042011c0ab857901463e8409d858d0f061c4c9f98b8a82eb3a4c5f140cd800606ac02380cd01bf00844128ab4819b00840238157014642544b240a38abe011c00181ab0086128415e4089903a008466d4047820a000c02393d70009011e00181ab008e010c1f58303007a008446c84cf0ef5020e01080830abe334c2cd86ff1575011e02380cd0209011e00181ab0042011c285881d1439011e00181ab004220744418cd28007000c01e8089008e09dc4c580df104a28a2023c089000600f40f48afd01be028c02383f90112008416f86d30f820a7c51a40df8112000c01e81e915fa028c02380890006008406f83cd1629037e1e2838f05be484a051c0030112075a023c0470113000c0c482770abe0f4405181870112062453640898006062404481c701be09dc0438021079a072c0ee817503f20f14621838f0eae484c3a880210b6e1c1a0fcc3cd181907761e68277004230441e2838f0faa484a0e5c2770f92303206fcd5f14da0fec1e6827701be30320e3c1890146000a0d4c3d7030d062653280898abe000c01e81e901120f5c0a68169030f051406740898042022455a41698042317a06fc3c5298103561e680d48113000c1e6803d03d2008406f80890086053462f8003010e008462187570ea205a40ba85b7197905d605f84e7042105a60108cde8113000c01e81e9004202240a68c5f0042310c3ab87512072336a0a6c03d020b008450c40df8042022462f803d00421f2450c4089879a010e0108caa804f266440e898c8033362c1f1831102c624e41d083f10d020f64026870b149e1dfa001c0190006138c013808900863f6413b898b104a28a42c887830e263a4c56891b902764fcc56140438112010c00c800309c6009c2c381370abe41cc2c7827714521e048f187171caa184c9e6949128fa) (ReplayFast.packedGroup 6 0x9c00b803d2172021c0108543107e184c30d8061175a07945d1403d807a05dc4f04027803a007c02080268033000457e8019003a007c1eb8561000a03fc00182b90bfa2be40a1813d224a0f943bf858c808304ac325815c80330004032800580d2010402192710abe0014000801909c6456c2c791e317521e043c286130e2e39543b18501224a397c09d80970cc64af4213842d0542018c5a040698082022c0b34043800224c2002c0410abe000400c858d0f021c5c28080430116001449990cd175a4fa44d940438002081ca4e8041003a0004095892a8083000400c88cd06022902013c001188d007e00c800114f500760108c5f0003000c0008041004e007400f8561079e16343bf87810e2e438c021806907ea0c1c77d87490c5e0a0407a809880d300f4010898f011a005c4f840438ac216343c0871725da438c72a8087007a00840419127011a16a44fd82c513f9007e00e80270082000404380190006007c02180810a86022400b806881130064558402780820004013855f01fe027404480ff013a0fec01e8019000625dc2af858d1df6430c1e8877f111a18bc06b835312f20a04818409d80060ae42b083cf019e16340a5813f0efe1e041f28330811300649ee8a88804f01040008087007a006401080890ac20f3c32280cf0b1a05143c08a1d004e15d48e08a20811300844c287ed151d01060008087007a03fc00182b9004200740208561079e16343bf87810e2e438ca4893cd25da052c09f83e501120264046801703ca286a04cc087000620fc3098061078d022600182b901fe15841e7877f0f021c5ca4893cd029604fc1f290e3007a0084041808d283e3c5c4fe40839e2e2642020c003080a000401e8019003e01041cf808301da0824070907f1ea60a8a041c0870032000c034c55f07a220fc2c686130f023954483806181823a8a021c03d0032000c010896d011a005c4c040418006007c00e839f26a21dfc385401f8002007401e8068803b000400e8561003e06a404385750ac200f4010802717962882013c561007a000c010877b02ee1e044ce87171caa33fca48910b1ce2280404b86131d46271200fc01d079e15840008187007a00843228a1c8003000400f8099008601042b0858d0efe1e043de871721c60184045808304e649dc0134083804240bc67b90d7116901862b0858d0f021c5c871878b0eb21dfc3de80190042022489385a9095a330c97440418086000400f80990a0e00642af83d1107e16343c087830e2e395438986c50cc619a4333808325d209cc01384fb253a15d472b91010276027c04e804127e6290c1fa8385225a073433e806126a62c7a04fc01912f9020e00f80430abe16343bf87bd00323ca2040c0191511010e000801f0132010c040808b0105020604c80190042261454788d9070a0f44040855f0042055c00c858d03061e043c183271caa1c4c55186c522f20722021c001003e02640218021104a1dec4fa81231401010e00c83d10042261454d838f0abe010a04cc0990ac21dec3c08717279a39548938e6b1cbe198c18c82831b2502660908003000a0a1c00c8099013e0ffc1ed855f0b1a1dfc3de9327205e419c516409f8132048400c80210abe16343bf87bd205e16bc10e40998242001400c800300422a3c2af858d0efe1e2c3de87590ff6520c10e401f800200640b3801f013215841e7839f0b1a1e0438b8e5521c652449e680970276022c41f8e5f0f66184c331809f219a083c4dd409f9caa1c5c871917c8117022c00140998042059c00f800107a202642af858d0f02395404e809f02ae0e7c36286630f061c4c051934f0722017c9f9813b0642457403f8d0a814700647498a3e813f00649ac409d8032232204cc39f1f2e000a040d2e91d26298a00fc01f02cd01a6034855f0101022645b87fb1169020e0108825118643344e2401d80320502000c0030abe0004044858d0efe1e043c587bd0e2e1d6400e83cf0106438ca4892ed205e025c4f78005107e449c30980131d4631b200ec0190abe02242c687811caa1dfc3de8001067a40bc00e40018032157c00180890b1a1e043c587170eb200041e790e329224f349768097013224cc41f9127013a184c00989bf1d46261a04cc55f01121634000801f1e2e157c2c687810e2e040c000c01900020076974881d0c1e235a000c0190abe022400e80810b1a1dfc7288001000620744bf8a9511ae1c0c1e8883f146e184c3078405050e0f6c75183c1018e02d4187887b23d2006a00ec55f01320f1420b838d00390266002801900062074a0e8a9481170f6ca31877a81074ba409080190ac216343c0871721c64f349768933219a26fa040c3c50032105c1c7896e80d3006454940438032008440f8a8e80030064553858d008600041e283ef082e0e34267801d80322074525400180060064553801d04e616343c0871700860004002877f0f7a40bc72a8069003e0f6c748833c8003000400c881d12fe22fc9228a0a80d30064255881d01bd010e00c881d0105009e000801902424ba4155401f8006507400240198032007c0138043295a01a41e6809880d301a4181809f01a2035404580270032007c04092e904e6028c7498ba48103027c06880d50116009c00c801f0042055c00185430132391c0408ba305e62d6a06ac08b004e006400f802102ae))))) (q (q (q (ReplayFast.packedGroup 6 0xed4963803500790146067801f0dbe0144181809080a3033c36f801f01b1010e00f8ec300a2010a048c11305fe2412028c0d50606044c1104043819e15cc1f181f502763b0c00f86df00a232aa00cc0cf003e1b7c293801900861da4081947701360244050813b06064f3c06540a181421e42065c0cb0702108c16c40cb8a262502048c62b01961ebc3de902f05fa02447f5410382c642d4050d2c70141026e067804300321b7c5f8809a81431e440ed93af0375026e64c8cb1129e2f3c65184e107a210a405088308087033c2b980050032287c00f86df0086036408283ef020601bc04d862f022a0b5404482d2822b09543f985ad0b4617d440b4103800a07840ef815f02a6040c1f78527013606ec317833a820b033c00c8104820721ec94f40d99956035606a8bf28087390c85a8f67076a4b1c01ecf3b251d0066067801f0dbe15cc002887707c6178476181f50276010c01e804d009200648758051013618bc16a409b8da60c0c08940518606026a00cc0cf1d8a025c761800510ee007c36f8cab00320f4406587af0f7a40bc17e809109b620c201ec0cf1d86010c76280970bc2001443b801f0dbe077c02890eb02f60cec317803d0da61f043e18e550e864c5c181812e807b00f4081405183be033c2f08051000a0a1c00f929706760f9c31780d882070f14181895512ba50b44b440d9819e3b0c36f8cab0da603563e08e5501974c8ca614043819e1b7c9af85e100de077c02c800507c637bc021409b928a39142118968803324e447d801911c9010e14382af26860cea00fc005019e035400f90b50742058c0ed817b008615cc7618a1f080a4114964862f241a378200fc0cf074241142b980050a4e007c9a6809b01963c748fa81e103be06748ac8775022a41ea065c3a10dbe037c06581030772404204dc0cf003e391c06a83a1000a101482284e501b20a3405987bf0f22404406b83b701360c0c163811312be51ec80a41138f82395484482ff1201026e4a48111039e0ddc33e90411629007e06783a1208a1b7c2b98005003e13bc04d862b143e0a9c06593691e7647d408880d1a79e04aa065c3a1080a037c16882d71d2e3a54814867b0d820dc40ed81df02be01ea04dc01f019e0e84002840507c617840ce80d0803f035406783a1000a101482286df0ae6149c0908a1f003e1e44808815f02a60edc1e1809b24ba0a9c09180d70eea0b8406581370222073c1bb867d06062c548a081130f8104de20285930aae196c1bb817b06062c54101872302273954a61908921262f22065c3a124ba41143ba809b0c5610149e780cb026e165c2a8813d027e044c2ff86c10cfa422c3e08e5521121b1c2b4895882270e842028865088a044c24482cd039e0dca09fc695288904f635c85e6826f164c2ab865b06ee4034095c25b11fd048e202809505a20b5c30687d8803f033c2b980050742048450f80d5080a411436f8527258e3c9c15392c9110a18bc74b8e950cf6048c181801f07a22c549b785692295007e00f90890f5e1ef485086191625048e002840505a218ac9e780cb07de1b4c3e08e55024607b41b4836d1af6422415b41239ab6364c190831b1c25032e06588fa82431784762935f0162004404d41158b26523c32b865b1f12141206ac0cf01aa041636f8047808e0c0c6554103a69a225c03d815303c1037e20282471efe497206cd34d1d8e026c2a8815303f9011e023894e81ab0e84002840507c61784762935f016200440ce809b01a33dbc0ef40cf800a0c7404f40c780022db45c78b69170102d600083e9000a46043d782f91ca21ef43a08915205e0a1c924896b11de10340c680a3a6f24bdc1ab409f804202661818040800b001404c90af17ee0264372809f0132001417590af188d027e04c90af000a24c204ed2530d890266000800500d246d4020408d800246d2034c00118b9007e30d861917a90016002801f00d2084c5a8408b9cf60834044c3b5234501a600f8005062a01a2002c001000a30aa043c00119b1020e0008be0800b0bb4000801f01021b9c8a880050106009c81787c11caa4d52041c001192251fc645400587520664002408180021b8465440798002321a034cf990afe0f8c2f08ec51d864d7c05880690022065c105917f297e01540ef86bf0f4d01a672384ee80cb0004598404382c61e441d08042803f007c181892105da007a021c3f1113e076a00fc0430dca303402186e5003e010c1e886df163a49fc9b88b12803f010c372801f00861b7c67d8caa80c7186c30c8bc4803f010c00f86e51235007e02186e500860f4400f937124fe251a021c00100862c6c57a91510dc22cd4a3f8b3c808700040218c1322a21b846188c3921121ebc3de902f22c23012021c0010086454465440438002018c06e806500421b8402190890f5e39443de937922c2420464840658002018c06e83d100421b84723806521121ebc728937922c232449b88c7e80cb0004672937119a1018e00083d1129a24948a886e112ce25ac335856520664202030c0011855010e00082fb17cd01060008962807b25942708cbc804f00046704021800232a200fc6df129d007602b8f1a80330e0c9f740058e62152c89f8ea480070ed41064001800201e4001909d02cd000600180050032009c07080170002158c00f801d07ae000400280190006) (ReplayFast.packedGroup 6 0xa0e0008cca84ef0004671426b80023012133c0011519096e0008c4084a7000463f424d800231e2122c00118e108ee0008c908463000465f422d80022cd2115c0011915088e0008cae844300045f5421d8002337210dc001198108660008cb284230004590420f800228ea105c001165108260008b0c840f0004580420580022c6a0fec00113fd07e60008ca083db000464b41e980022ec20f2c00118a90776000893483af00044f141cd800231820e5c001189907260008c64838f00044f941bb8002288a0d5c001130506a60008bbe833f0004571419d80022f320ccc0011065065e00089ac831700045c6418980022d8a0c3c00116ad05f60008b4c82ef0004566417580022db20b7c00116ed05a60008a9882cf0004555415d800229fa0adc0011571055e0008b8e829f0004526414d80022e020a5c0011181050e0008c128283000450b413f800225aa09ec001187104de0008bee825f000466240438ade50dc4308042825701248d44123850e4cfc74041218d4a486208ac57b1d8d044e2bf8f4921ca4432085d387071624e2084c3b51fa5040e2b9908681e30084067c0010206011c06780f114fe31845808c4125b64152078c0cf008e040c078800107962af451d833f1519028e0c68e510e82028a078c0010206011c06792db000203fc8d580a9000203fc14a8085166102a600091ab01520e0417c8bbe8153000417c8ae3010b15b41e58d09277649a460c87530eaa185430c87170a02052c18c8749010a02a438282ed0dd5033e000804718ba000402380cf05fe2932067c001008e040c1d080f10d3604240828409019e0e348938acd043e1c8c26940cf87420f2c0678064821300040818047020a2acc14a82ed0002475407f8af5186a212c084838d16ad042600083cb0bee34240c587530eaa3fcc7288ee7040104160008c3c820703c402387e901f3000410c40f1808e1b9a06fc001177e1a145f540d580022cf48408af4819f17dc3368b0a8197000455940b580022e22023c6df05f2011a052cc1f205a2c8a023c0d5014a337c5ef80cb01be07ec17680cf18b602d402380f8816b0e0405a8cd68197032c06fc22d205a2cba065c3c905da033c06580f109d2332406f8c8481e30f240fd856f0b2e154c07880c1008e132c8fb905e81e30bb4067810300ee03c2081c56f0b2e15440948127015a03ac75e8861007d03c62b785970aa226a465c94010d72407418b85251f49037e8fb9180819f0fbc3ea8bf90f8e4282064d00f08a639849bd81d8814b029417f8b8a814b03540528235205a34d469c902d0f8239548c09136814b037c0528d8b008e2eac5a4838d1b4a0e845dc404785da15c427485970aa60304064943725c2184c06780f1050e0424156826b046e002c00883b520ee48c406582550bd6011a078c3ef01b20e3460c40cf818250dc27485710b2e154c0648bf7021209ac0059077019630fa052c0cf15ba52b417680ff16920e340528bd2819f033c06fc2ff1591033e6c580cf01e2037c07cc0f92642331a07cc2ed01fe02941c68b6b1db21c549768b8481e3362c06f80cb05fe2daa06fc2ed01fe03641c680a5226d03661768b52819f0bfc5b040cb874210141f892310196091c00480ce81ab0bfc52440cf80e23af2065c28720a6037c4268123003503262b89424816b159c9cf40b1800a09cc869819b21a23d1499e83b50cee404201bc037263d028600091908113001413990d30112434204ec16323e242d48aa8523269a076438480b3292d026e25d8ffc8123353c0488e2908d63862048c46f274501460008cba806f006437280010032520c002827306ca0ea4a5286e1065a391c1f1885b077a014427a801f01621a04a4b935701f600dc29686b3009e50046a58c1a80a30ea4a52832d295e014405890611fa9014619683e3294a216c85883bd2951007e8328fd4803300141398e4726be007c002827306aa006201ed35f07c607d40f894cd1fdd006600c86e6806f525c00d90b10a7a077c227818e803300141398019007a4924143935f07c616042068f250caa3c0c29d920f292e00dc217403da6be0f8c35081a101e23fbc05881f68033001413980190d324d7c72386e7003f15cc7b185e1001e0044a5784ee80330014139949b01f20014139935f07c610bca4b853d218a3fbc0fa8019241e013c00282731c8e13bc7b1810b003d00de14383e3000a09cc2068f251e3a3c9c3ba8635059a00dc37a91d10c4a15e42a0401f80022494176894c8033057c0a98622800b001400c909d0032058400283a7003e427c7e28e650a9600f420592b4807b007c00c83a7000a08c40b08527065e076a00fc001003242bc8da8001003205848dc800524920e9c11890af129a23bc4ad8943079615a40c6801f12d60274331905b12060c141c38f34803f000400c90af000a2534118894302c246e44ad83e112a20c1448183870169006606786e5003e0064064401f988e006606786e5003e033c36f8573000a149c00c8205007a058c85a80430d721aec0ed81e10096225ca1984ff201e147425d8047a8020902021c4550a42154425d8596807b033c00c8e47003e1b7c023803d06060014102893f060e0e049ad88ea807b033c36f801f0032391c0238c6b205e52e43e04019803e033c2b9800500321aec0218a1f00a2058c72190b50a42)) (q (ReplayFast.packedGroup 6 0x7ac0538282865f39c43d787bd21020cb63708026864f18cc851920d207e51543e0432588c6349a191c46f11410c861c980b4863b18cc5c543198c32326a18bc54d1fc10c5683b9436862713ec34643119c1a4b447024309a12e3d5c4ed42fd9ff60d142e682fc85f71ad436e41bf9ab234140df8d6e857f33343198c1e83230afc0c88c1485ef200c73d42ef819e2dca16ec54f1d090a8e7f78f62852715c4969908484af0a2405680950932319a125c6bb0a4108fe426911c838b07140ce812785da0a82076c6e7030208d400b9299047e09241bd82350dce03b409384ed023e12ec0c08017253208fc200824b0306095c28d841484af1afc25e423fa53203b420d81a3047e049c12b811e847f106c43a85530a9603b42009047077201f481882d1005200bc74a8e9710f2049426684ec846b018417480b4820b041401041c585c60be40a141818302071437087e905b1057e0af80f0838b06040e2823520ce0ee41ed823e84af02ec276423f88023fd4118c21305420bd40c3421385d20b8c0be41c58dce06060c080a505d207120c1c18300a1078e8c6857f0ae616e40af8803229107163728b7283071b94649818185da02920b0c10f24ad02963728013a05a060c613857f002613a439d401382c20a5c0c086df03c640b42bf81fb042630a4052873b230218643d787bb0f7a1d6469a8407083a3d24536811b1a0a004c0e287e2842740b461641e3a05a30340b0818303c640b414b859913a1078e81690db17fe40b40f18213184e40b49338a6c842740b474e875508e6309a0f1cf65184d060e0b0818303c6084c30282968427084c0c086df0306078c81690db27862ffc1c4927514d9084e0c181e321b640b440d8bff286a2fda0f1d02d1851060e36f818109ee058481689cf185a43a4a10852f17ee2ffca388a6d16ea49d20c0d02d1819058636f902d185a34e40b09045205a2ffc81681810dca30340c18c29108e46945368bf70702508a0c1d02d0dca30348228d3523061f020c0d02d1a7206042b782dd10261b94a1e92f5008e30320c0d02d184d05860fd80a481d3186c04140df8d9610440748a5d07c2037c0b08ddb1a6645a414b82ed0dce40b4a2e8b91173a060c5c88b9d17361a14109416187c21b2c20886e70afe15cc9c2929f113a468a06fc3af01d229741f082ed03c6037c7db82ff06fe06040b08659052e08c45ce8b970e061c848c04231a6a21ebc8c08b46830306041108d8b035106061f090af0cb206d4315829707122ef45db818105ed037e17683e107de1d4c3aa8e510f7a39540ff908b230205ec33e82311fe2037c857865917ae2bec14b42318cb22e5a074c0e903c608c456e82ed07360bfc59f817d26a21c543d78501224a460472f910b0276025c5a386630c260d0c01d84e9099108c65ef82ff1686362c56040e981d2078c1188bdf05da2e44150902f0f821c5c72a91252302442c04b8b970c2650da118d02d05fe05f2074c0e903c608c48168082846342045cc41e385fe0cd2074c39b03c61b2c3e08e5522160bb432882ff0c8e0c0c47980e9205a0c22074c2a101d213a44444213958e422a0fbc1170bb1077691b91b304a906de30c8bd282971acc889413f811a0102099c2db26dd04662d1911881d3186c30c8b9681cb1b0c6c040c78c36199202fc6190c362b6a00ec0c70426010402f8401003a436c109801710b637ec4d780b480bf0f74200801d0b0608340d292592002453c02f880324a9031e00e900104260bbc063805f01ca3e4a063c01d0692084c06382bd0c5603fc2788f411b8103960778060818f03fc00e84010b0608341a4821323da538202fc02b00524fda00ec213018e09cc0028141003a031c13980e500be05ec10980e900f100760638273000a039402f9197003a1004109919b0b0a009a02fc0c704e60014109811900be050208cc0e5042601e2074c685263640bc3e186f91cea021c8b4806880bf031c1398183027e3e7c200801d041a152c7528f3d00a61a1c10980b5047e017c679401d81ca10041ee80e91f2e0a1c08c80c302661fac340887b003904fe0638213008104660fb83110a964962074c257074a03940638273000a084c37080e9028204641808156823304640f482f50311046698d82fb035103a60a582a303ba4c6c09f40e5873e095a063c47501ca031c7cf873901d216e408c40c781ca02ac05b8c63212a084c68f811924f23ebc2a58fa1025a448c0db805704ae1afc1d2907f057a18ac12e818b018e05f208cd095052e039405580b718c6084c07680e902323eec7b5880304ae04cc14985a5088a1b8435f90d901220b6c10d812f049a152411840e588020f740f881f70a9649e410680e5001a057c124431183e207dc7728d2c826710041ee8311041a04cc1e0431188020f742a5872f1f410c260a7920102f90586184909f02c244ec1f08814861f033c1d5430d82de0be40be42fd8072111217bc6191ae50bce6a38d570c96194c71e42eb84721d3a172c1d31e610b860358eee85bf120c0178442800300048ea42db80024c7211fc001047d0b6600091ca85af00048b2429780020a5a164c00116710b1e00092da858b00049a342bd80022f6215cc00124450ade0009194856b00048d542ab8002266a152c00113850a8e0008942854300045cf429f80022bd2148c00113a9) (ReplayFast.packedGroup 6 0xf2034c0e100ca0fb41a480ff068a01cc01e80690d3203ac370815d1e4a02a420982ff03660dfc0cb830d03421b22054c3ed0eaa032c17c81ec807b1b841a4807302ba0d1420680e1007a00840d7807980d20ad4209808500f2071c8db826680f30c1c03c4085855646dc10740798ea608940a0403d8dc200840428073068a01e40a8822d007a056c7d98266807b02141a2807902a200f49908381045502161a4806880f31b841a4807301c203fc0108069056a01e412981670416079414c808480f346043dd874b00f100f607082b501fe0be404280a9007a0822043c1cb048a088ca11816880e70d14792863501c20d2437080730292021c7348104810f069c04391d7299d021e0eb8069010e0be40d44087a86a021a0ebc2f9054906be12d81d6834f08740fe41499e4a18d42c0869908321904a018ed524e501ce1a283490dc2174c0d781fd039605bc03f814904463c9431a9273051a039c34c80eb0b0219040d38072829319ac8448149264a1ed4182873f0b160a140ce41af868a1b8420f80f385fe0c32075c1af01d6091c14140738f12047c0928f4f1f0214dc04a854d00e603cc0f9422d8aca15b40ad403d81c20d241038381060e1a64116842325d604ec01e820e824f0b5c093435585fe05da1a8c2ed00410d2e070813e86931b7c3708210868b1b8416c433f8c322dc206ecac901ba2d4a19ecb4b1361070679b8f62837307840dc829681cb1d840e080e4826304c409a8334825f4b34097433583b204ba049c4b70936024c08f400b8016004403e428f9c22192c704421b851e086a198c84d0c75036617f80d8812302442488050864f135402842cb8ca61924705428f8ca650fa126c2411b82194c6e842418c9e19446df421b939236fa00dc02d009e39842bd821b07be01ec03e90851bea095c00d421b831e168c98242118dce0b9416c4147828a051c5d640ed80fe03b40fe41d7838e0e040eb42038d3e46f207ac48f01ea01420c4c4bd00a301443728189192507b68938084837f51741d58cfc83130bfc5bc412f837e0a5a085c10b11f504861c58c3a80ff01fc1c98391039501fe0b7838f0311016e7838078807f05fc03c4019a0d242bc00c4017825e005c3cb836300ae1eb428780f500a215ec18b8610802f016c097879706c6015c0e99185251a3bb400b86110a9615ec2c18fcd1ed23b247f39187257e168c1d5807f007e48ea03fc20302320bca00bc36300ae04bc8c281d3026a06c400b81d306c6015c09a81b1025e13ec77685a3230a1eb43cb8503230e218c7e4828f0889005e00b807e80b704bc2c083630242016a0c1c93912962344a11892a825f3ab43cb8363047a05ec1bf83270662123c0f6812f04220c9c3cb8331091e060c0f68363047a05ec1bf821b048225543728303193109060c182cb04e5086e0c1893b1f322a149738d3b18e908460f687970662123c1938363048107b63cb8331091e0c9c1b1805702f60dfc9468eb70dbe1b848c4821103da0f2c2fb412f84360934165812e86630d8c0e99407230a06d496b8329a05a0382193c79706c6116c93780f4855f0c0405a401f816a007c1808040803f007c84e8234803f0abc00f83a907b63c841948fff016a34bc6cf42af87523a2c1de83db055a03041578fb91e42007c19480b504a233e200fc3a91d160ef41ed8f21065201ac0388077049e007c060811d064e0abc38c842b01690c9e988930d04723e0c1794325a0ca0422191c56d07aa0c9a172c6df05031084119c02105fe02d20aec23303960f240ae4233878a0f3c0b4422587e61d24140930e8243048434c8f0a837715d40fc41ab90e2063a0a7c06b05c903d668e8323064a348a069ced11db5029e372847501a6089407a867d0356053c0be815707ae15b4053861b0d8e20440bb41ab873e03d480b86b305ce0dc494c901703760e7c07a86b30662089433e823303550cc62f88fdf1b1908ce80b80f503760e7c35982e706e23f7c6c682331ea906ae0d582aa844b1a6c07a42158c3607a20ddc1bb0b660ffc1bf8f9710b603d433e90170d360854196822502ee0bd40cf432d82ae0bd409b4225a2821f048938a5d05ea053a10ac15d040e07a411281c883770dfc7cb83ff10b603d433e90170d360cbc053821503560e440ae81e90392186c19841ab83560a940dd8225902239c210ac20702ee0e441554203842a030400585d681eb0e7c202885b01ea1b9406540f5844a3c841dc903101ae10141db837702f603d47cb8335065a080c3918e551ce21b94041432d8dca0cb219ac6e500c90cc62da910a844b101442d90171e420edc1ed837506ee0b3483f8331051e1b9419a8f53065e0cec11282f503d108961c88d8d1aaa08940a28a5c86770bd41524335a056470c622811e86631b9419843338c3643d2198c0b51e420f6c31582bd202e10141db8375059a41fc198427184e209b413d8dec8663365c1368da884e3383c1388de2865f05f40cb814f25b20622141c40506f9096e1c4838f04b508760e58223286a09120f2c1f903ca0e0412941eb839605a4990822281c3038405382d881db075c1c6819681c34844053c0a7046a038404140a7803a032c07680a700f103b607682e300c103b600b87e9043a4d7401340a79ce21ee437d856d07ae0cbc03090170fd24a642d9806901da068c0a08145042a))) (q (q (ReplayFast.packedGroup 6 0xca404280a9824e099a042c0bd1eb202dc194801d0ae64ca408983ab19fa00a4054808481a30a5c00e8041009203441f18f77037e4e1c04240d18082012400e808a80270074009809f1d8a0124045c0d10115027e009801d013d004e0709069003a0ca400983790e55044e3ce811d1e9639ec3fa81f481a315cc98f82a702261afc06841138226034631580d082270eac1b1862b279e097447f408b8ae615fc04540c58ae615fc062889709664ca409681a50f9e39e2086c7450a2a044a024c049009604349258790809315fc73d820d00920ed492a4267803a008212dce2b1c360584711425384c209b46ef401b831e168c00d863e849b0ed481b424b9a0a36bc0b48db6845b385c69281691c3d08ae3728ca70ae6408c8a9421d8ae6283a10bc1890f4a0822107c2091a1a0cca104ce391c46065c69442038af63e2c308917284031afc04841b78c3606da0fdc61918f507b66948e1b02d2388a0e2c479034f1acc29b419d9f96402c101863e82cf206443081e482bb169421b849a829f0c9c64d413f9ffa206409440f38b2a053c6e340998d423fba034c16700d236c40b08db880d3069c0b68daa8003008407c8001007a0264067874d01e500060108099004200040a0803d04220574065832900fe0d5468487550e2e1f349b981cc800300040a080cb06fe00f4034813f01c20c840a1820504320fdc89887231caa4804738819c80d303b4000c00101c20adc0204001838a032c01e81ed040a000403441ed8ada03e40fe8143039635e410c41c5819604fc01e80e1038a07f40a18219040a4ddc3918e551ce22c140ce41c587ae00042098755160a071201fc0e1007e01920f5c5b1201247ea0b3cdb51b5a059c6df41e38dca05020ebcb4b067a272a0e9ca19035f1b7c0a0408d876a3df201bc08d006d04860d78245070a072a042c08502422d9c1c28b5c82433d5c0904191a7b64e9c593408f811e06420d6ce9922120ac20c8c4b3093504e61fd8191027229ac37289f90f8e42843be8ed90e2a1d4c3d78501063e3eda0c8d06912fa06444ef829707f6030427481ad217a08020d6c7231ca248043a9859e83231b944fc41398d960eb44f683d1052a29ac2b686e513f21fec8fb838110fe1d4c885921322d6199c3348e51042e0d4c30185dd0586080206ecfcf1f56445c75740a1a31e46cc1274095833a06a4110819f20aa2972014ccf9204e3d6a002c3a90142074c0ea8139000a39ec0eb81e323e9001609c8029000a02840e983a1074e064401780950886169c2d186df031e424435580dc812b0e9c1d08029000a02840e981d50d6239840fd809483230754125802903aa1aec71a8b2c827301dc0e980a103d609cc03786bf0d6a379423d81391e5a15c475c8fb9049904e605081d50d7e1aec0e9807703d609cc35a8de508ee14841d08f8b005235646e68daf0d26143456540dd9bca0256139830f163100a635f81d3035a03740f68e6103aa028404a831703ca00a41044095841e06b40f6802f108243e406e8005014207540358029023a20642208edf05620a6c0c885a30ba2155427f8c4502720254777939d1e1e033c5a2420f835a037473081d3041309cc0fdc6b51bc907b60f680dd000a074c0ea84570d7a14841d386b71bca09cc0678cad152e42cc62541ed81ba06b4730818483573c3c59f418583da371a0a7cdaf034e36f206ec3a103a602848488f8b009e0e9c0d681fb029e39bc0c78f8d222206140148e7f1a1e35240d58d4b1e1e037447a41858b4613bc7dc80710236061411c82d51a963c3c14d8b3e83db36dc0b38dae835b001403b81ed04e608240d68ab51b160e8454441ad835a01dc0f682090606083a0d6c07703da09cc0d68d8b074231aa0d6c20900ee07b413981d303aa1ad46f28477074e1aec29081ac841f09cc1bf820b129e0e841d3893927de24aa105c2ff11fd082603b8005014215f40f98209118e0bfc46842099d8e252410482ff11f908261f6837f26c507ce181830116e507b605081d303d715ec8488d4108f60c5a0f2c02f087e06462b7932a829f15ec18b87f9054504e682992048053028427490850af615f42a8806b00e201dc2b8800503a607541d083a70d7e1aec187851f0052045618a8152805302ec08b813907760efc91c80fb03221b52002c0a103a607543c88029029e00140f28273022a4acc848414f83aa15cc0fa83b70f2204740558317029d079605081d50f2200a400c81d3000a4b1c139807b212211ec12f41e383aa074c05081d70afe083420592891cf5075e2bf820d077639ec038811b10060c5c09c41c7877a0ed419240a18752041405080410a8a00841d380cf007a1b9a050c3a9014101462fc8050837711b402841b388d601420d3c46900a1065e233805082e71194028416d88c601420b4c46100a1059e22f805082c31174028415b85960a3a0a9c4e90525044e0b6811282a33ff40b0414987c21bf20a2c15303c5033e20880ce81ff15dc24540cda2720332009c01301c100de07f803681d7171c16f40a5814a038205cc0b91ba502a61c7838916b5021684b8309134902062b987910056398a039ce6127a60242008c01102e500f636f8081007a0262034c085040d00f61a485810dc21a641a28f2500e601a40e58169007a07f40f581451146190427d87e3220218640dd403d8ba6) (ReplayFast.packedGroup 6 0xa8430d813280770f5404140218032032c01482af00820aac0e9856d01660ff4053839f05220f5474582a4803300640a080cb0042011401d86e1003e0ffc84e8f21077202c4028817505ea06a2028c32d005240bc3e087c51caa1c9c738819f00f207a402e93788077008403680210dce10340658029055e010406782c70075011601080cb00520abc020837f07520e9c37380cf081a00ee0e5824502de0864043830700760bd404a403b805208141f982af00820a1c05187af281e442c72f81f90c26198c06087b700764082010c2af008200841d483a701e10086010801f05b1008616c804500221b84050842b033a367a00cc011055e010401e86e702820ea400f8019004242a4022842b1b3e01dc76080511c020984707404582fa0b8c0c34021803200f4373801f0752004484e85f1016a0b9c138811903b9006601e86e70752007c00880290c36067c0d482c500420ffc84e8f21042a0ee4183817d0be20e0c215823d1f1607742fa80190a79008601e86e7003e0a8400f82128023014c01085eb055e010404b805707fa029c1cf8eef239a216c02280110bd647349ef80a903c50116359804480af025c010902707fe21ac3b380210bd6095404f80570fe6014c008832f067602a635f80e4813f00842f58255000e4bcc8138097055e01041ed84211e72175c98580c12209025e029809701da1acc16c86bf004200a4373803d1d5a041404f831106ce06d42c580b2813f086417f818a812f00842f5806d204e473441686e680db0b94373405380da0e8401082af0082025c0548053016e029c073809f00ee202c0ef815502be003204fc09f016f02a49e580208153008403683a101520abc02085eb05c217ac8e681de815301b41d082af008202a4a24809f804201b41d08247080a0abc02080a70bd6180435991c3013d02a603680a9055e01040538077023e366c05940a9804201b40c98247055e010405385eb0c02027e11f810480db00842f5806d0752077203cc029033e06a40c6822080db041435f82af00821b9c01087f30bd601b41438e69081a0b949798255252e001c983803d058e00a41578041016a033c1028245043206344298cf480db00843f985eb23663b32010c0790dc201e404f802126221d9c1ff806d1c6602da036c09f00424c4403c83a5055e01043b383bb01520f7c35c83410d660ffc80b801f1f1a00a4242806d1d9214f416480fb1b96192c6b64079813e00841089310804302a405f8021016602a401280218d7e01e405480211f2e3a2c1268607016d01e63708021815202fc04f82af00821b9c010807705b20a1c20682d1022e06b2010c6e7019600a415c83d705b210341728079004102fe157804107c602f4723901e816f0b6c6e540b183160bd411040a9842602dc082809f20161afc05880a91bc602d42e187110c4e0bd430590ab054102a610982af0082184c32880a91b220bd408d8ced054102c6109809f20160abc02080b10c260a7432880a9054209646f8811b19d902c610980b505ea09641508df707fe170c05840b7816e041437080bf04da02d205fc09f201602fc30987a9015102fe10980cb013e402c0148de90b86046438886270c02182c24290ab1b220a7c09e864b10b902de082809f20160abc0209095057a18ac05b837f06b2084c1298186816f0abc0828041212a18ac15e809f2016084c35f83591bc637dc12c81868167000437340b182321c442249262803b0f5c1c28307003a4dca013d2c3004d02ae01482af02ee06640c3832302ad027e04f80b481530abc02086190c3605343db817c813f26bc6eb408980520222009c1fd0026086204bc2af008244f40d09448811715dc2579427114902261038e67165902160148064806700bc0194029855e00a202ec0d7079e0c1c79a8685205e0d7c3e0823d058239541688e71054101266d281c31add00de2e6923a806700d4094401d844a1c5200cc17b252e0d5c06b87248027088ca1081ca8007027c00180130162000c723801d002615e400c81f504524044059913516a10066001857f0af20ed492c820d0032031479640199e96000c0098e47003a00640778b508033000c00983e10e120ed42bf820d025a043492c8f4b01ee3e6427283b9009215fc92c80d30495004e27480bf0cb203343d0883502520ed4316802b2219000e00e8013006600642bf8573011205143c881f5016e02ac68f80028067004c00e803700530384020401380260d2c00981030dbe05640b58029043a200c17b832901f6015c6a580a48053004c081815928e20f848088297003a0124014803310ee1a040428e7b214a07cc02e8cfd1b32098c47a82ed11f5021643b8049003a456402b81f300ba35146cc82bb11ea098c67e405da70e042a019c013020605ac1f09011003a022a014c013003a3e64024810302d60f84808808b02060cdc195833902d605648b483e1202215fc34094bf1c960bf427786bf091a04ac02c8e7a802700740f98013003a02140148041006623ec02e808b10ee0bb447a408b96a23cec94f405d803a00a4009808500820174061808a8067025c00e826f04f209f405480c30066116469840a984f209bc99483ab10024c1c6c64029810a0174009801d017a0ca405b8f5901524ca41d5802916e60ca400980bd06f102a619480a8810b004c14b80d1017a)) (q (ReplayFast.packedGroup 6 0x12600d8055004e02d4035807708a601442a9800500e2033c35c8049018202bc051891c80931c64033825a8053009c05a801b00aa01442a98029001201dc00e806b08a6001403886b900923e9438c825b00ce053c7164067819e019c05683df1eb9019e19980c705e2037a024c00500d6030405780a300922474067404996e60bd45e34029800a009c0fb80b500d601dc00d805508a601442a980710052002436c8e9500924a3404680871d3e18fc2158067012a02ec221830b05dd021e002802703ee006c36c806b00924a34046807700aa114c06082871dee0612024c01b00a23a5436c80b50012001401381f700aa01dc03880870182087c3a680cf04720122043c01b00a23a5405a802700d601dc02a84530aa601c474f8067243a110c04a4067888201a2024c14f1cf900a671d8e2d02da3892013c029016a049401380e7003601542a58551001241c4067872b181900a605a8125004e039c0358077003601542298071012604fc0148184804f006c0358049016a049407e8c4500ee015400280710156021c049800907e2019c4308097004e1ae463b8b7308560b340ad8e7d04da1eaa055c06b00ee006c2a880ab009202d409280fd188a01542298005016e10148e186b300d102de0358077003615440558049016a049407e8c4500aa114c0288005016e055405e91eb1fda0b3c38c821a817b0674315834304b61ae412040b780360154067800900ee006c05a806b00aa114c0388069003a1c643f9930704b6438403140b5807a006a059ce051c0e0584701400191020002058c203000102ae0b38000815308ac00040a781e60002051c0dd000102868b98000813f0794000409783220002040c081000102567d5800081270454000408b84be0002044c2a30001021e0a98000810b07040004083862e000203fc2dd0001010e021800080f351dc000406d81c60002032d3fb00010186857800080bb3d8c000405ba0d2000202bcf65000101562bd800080a715bc00040518afa0002024c57f0001011e2758000808b13a400040418b2e000201fc595000100f62c98000807715c4000401b8002006c84280771b6e00ec39d8dbd027e05846d7403b807643e47d38dc90c9e371a01dc001030a1e6c6e586470e323722014c0010f361c6436f825b094a0afc3288dc280373e34000908500ee01c4035801b0e76165c09f80f280370004420811d1e9e1c040c7917b1f72006c6a5829b056206aa013c00100ee01c40719085022a44a4023402583b600140ec40218c12024a00cc1af000200641948a190012265c4fc8139086100763cd800080330004402829709d228640048019024a1f9406b80a5207e262a00cc2970182075a009c6df000100462468188801b012468240098dca000615780410032002411983db046a0ffc0538001017a425400893f68003032c014806504660abc0208235014e0ffc00080090032003498081c9003a08ea008c1eb299d00061578041003200443708001001200340148013040a022407f80f880271b841a88021055e010400c80110dc2000405e83e3007a102400680130f92399c030802504ed004e1578041003200443708001017a0f8c01e8409001200340de81430026009604591d70245008601e86e1001200340e581cd079601fc3e6401f8bde003e0078eda80231b84014800d037a00f40da82c90012006400882af0082048416c8287081a0eac6c186531afe036c0b880b4801308441d28008801f013c117400985020abc0209017003e00643b3802702123ee41288021077647e42998025001200340de8029001e0524811854d0a9600ec164817f0a7209ac02a8d4a807700446b886491ae9009e1578041003202f4007c0250dc2405c0074025874a0abc0208027003e405c00681bd0052009408f94fb03710096004804b029200940654027855e010400c80bd019605ec3708281074a00849008723004d0086014829f05d205da00fc28105b200a40048281003e447c15780410032030400681bd00423da4575811f09ce0dea012c019001a00a4900872300b60192010c0250031007e1578041212a006400f83bf077a0a2c1d291f90dc24f54007401f855e010484a801901820f7c15692ff0042003e14080fb05b60a041d280cb001a00441578041007e02ac6c4827b1b0900261408019001a06f40088029055e010400780150512007c10892ff212a093c0d880cb001203ec16d803f015635f41328d8880130abc0208211001e005400c83df00120cc41448021880609fc745401f85020b641d2800f00320f7c157804105120a0405682b31f723bbc37a8533003e004405a8d9f0236086a00fc019055e01040f38256803308c41578041020a029c370808500320abc020800d007e032c07482c503fe4f943914019855e010408290950c5603a46e4400d828200640068e4700410036010803b0032007c157804122760f8c05e90230a8a4d7c0f8811f0a9601140ef800d0512418a022c1c705f61b9a01dc019055e01040108e6922760f8c05e8f0d26be3e0c2d582ea8043041400fc019055e010484a829707ba0ea479086e1003e18ac15e80fb05b6375200cc019004202cc06582af0082029c370801f007604f417181368077007c15780410dc2029c014803b01aa1e540cf403b8ada0abc0208fc30786007c37080a70076) (q (ReplayFast.packedGroup 6 0x2c00280031b8d002e3298000800f192c6e54005800219446e44001800236f2001c5e51da500060058053000e011c0008003088e08dc812800500aa13ec3208ff706f5000e000804500063e9c87c86430006011c0228001005e007c2204003808e0614023800d003a000a006c001004e046c0058047009a1ae403e80310a41000e0058001000600f408d82d500261acc35c8521002a372c6f287d4800700f427d8d01038900060038045008e047c0008011001e000c006400f8016001c0228047001e08dc2d594e7002d004600080110b8e17343214011808a011c88781b90d7e011400080470006190a000c007023e0114023801b003a1e1c0088edf000200841588edf041d000602294e9001610ec74a8f8320a6014400040118036011c00e81888017011c005801d002201140238719001500466e486471b9500360f686470019002e00580110032006c74d400b808e0114005843d03090066023804500060062010c0450a6500663278dc88017004c74a85a3000e01140238003001e008432185c9223a1afc01181ed004e002c00c808105364a0c52e92af028e3592011c045036d00867798642803f004c74a401b800e011c00f4011808a011c001400189fe0002007c007008e003a006ce2500363872003c011000e0474023824b0d7e17040ef800d00310046003811d008e0042003c047008a008408e800708fe371a010c7790b4a023c7fe859d002f015427d8000802b4034891802b080e068c83a400380063ee40c780030e6600ca001cfb9002a06e480d80030122005c35984510b820222001c00309dd005600186bf09de03d40488023021d00466828dc7037636ba003cd05032e36da001c0130c2600b401f9343000e009401a8029002a1afc0018011042e12e43ae824906c63434052831d1b95005680c802d007a00d40108001004a00540148505007e001c0dc8515006d00a60168035007e001c014810f006f1c640084035805a00fc0038034802b00f400a813521760002012c02d007e001c0128035a1f200ca012c02d007e001c01e90190042000409880250a0a0cd401a85150b86004201ac335221e092a012c02d007e001c014853d021e1acc00840078c56016c7dc818f08a23b6c0108029000e0164298812f03be07641d38024805b3ee41a3802d00671c640c2402d80661e9200bc22d002e34840b08d228047015c2ce8072803705a46954017845a05cc0d98e14800b00b4002944d0046005c6d88f8d00aa00b40028083034d005e02a802d000a008c04180350296015403f8017012a006c01b8039801207ca01bc9571b7e128c6e84035805a00140118055008200d47c680a6806b020c02a85370d660612016c0230096013c0378035030900160028da5000a00dc01581db00ea44f401681bd1b6e3e2c29a8f8d1b2635646e3831b04ea16ec39687471b3a010c6e7403780aa006c03d847b1b6d008e02a801b0046015c6808fd0804700bc01185d500ca0212011c055003626846c7802300aa006c4d080051b41008e07580550036268401781bd1c4200dc6b081cf0142361c04184811fa2026c2ed804d1a7e389c0118df8806f015400d89a101d63884017800502763f7424080171c3e193471140358d6614f2014c05500a60c4a00bc05d00ae005c0148083006e02440ea81cf013200d401c80b1085500e602b801700ba00a401b809100aa006c00480388047008c1a68226806b017401b803b0b9e00d201bc05d007618ac00480170d6602240e78037055204a4088820b129100de35980890342065400b81cf010601547b0805700fe022c02481ef02f204a435f9369020200da024c6b3011206840ca8017039e020c02a853700b2017401d86bf0c5600240b283df066207cc01bc083016233e447f4017802e1ae401b4043869e0e5201cc1f311fd00de00b85cb00ba00ec01ac5330435005e01a8017000a076c02e803b00ae00dc02a801b0106532c1a18039005a1b0429a91148073015401c4035802e0154041803500731acc7c68536806b015c02e803b002e00dc0538017000a076c02e803b00ae00dc24385350d8246fc2a3401783b207840cd81a1002e00d41d3805700ba3b84019803b26d21734083837f01160024299811105aa03640c1403584020782014c0391dc10096064817900aa04c429d40038006009c0088edf004a06e40ef8eff221e146480d8e5d0b460824014833304d23cbc0ee4029804e077c0dc812d0562093405c91bb1d16033c0ee8d9f067d0096001802700223b7c07a802902a200f40048025042e0824121843b006a14cc7dc8eed0c4a047c51c860b076a0b4c0c08772804b054476f861305621de401a80ad0ba2057402185170049010e30982b1015a0744a4b8ce7019e0c62014c009004e18ac104833305fe018a001c0270022016c001806100f242d404e8163098e177c05481e104120dfc02f87f703f6004c9f780c6804f01ac03b801b0aa20154229802700da00a40c2807902c6027a014c06b004e01dc03680b50036015422980711f4a019a013c0b500ee009c035801b00aa114c02180290c5e01a403b85df05e5010e013807700e201ac0248fa70bbe466405786b90085012603b80050052009c0fb80b500d6006c02a84530092002431780b30c9635346068b7305aa09b47f28d9080cf36bc6db81611b79) (ReplayFast.packedGroup 0 0x39000600041054003800200244a440018006001c00040038026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32044 : (runProg 6 (evenMask 217) (s32044,get4 s32044 0) p32044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h39 h44 h47 h56 h62 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have good : Claims4 f s32044 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4152,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5011,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1582 93),Z5525,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7618,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4592 u39 39) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1042,Z5126,Z1042,Z1042⟩,⟨Z1857,Z5679,Z1857,Z1857⟩,Z3012⟩,⟨⟨Z354,(R Z4792 u84 84),Z354,Z354⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5242,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u109 Z2121 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3357⟩,⟨⟨Z519,Z4915,Z519,Z519⟩,⟨Z1414,(R Z5385 u84 84),Z1414,Z1414⟩,⟨(R u109 Z2420 109),(R (R Z7346 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4256 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5046,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5552,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2770,(R (R Z7776 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z263,(R (R Z4648 u39 39) u103 103),Z263,Z263⟩,⟨Z1120,Z5151,Z1120,Z1120⟩,⟨Z1931,Z5720,Z1931,Z1931⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z401 u80 80),(R (R Z4818 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,Z5272,Z1327,Z1327⟩,⟨(R Z2186 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3460⟩,⟨⟨Z548,(R Z4939 u84 84),Z548,Z548⟩,⟨(R u124 Z1449 124),Z5430,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2505 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4340 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z959,(R Z5075 u84 84),Z959,Z959⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z289,Z4746,Z289,Z289⟩,⟨Z1160,(R Z5193 u84 84),Z1160,Z1160⟩,⟨Z1967,Z5774,Z1967,Z1967⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z466,Z4842,Z466,Z466⟩,⟨Z1356,(R Z5314 u84 84),Z1356,Z1356⟩,⟨Z2241,(R (R Z7009 u44 44) u108 108),Z2241,Z2241⟩,Z3572⟩,⟨⟨Z568,Z4960,Z568,Z568⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5453,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2532 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3882⟩⟩,⟨⟨⟨Z159,(R (R Z4484 u39 39) u103 103),Z159,Z159⟩,⟨(R u24 Z994 24),Z5096,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1822,Z5638,Z1822,Z1822⟩,(R Z2942 u125 125)⟩,⟨⟨Z317,Z4771,Z317,Z317⟩,⟨(R u24 Z1204 24),Z5216,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u56 Z2049 56),(R (R Z5831 u39 39) u103 103),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z497,(R (R Z4877 u39 39) u103 103),Z497,Z497⟩,⟨Z1389,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1389,Z1389⟩,⟨(R u45 Z2333 45),(R (R Z7258 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3642⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4985,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2588 49),Z7516,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4160 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z5021 u39 39) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),Z5532,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2713 113),Z7706,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4600,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),(R (R Z5686 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z3020 u60 60)⟩,⟨⟨Z360,Z4800,Z360,Z360⟩,⟨(R u93 Z1281 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,Z6793,Z2145,Z2145⟩,Z3385⟩,⟨⟨Z529,Z4922,Z529,Z529⟩,⟨Z1419,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1419,Z1419⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7384,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4264 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z5059,Z908,Z908⟩,⟨Z1723,(R (R Z5560 u39 39) u103 103),Z1723,Z1723⟩,⟨(R Z2783 u120 120),(R (R Z7797 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z270,Z4733,Z270,Z270⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨Z1943,(R (R Z5727 u39 39) u103 103),Z1943,Z1943⟩,Z3044⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4826,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨Z2205,(R (R Z6864 u44 44) u108 108),Z2205,Z2205⟩,Z3467⟩,⟨⟨Z555,(R Z4943 u84 84),Z555,Z555⟩,⟨(R u124 Z1458 124),Z5434,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2509 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4392 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R (R (R Z5080 u39 39) u84 84) u103 103),Z980,Z980⟩,⟨(R Z1788 u39 39),Z5601,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z293,Z4753,Z293,Z293⟩,⟨Z1187,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1187,Z1187⟩,⟨Z1973,(R (R Z5790 u39 39) u103 103),Z1973,Z1973⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z475,(R (R Z4851 u39 39) u103 103),Z475,Z475⟩,⟨Z1360,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1360,Z1360⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,Z3589⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4967,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),Z5457,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3980⟩⟩,⟨⟨⟨Z165,Z4517,Z165,Z165⟩,⟨Z998,Z5104,Z998,Z998⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,(R u62 Z2964 62)⟩,⟨⟨Z331,Z4775,Z331,Z331⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5224,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2071,Z6723,Z2071,Z2071⟩,Z3317⟩,⟨⟨Z501,Z4888,Z501,Z501⟩,⟨Z1401,(R Z5354 u84 84),Z1401,Z1401⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7296 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3675⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4992,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5493,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2604 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z776 u77 77),Z5028,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R Z2731 u125 125),Z7719,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z4620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z5139,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1870 u108 108),Z5701,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u24 Z369 24),(R (R Z4805 u39 39) u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1293 93),Z5258,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u44 44),Z6801,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3430⟩,⟨⟨Z539,Z4926,Z539,Z539⟩,⟨Z1427,Z5419,Z1427,Z1427⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z7403 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4288 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,Z5063,Z929,Z929⟩,⟨Z1751,Z5567,Z1751,Z1751⟩,⟨(R u56 Z2789 56),(R (R Z7801 u44 44) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z281,Z4737,Z281,Z281⟩,⟨(R Z1144 u88 88),(R (R Z5166 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1951,Z5737,Z1951,Z1951⟩,(R u124 Z3082 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z4830 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5287 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2229,(R (R Z6935 u16 16) u80 80),Z2229,Z2229⟩,Z3498⟩,⟨⟨Z559,Z4952,Z559,Z559⟩,⟨(R u29 Z1473 29),Z5438,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4428,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z5088,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z5617 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨Z297,Z4757,Z297,Z297⟩,⟨(R Z1195 u88 88),Z5208,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,Z5797,Z2030,Z2030⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z483,Z4859,Z483,Z483⟩,⟨Z1370,(R Z5329 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2318 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3613⟩,⟨⟨Z594,Z4972,Z594,Z594⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5465 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2556 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4009⟩⟩,⟨⟨⟨Z178,(R (R Z4524 u39 39) u103 103),Z178,Z178⟩,⟨(R u24 Z1002 24),Z5109,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1844 u44 44),Z5658,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u124 Z2976 124)⟩,⟨⟨Z343,Z4783,Z343,Z343⟩,⟨(R u24 Z1212 24),Z5228,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6764 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3325⟩,⟨⟨Z505,Z4906,Z505,Z505⟩,⟨Z1406,(R Z5364 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2357 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3716⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4996,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),Z5509,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2614 113),Z7580,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4224 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5035 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5543 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7748 u44 44) u108 108),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z249,(R (R Z4628 u39 39) u103 103),Z249,Z249⟩,⟨Z1105,Z5143,Z1105,Z1105⟩,⟨(R u109 Z1917 109),Z5716,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3031 124)⟩,⟨⟨Z383,Z4814,Z383,Z383⟩,⟨Z1317,Z5262,Z1317,Z1317⟩,⟨Z2182,Z6812,Z2182,Z2182⟩,Z3454⟩,⟨⟨Z544,Z4930,Z544,Z544⟩,⟨Z1442,(R (R Z5423 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u49 Z2493 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4317,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z5067,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z5580,Z1756,Z1756⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7818 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z285,Z4741,Z285,Z285⟩,⟨Z1148,Z5173,Z1148,Z1148⟩,⟨Z1962,(R (R Z5762 u39 39) u103 103),Z1962,Z1962⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z455 u77 77),Z4838,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1349,Z5298,Z1349,Z1349⟩,⟨(R Z2237 u108 108),(R (R Z6941 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3524⟩,⟨⟨Z563,Z4956,Z563,Z563⟩,⟨(R u93 Z1486 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4468,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z990 24),Z5092,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1817 u103 103),(R (R Z5625 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z302,Z4767,Z302,Z302⟩,⟨(R Z1199 u88 88),Z5212,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2045,(R (R Z5818 u39 39) u103 103),Z2045,Z2045⟩,(R u128 Z3245 128)⟩,⟨⟨Z491,Z4869,Z491,Z491⟩,⟨Z1383,(R Z5339 u84 84),Z1383,Z1383⟩,⟨Z2329,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z2329,Z2329⟩,Z3619⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4979,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z5476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),Z7490,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4560 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1006 24),Z5117,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1850,Z5667,Z1850,Z1850⟩,Z2992⟩,⟨⟨(R Z350 u103 103),(R Z4787 u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5236,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2107,(R (R Z6779 u16 16) u80 80),Z2107,Z2107⟩,Z3333⟩,⟨⟨Z510,Z4910,Z510,Z510⟩,⟨Z1410,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2364 109),Z7309,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3735⟩,⟨⟨(R Z722 u77 77),(R (R Z5004 u39 39) u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1568 29),Z5515,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u56 Z2647 56),(R (R Z7598 u44 44) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4155,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z750 u13 13) u47 47),(R (R Z5013 u39 39) u103 103),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1583 93),Z5526,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2682 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z5127,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z5680 u39 39) u103 103),Z1860,Z1860⟩,Z3015⟩,⟨⟨(R u24 Z356 24),(R Z4794 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5246,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u109 Z2122 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3359⟩,⟨⟨Z522,Z4916,Z522,Z522⟩,⟨Z1415,(R Z5389 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2421 109),Z7347,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5050,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5553,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2779,(R (R Z7777 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z264,Z4656,Z264,Z264⟩,⟨Z1128,Z5156,Z1128,Z1128⟩,⟨Z1936,Z5724,Z1936,Z1936⟩,Z3038⟩,⟨⟨(R Z402 u88 88),Z4819,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1328,(R (R Z5277 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2187,(R (R Z6849 u44 44) u108 108),Z2187,Z2187⟩,Z3462⟩,⟨⟨Z550,(R Z4940 u84 84),Z550,Z550⟩,⟨Z1451,Z5431,Z1451,Z1451⟩,⟨(R u113 Z2506 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4350,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z960,(R Z5076 u84 84),Z960,Z960⟩,⟨Z1762,Z5597,Z1762,Z1762⟩,(R u56 Z2841 56)⟩,⟨⟨Z290,Z4750,Z290,Z290⟩,⟨Z1164,(R Z5194 u84 84),Z1164,Z1164⟩,⟨Z1969,Z5778,Z1969,Z1969⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z470,Z4844,Z470,Z470⟩,⟨Z1357,(R Z5315 u84 84),Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z7011,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3575⟩,⟨⟨Z573,Z4961,Z573,Z573⟩,⟨Z1500,Z5454,Z1500,Z1500⟩,⟨(R u113 Z2549 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3883⟩⟩,⟨⟨⟨Z160,Z4492,Z160,Z160⟩,⟨(R u24 Z995 24),Z5101,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,Z5642,Z1824,Z1824⟩,Z2946⟩,⟨⟨(R Z323 u39 39),Z4772,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5217,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2050 56),Z5838,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u128 Z3300 128)⟩,⟨⟨Z498,(R (R Z4878 u39 39) u103 103),Z498,Z498⟩,⟨Z1394,(R Z5347 u84 84),Z1394,Z1394⟩,⟨(R u45 Z2334 45),(R (R Z7265 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3656⟩,⟨⟨Z671,Z4986,Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),Z7517,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4164,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z5022,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5533,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2714 113),Z7708,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4602,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5131,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z5688,Z1867,Z1867⟩,(R Z3022 u60 60)⟩,⟨⟨(R u24 Z363 24),Z4801,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1286 93),Z5252,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,Z6795,Z2146,Z2146⟩,Z3395⟩,⟨⟨Z530,Z4923,Z530,Z530⟩,⟨Z1421,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1421,Z1421⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R Z7398 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4272 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z5060,Z926,Z926⟩,⟨Z1735,(R (R Z5561 u39 39) u103 103),Z1735,Z1735⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7798 u44 44) u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z275,Z4734,Z275,Z275⟩,⟨Z1141,Z5160,Z1141,Z1141⟩,⟨Z1945,(R (R Z5731 u39 39) u103 103),Z1945,Z1945⟩,Z3051⟩,⟨⟨(R u1 Z408 1),Z4827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,Z5284,Z1336,Z1336⟩,⟨Z2209,(R (R Z6865 u44 44) u108 108),Z2209,Z2209⟩,Z3489⟩,⟨⟨Z556,(R (R (R Z4944 u39 39) u84 84) u103 103),Z556,Z556⟩,⟨(R Z1460 u84 84),(R (R Z5435 u39 39) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2511 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4401,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z981,(R Z5081 u84 84),Z981,Z981⟩,⟨Z1799,Z5602,Z1799,Z1799⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨Z294,Z4754,Z294,Z294⟩,⟨Z1190,(R Z5201 u84 84),Z1190,Z1190⟩,⟨Z1974,(R (R Z5791 u39 39) u103 103),Z1974,Z1974⟩,Z3211⟩,⟨⟨Z476,Z4852,Z476,Z476⟩,⟨Z1362,(R Z5321 u84 84),Z1362,Z1362⟩,⟨(R u109 Z2313 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3591⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4968,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5458,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z172,Z4520,Z172,Z172⟩,⟨Z999,Z5106,Z999,Z999⟩,⟨Z1831,(R (R Z5655 u39 39) u103 103),Z1831,Z1831⟩,(R u62 Z2965 62)⟩,⟨⟨Z332,(R (R Z4776 u39 39) u103 103),Z332,Z332⟩,⟨(R u24 Z1209 24),Z5225,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2074,(R (R Z6733 u16 16) u80 80),Z2074,Z2074⟩,Z3318⟩,⟨⟨Z502,Z4897,Z502,Z502⟩,⟨Z1402,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2338 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3703⟩,⟨⟨(R Z696 u13 13),Z4993,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1555 29),Z5494,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),(R (R Z7550 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4203,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5029 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5537,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2734,Z7724,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4623 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,(R (R Z5140 u39 39) u103 103),Z1091,Z1091⟩,⟨(R Z1894 u39 39),(R (R Z5709 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u24 Z372 24),Z4806,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1304,Z5259,Z1304,Z1304⟩,⟨(R Z2159 u44 44),Z6807,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3434⟩,⟨⟨Z541,Z4927,Z541,Z541⟩,⟨Z1430,Z5420,Z1430,Z1430⟩,⟨(R u128 Z2469 128),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4293 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u84 84),Z5064,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,Z5571,Z1752,Z1752⟩,⟨(R u56 Z2796 56),Z7803,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z282,Z4738,Z282,Z282⟩,⟨(R Z1145 u88 88),(R (R Z5167 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u65 Z446 65),Z4831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5291 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2232,(R (R Z6936 u16 16) u80 80),Z2232,Z2232⟩,Z3506⟩,⟨⟨Z560,Z4953,Z560,Z560⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5442,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2516 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4436,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z985 u84 84),Z5089,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),Z5619,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨Z298,Z4759,Z298,Z298⟩,⟨(R Z1196 u88 88),Z5209,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z5801,Z2041,Z2041⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z4860 u39 39) u103 103),Z486,Z486⟩,⟨Z1376,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2319 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3614⟩,⟨⟨Z599,Z4973,Z599,Z599⟩,⟨(R u29 Z1508 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4013⟩⟩,⟨⟨⟨Z180,Z4525,Z180,Z180⟩,⟨Z1003,Z5114,Z1003,Z1003⟩,⟨Z1845,Z5662,Z1845,Z1845⟩,(R u124 Z2986 124)⟩,⟨⟨Z347,(R Z4784 u84 84),Z347,Z347⟩,⟨(R u24 Z1213 24),Z5229,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6766,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3327⟩,⟨⟨Z506,Z4907,Z506,Z506⟩,⟨Z1407,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2359 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3719⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4997,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z5510,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2615 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5036,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7749 u44 44) u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z258,(R (R Z4631 u39 39) u103 103),Z258,Z258⟩,⟨(R u24 Z1107 24),Z5147,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1920 u103 103),(R (R Z5717 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3032 124)⟩,⟨⟨Z386,Z4815,Z386,Z386⟩,⟨Z1321,Z5263,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z6813,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3455⟩,⟨⟨Z545,Z4932,Z545,Z545⟩,⟨(R u124 Z1443 124),Z5424,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2496 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z5068,Z934,Z934⟩,⟨Z1758,Z5587,Z1758,Z1758⟩,⟨(R Z2835 u120 120),(R (R Z7819 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z286,Z4742,Z286,Z286⟩,⟨(R u24 Z1154 24),Z5177,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1963,(R (R Z5763 u39 39) u103 103),Z1963,Z1963⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z459,Z4839,Z459,Z459⟩,⟨Z1350,Z5302,Z1350,Z1350⟩,⟨(R Z2238 u108 108),(R (R Z6952 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3531⟩,⟨⟨Z564,Z4957,Z564,Z564⟩,⟨(R u93 Z1489 93),Z5447,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,Z5093,Z991,Z991⟩,⟨Z1818,(R (R Z5626 u39 39) u103 103),Z1818,Z1818⟩,(R u113 Z2933 113)⟩,⟨⟨Z305,(R Z4768 u84 84),Z305,Z305⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨(R u56 Z2046 56),(R (R Z5822 u39 39) u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u128 Z3246 128)⟩,⟨⟨Z492,Z4871,Z492,Z492⟩,⟨Z1384,(R Z5340 u84 84),Z1384,Z1384⟩,⟨(R u45 Z2330 45),Z7210,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3620⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4980,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5480,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4021⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4572,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1007 24),(R (R Z5119 u39 39) u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1851,(R (R Z5672 u39 39) u103 103),Z1851,Z1851⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z351 u103 103),(R Z4788 u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5238,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2110 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3337⟩,⟨⟨Z512,Z4912,Z512,Z512⟩,⟨Z1411,(R Z5381 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2409 109),(R (R Z7313 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3739⟩,⟨⟨Z724,Z5005,Z724,Z724⟩,⟨(R u29 Z1569 29),Z5521,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2652 u60 60),(R (R Z7612 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4156,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z767,Z5014,Z767,Z767⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2688 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4596,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1065,Z5128,Z1065,Z1065⟩,⟨Z1863,(R (R Z5681 u39 39) u103 103),Z1863,Z1863⟩,Z3018⟩,⟨⟨Z357,(R Z4798 u84 84),Z357,Z357⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z2133,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z2133,Z2133⟩,Z3372⟩,⟨⟨Z524,Z4920,Z524,Z524⟩,⟨Z1416,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2424 109),Z7349,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4261 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z894,(R Z5057 u84 84),Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5558,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7778 u44 44) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z265,Z4691,Z265,Z265⟩,⟨Z1138,(R (R Z5157 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1937,(R (R Z5725 u39 39) u103 103),Z1937,Z1937⟩,Z3042⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4821,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1330,Z5278,Z1330,Z1330⟩,⟨(R Z2188 u108 108),(R (R Z6856 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3463⟩,⟨⟨Z551,(R Z4941 u84 84),Z551,Z551⟩,⟨(R u124 Z1452 124),Z5432,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4352,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z962,(R Z5077 u84 84),Z962,Z962⟩,⟨Z1763,Z5599,Z1763,Z1763⟩,(R u56 Z2843 56)⟩,⟨⟨Z291,Z4751,Z291,Z291⟩,⟨Z1167,(R Z5197 u84 84),Z1167,Z1167⟩,⟨Z1971,Z5782,Z1971,Z1971⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z471,Z4848,Z471,Z471⟩,⟨Z1358,(R Z5316 u84 84),Z1358,Z1358⟩,⟨(R u45 Z2299 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3582⟩,⟨⟨Z579,Z4965,Z579,Z579⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3885⟩⟩,⟨⟨⟨Z161,Z4496,Z161,Z161⟩,⟨(R u24 Z996 24),Z5102,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,Z5646,Z1825,Z1825⟩,(R u62 Z2952 62)⟩,⟨⟨Z328,Z4773,Z328,Z328⟩,⟨(R u24 Z1206 24),Z5221,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2067,Z5846,Z2067,Z2067⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z499,(R (R Z4882 u39 39) u103 103),Z499,Z499⟩,⟨Z1395,(R Z5351 u84 84),Z1395,Z1395⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7273 u44 44) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3665⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4990,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1552 u126 126),Z5488,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2602 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5023,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2719 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4604,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z5133,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z5693,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u24 Z365 24),Z4802,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z6799 u44 44) u108 108),Z2156,Z2156⟩,Z3399⟩,⟨⟨Z531,Z4924,Z531,Z531⟩,⟨Z1424,(R Z5403 u84 84),Z1424,Z1424⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z7400 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4280 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,Z5061,Z927,Z927⟩,⟨Z1749,(R (R Z5565 u39 39) u103 103),Z1749,Z1749⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7799 u44 44) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z276,(R Z4735 u84 84),Z276,Z276⟩,⟨(R Z1142 u88 88),Z5164,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1947,Z5732,Z1947,Z1947⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u65 Z434 65),Z4828,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5285 u39 39) u103 103),Z1341,Z1341⟩,⟨(R (R Z2211 u44 44) u47 47),Z6869,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3493⟩,⟨⟨Z557,(R Z4947 u84 84),Z557,Z557⟩,⟨(R u29 Z1468 29),Z5436,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2512 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4420,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,(R Z5083 u84 84),Z982,Z982⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,(R u56 Z2852 56)⟩,⟨⟨Z295,Z4755,Z295,Z295⟩,⟨Z1193,(R Z5203 u84 84),Z1193,Z1193⟩,⟨Z1975,(R (R Z5795 u39 39) u103 103),Z1975,Z1975⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z477,Z4854,Z477,Z477⟩,⟨Z1368,(R Z5322 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2314 109),(R (R Z7145 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3595⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4970,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1505 29),Z5459,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3992⟩⟩,⟨⟨⟨Z174,(R (R Z4521 u39 39) u103 103),Z174,Z174⟩,⟨(R u24 Z1000 24),(R (R Z5107 u39 39) u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,(R Z2970 u60 60)⟩,⟨⟨Z334,Z4777,Z334,Z334⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5226,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6741 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3321⟩,⟨⟨Z503,Z4904,Z503,Z503⟩,⟨Z1403,(R Z5358 u84 84),Z1403,Z1403⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7299 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3708⟩,⟨⟨Z714,(R (R Z4994 u39 39) u103 103),Z714,Z714⟩,⟨(R u29 Z1556 29),Z5498,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2612 113),Z7552,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4092 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4219,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5030 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5541,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7734 u44 44) u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4624 u39 39) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5711,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z375 u16 16),Z4808,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R (R Z5260 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2171,Z6810,Z2171,Z2171⟩,Z3451⟩,⟨⟨Z542,Z4928,Z542,Z542⟩,⟨(R Z1437 u60 60),Z5421,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u128 Z2475 128),(R (R Z7405 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4296 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u84 84),(R (R Z5065 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,Z5572,Z1753,Z1753⟩,⟨Z2828,Z7804,Z2828,Z2828⟩⟩,⟨⟨Z283,Z4739,Z283,Z283⟩,⟨Z1146,(R (R Z5171 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1956,Z5742,Z1956,Z1956⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u65 Z447 65),Z4833,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,Z5293,Z1345,Z1345⟩,⟨Z2235,(R (R Z6938 u16 16) u80 80),Z2235,Z2235⟩,Z3517⟩,⟨⟨Z561,Z4954,Z561,Z561⟩,⟨(R u93 Z1484 93),Z5443,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4447,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z986 u84 84),Z5090,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),Z5620,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z299,(R (R Z4760 u39 39) u103 103),Z299,Z299⟩,⟨(R Z1197 u88 88),Z5210,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2042 56),Z5806,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z488,Z4867,Z488,Z488⟩,⟨Z1380,(R Z5334 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨Z605,Z4974,Z605,Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5474,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2558 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4016⟩⟩,⟨⟨⟨Z182,Z4552,Z182,Z182⟩,⟨Z1004,Z5115,Z1004,Z1004⟩,⟨Z1847,Z5663,Z1847,Z1847⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z348 u103 103),(R Z4785 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5230,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2082 u120 120),Z6768,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3328⟩,⟨⟨Z507,Z4908,Z507,Z507⟩,⟨Z1408,(R Z5367 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2360 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3722⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5001,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),Z5512,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2616 113),Z7582,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5041,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5550,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2750 56),(R (R Z7750 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z261,(R (R Z4632 u39 39) u103 103),Z261,Z261⟩,⟨(R u24 Z1108 24),Z5148,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1924,Z5718,Z1924,Z1924⟩,(R u124 Z3033 124)⟩,⟨⟨Z392,Z4816,Z392,Z392⟩,⟨Z1322,Z5267,Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z6833,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3456⟩,⟨⟨Z546,Z4936,Z546,Z546⟩,⟨Z1445,Z5425,Z1445,Z1445⟩,⟨(R u49 Z2497 49),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3842⟩⟩,⟨⟨⟨Z87,Z4335,Z87,Z87⟩,⟨Z936,Z5072,Z936,Z936⟩,⟨Z1759,Z5589,Z1759,Z1759⟩,⟨(R (R Z2836 u103 103) u120 120),Z7833,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z287,(R (R Z4743 u39 39) u103 103),Z287,Z287⟩,⟨(R u24 Z1155 24),Z5178,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1964,(R (R Z5767 u39 39) u103 103),Z1964,Z1964⟩,(R u124 Z3093 124)⟩,⟨⟨Z460,Z4840,Z460,Z460⟩,⟨Z1354,Z5306,Z1354,Z1354⟩,⟨(R Z2239 u108 108),Z6984,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3564⟩,⟨⟨Z565,(R (R Z4958 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1490 93),Z5448,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4480,Z141,Z141⟩,⟨Z992,(R (R Z5094 u39 39) u103 103),Z992,Z992⟩,⟨Z1819,(R (R Z5627 u39 39) u103 103),Z1819,Z1819⟩,(R u113 Z2934 113)⟩,⟨⟨Z308,Z4769,Z308,Z308⟩,⟨(R u24 Z1202 24),(R (R Z5214 u39 39) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u56 Z2047 56),(R (R Z5823 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3263 u125 125)⟩,⟨⟨Z495,Z4875,Z495,Z495⟩,⟨Z1385,(R Z5341 u84 84),Z1385,Z1385⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3632⟩,⟨⟨(R Z615 u108 108),Z4982,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1529 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2586 49),Z7495,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4024⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4588,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z1008 24),Z5120,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1854,Z5674,Z1854,Z1854⟩,Z2999⟩,⟨⟨(R Z352 u103 103),(R Z4790 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1218 24),(R (R Z5239 u39 39) u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2115 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3339⟩,⟨⟨Z513,(R (R Z4913 u39 39) u103 103),Z513,Z513⟩,⟨Z1412,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2411 109),Z7328,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3756⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5006,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z5523,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 Z2662 124),(R (R Z7614 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4159 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z768,Z5020,Z768,Z768⟩,⟨(R u93 Z1591 93),Z5531,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2708 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4599,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1070 93),Z5129,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),(R (R Z5682 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3019⟩,⟨⟨(R u24 Z359 24),Z4799,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1255 29),Z5249,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R Z6787 u16 16) u80 80),Z2136,Z2136⟩,Z3375⟩,⟨⟨Z525,(R Z4921 u84 84),Z525,Z525⟩,⟨Z1418,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1418,Z1418⟩,⟨Z2435,(R (R Z7363 u44 44) u108 108),Z2435,Z2435⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4263 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z5058,Z907,Z907⟩,⟨Z1712,(R (R Z5559 u39 39) u103 103),Z1712,Z1712⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7779 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z267,Z4708,Z267,Z267⟩,⟨Z1139,Z5158,Z1139,Z1139⟩,⟨Z1940,(R (R Z5726 u39 39) u103 103),Z1940,Z1940⟩,Z3043⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4825,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1333,Z5279,Z1333,Z1333⟩,⟨Z2189,(R (R Z6863 u44 44) u108 108),Z2189,Z2189⟩,Z3465⟩,⟨⟨Z554,(R Z4942 u84 84),Z554,Z554⟩,⟨(R u124 Z1455 124),Z5433,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2508 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4387,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,(R Z5079 u84 84),Z979,Z979⟩,⟨Z1765,(R (R Z5600 u39 39) u103 103),Z1765,Z1765⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z292,(R Z4752 u84 84),Z292,Z292⟩,⟨Z1186,(R Z5199 u84 84),Z1186,Z1186⟩,⟨Z1972,(R (R Z5789 u39 39) u103 103),Z1972,Z1972⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z472,Z4850,Z472,Z472⟩,⟨Z1359,(R Z5318 u84 84),Z1359,Z1359⟩,⟨(R u45 Z2306 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3585⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4966,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1502 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3886⟩⟩,⟨⟨⟨Z164,Z4512,Z164,Z164⟩,⟨Z997,Z5103,Z997,Z997⟩,⟨Z1828,Z5653,Z1828,Z1828⟩,(R u62 Z2953 62)⟩,⟨⟨Z329,Z4774,Z329,Z329⟩,⟨(R u24 Z1207 24),Z5223,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2069,(R (R Z6716 u16 16) u80 80),Z2069,Z2069⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z500,Z4884,Z500,Z500⟩,⟨Z1400,(R Z5352 u84 84),Z1400,Z1400⟩,⟨(R u45 Z2336 45),Z7284,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3670⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4991,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R u113 Z2603 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z5024,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1595 93),Z5535,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2720 113),Z7718,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4619,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5137,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z5697,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z3024 u60 60)⟩,⟨⟨Z366,Z4804,Z366,Z366⟩,⟨(R u93 Z1292 93),Z5257,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u44 44),Z6800,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3417⟩,⟨⟨Z536,Z4925,Z536,Z536⟩,⟨Z1425,(R Z5411 u84 84),Z1425,Z1425⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7402 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,Z5062,Z928,Z928⟩,⟨Z1750,Z5566,Z1750,Z1750⟩,⟨Z2787,(R (R Z7800 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z277,Z4736,Z277,Z277⟩,⟨(R Z1143 u88 88),(R (R Z5165 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,Z5733,Z1950,Z1950⟩,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z440 65),Z4829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R (R Z5286 u39 39) u103 103),Z1342,Z1342⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6886 u16 16) u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3496⟩,⟨⟨Z558,(R Z4951 u84 84),Z558,Z558⟩,⟨(R u29 Z1469 29),Z5437,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4425,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u84 84),(R Z5087 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1811,Z5607,Z1811,Z1811⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z296,Z4756,Z296,Z296⟩,⟨Z1194,(R Z5207 u84 84),Z1194,Z1194⟩,⟨Z1976,Z5796,Z1976,Z1976⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z478,Z4858,Z478,Z478⟩,⟨Z1369,(R Z5328 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3596⟩,⟨⟨Z593,(R (R Z4971 u39 39) u103 103),Z593,Z593⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3996⟩⟩,⟨⟨⟨Z176,(R (R Z4523 u39 39) u103 103),Z176,Z176⟩,⟨(R u24 Z1001 24),Z5108,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,(R u124 Z2975 124)⟩,⟨⟨Z340,Z4779,Z340,Z340⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5227 u39 39) u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6749 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3323⟩,⟨⟨Z504,(R Z4905 u84 84),Z504,Z504⟩,⟨Z1404,(R Z5362 u84 84),Z1404,Z1404⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3710⟩,⟨⟨Z715,Z4995,Z715,Z715⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2613 113),Z7553,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4223 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5031 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5542,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7741 u44 44) u108 108),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z247,(R (R Z4627 u39 39) u103 103),Z247,Z247⟩,⟨(R u24 Z1099 24),Z5142,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1906 109),Z5712,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z3030 124)⟩,⟨⟨Z380,Z4812,Z380,Z380⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨Z2180,(R (R Z6811 u44 44) u108 108),Z2180,Z2180⟩,Z3452⟩,⟨⟨Z543,(R (R Z4929 u39 39) u103 103),Z543,Z543⟩,⟨Z1440,Z5422,Z1440,Z1440⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7406 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4313,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z932 u84 84),Z5066,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z5576,Z1755,Z1755⟩,⟨Z2831,Z7808,Z2831,Z2831⟩⟩,⟨⟨Z284,Z4740,Z284,Z284⟩,⟨(R Z1147 u88 88),Z5172,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R (R Z5753 u39 39) u103 103),Z1960,Z1960⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z452 65),Z4837,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1347,Z5297,Z1347,Z1347⟩,⟨(R Z2236 u108 108),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3521⟩,⟨⟨Z562,Z4955,Z562,Z562⟩,⟨(R u93 Z1485 93),Z5445,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,Z5091,Z988,Z988⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,(R u113 Z2927 113)⟩,⟨⟨Z300,Z4761,Z300,Z300⟩,⟨(R Z1198 u88 88),Z5211,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2044 56),(R (R Z5817 u39 39) u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u128 Z3242 128)⟩,⟨⟨Z489,(R (R Z4868 u39 39) u103 103),Z489,Z489⟩,⟨Z1381,(R Z5335 u84 84),Z1381,Z1381⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7194 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3618⟩,⟨⟨(R Z612 u80 80),Z4978,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5475,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2574,(R (R Z7484 u16 16) u80 80),Z2574,Z2574⟩,(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨Z185,(R (R Z4559 u39 39) u103 103),Z185,Z185⟩,⟨Z1005,Z5116,Z1005,Z1005⟩,⟨Z1848,(R (R Z5664 u39 39) u103 103),Z1848,Z1848⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z349 u103 103),(R Z4786 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1215 24),Z5234,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2084 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3331⟩,⟨⟨Z509,Z4909,Z509,Z509⟩,⟨Z1409,(R Z5368 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2362 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3733⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5003,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2617 113),Z7583,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4251,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5042,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5551 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 Z2754 62),(R (R Z7769 u44 44) u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z262,(R (R Z4647 u39 39) u103 103),Z262,Z262⟩,⟨(R u24 Z1111 24),(R (R Z5149 u39 39) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1925,Z5719,Z1925,Z1925⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4817,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1323,(R (R Z5269 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6834,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3458⟩,⟨⟨Z547,(R Z4937 u84 84),Z547,Z547⟩,⟨(R u124 Z1446 124),Z5426,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2502 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4336,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,(R Z5073 u84 84),Z941,Z941⟩,⟨Z1760,(R (R Z5590 u39 39) u103 103),Z1760,Z1760⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z288,Z4744,Z288,Z288⟩,⟨(R u24 Z1158 24),Z5182,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1966,Z5769,Z1966,Z1966⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z465,(R (R Z4841 u39 39) u103 103),Z465,Z465⟩,⟨Z1355,(R Z5313 u84 84),Z1355,Z1355⟩,⟨(R Z2240 u108 108),(R (R Z7002 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3566⟩,⟨⟨Z567,Z4959,Z567,Z567⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3881⟩⟩,⟨⟨⟨Z158,(R (R Z4481 u39 39) u103 103),Z158,Z158⟩,⟨Z993,Z5095,Z993,Z993⟩,⟨Z1821,(R (R Z5631 u39 39) u103 103),Z1821,Z1821⟩,(R u113 Z2939 113)⟩,⟨⟨Z314,Z4770,Z314,Z314⟩,⟨(R u24 Z1203 24),Z5215,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2048,(R (R Z5827 u39 39) u103 103),Z2048,Z2048⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z496,(R (R Z4876 u39 39) u103 103),Z496,Z496⟩,⟨Z1386,(R Z5342 u84 84),Z1386,Z1386⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7243,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3641⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4983 u39 39) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),Z7496,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4032⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4591 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1009,Z5122,Z1009,Z1009⟩,⟨Z1856,Z5675,Z1856,Z1856⟩,Z3011⟩,⟨⟨Z353,(R (R (R Z4791 u39 39) u84 84) u103 103),Z353,Z353⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5241,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2116 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3351⟩,⟨⟨Z518,Z4914,Z518,Z518⟩,⟨Z1413,(R Z5384 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2412 109),Z7345,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3758⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5007,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u124 Z2668 124),(R (R Z7616 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32044 ok32044)
