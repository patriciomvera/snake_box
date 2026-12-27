import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940022812) (lf 57349) (lf 57349)) (node (lf 1044931881915941000) (lf 9371954882630858309662) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1663115) (lf 936833944576983060) (lf 1663115) (lf 1663115)) (node (lf 1135043461982617780) (lf 9076734940747651481668) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 11342520455) (lf 918833290969448500) (lf 11342520455) (lf 11342520455)) (node (lf 26941189365777) (lf 9371954890327439704108) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 1062957274601717828) (lf 134704470204565) (lf 134704470204565)) (lf 115457101795695841518534718)) (node (node (lf 1543675923) (lf 10469212176) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 109963377180726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 792710503989641228) (lf 8523620447) (lf 8523620447)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 8264952078723155656732) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 139653010145376) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915945) (lf 6494001593950499291158) (lf 136904835915945) (lf 136904835915945)) (lf 3162467))) (node (node (node (lf 729663413244969092) (lf 1008895937332641822) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926672416781) (lf 11678318638) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 747687708499165220) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905775308983) (lf 135255768875116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 24740957921293) (lf 1116992774085738550) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187603) (lf 105564793733166) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568553951382) (lf 15838961772) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8120967233)) (node (node (lf 12147925125) (lf 1144008871808172048) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 112163071557696) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 130851279847436) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 1368227) (lf 9150485866255372320796) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 9127813128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 68726792233005) (lf 6494001601647080685604) (lf 68726792233005) (lf 68726792233005)) (lf 3342711))) (node (node (node (lf 10000375941) (lf 136350717468792) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 16912810108) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681615) (lf 16845684774) (lf 16040681615) (lf 16040681615)) (lf 8121147497)) (node (node (lf 1171471) (lf 13422362691) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 123156980039726) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 6493893499862860808200) (lf 2056415) (lf 2056415)) (lf 3227913)) (node (node (lf 14429708439) (lf 13690830864) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 7674638246268285353998) (lf 7047258181) (lf 7047258181)) (lf 3473723)) (node (node (lf 810742502000967812) (lf 9371954881531346681884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 10403020812) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718443) (lf 11140530214) (lf 17114718443) (lf 17114718443)) (lf 95668450738192))) (node (node (node (lf 1122439) (lf 1144008871808360492) (lf 1122439) (lf 1122439)) (node (lf 91277957943850287122169870) (lf 9371810775139363586092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 1130531061630828592) (lf 5839167571) (lf 5839167571)) (lf 2089211)) (node (node (lf 783713206178758790) (lf 14362001475) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 6051198665889813790732) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 1302683) (lf 774711505353801756) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 136353133035596) (lf 12685058205) (lf 12685058205)) (node (lf 1908967) (lf 7231871355800711905300) (lf 1908967) (lf 1908967)) (lf 3244369)) (node (node (lf 8486322024707295297670) (lf 98966650126366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1130511268139532302) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727597867061) (lf 127555160834096) (lf 68727597867061) (lf 68727597867061)) (lf 138549404860432)))) (node (node (node (node (lf 548871) (lf 1134992876326379548) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 9298275992726942973982) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162635) (lf 1098963531162615828) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826975260727) (lf 134153572876356) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369121227842879504) (lf 7822230230848925761582) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098995421161226388) (lf 1107993270875504708) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1148555360443547838)) (node (node (lf 12013723795) (lf 10603446288) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 116560447045686) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523603999) (lf 8707655913298387664908) (lf 8523603999) (lf 8523603999)) (lf 3260711)) (node (node (lf 12819095695) (lf 7379517370382741323804) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 139654620758136) (lf 17114341567) (lf 17114341567)) (node (lf 136355080093864) (lf 7674638250666331865110) (lf 136355080093864) (lf 136355080093864)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 1134993975838007326) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 1008906383364194358) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 11007123492) (lf 130305886822541) (lf 130305886822541)) (lf 140204310323415)) (node (node (lf 81000834017446539126980612) (lf 1144014371850010678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 9150485876150976970798) (lf 12148170899) (lf 12148170899)) (node (lf 778323) (lf 16510050422) (lf 778323) (lf 778323)) (lf 3219847)) (node (node (lf 1237015) (lf 11677319184) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 116561118134336) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 9076464695083194810382) (lf 876645) (lf 876645)) (lf 3391797)) (node (node (lf 29140078338053) (lf 7896125283639350624284) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 698136016963354636) (lf 565315) (lf 565315)) (node (lf 130307900154029) (lf 8707655926492527198244) (lf 130307900154029) (lf 130307900154029)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 783720904101576748) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 95669054717996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1071947981182058534) (lf 1712209) (lf 1712209)) (lf 66528306077753)) (node (node (lf 25839664226311) (lf 13690830915) (lf 25839664226311) (lf 25839664226311)) (node (lf 93091568025196665124454420) (lf 136351119769646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728667) (lf 91268592222216) (lf 1728667) (lf 1728667)) (lf 3195149)) (node (node (lf 118209782145171) (lf 14227767312) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 117661166649416) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 9076590795872761413646) (lf 7852564549) (lf 7852564549)) (lf 3408193)) (node (node (lf 10847144912193109418018) (lf 11275583518) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 116561655931012) (lf 1130533258238197772) (lf 116561655931012) (lf 116561655931012)) (node (lf 140203773452463) (lf 127554489745446) (lf 140203773452463) (lf 140203773452463)) (lf 105564055535632))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 7896125292435443646508) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 114359611818040) (lf 16309215443) (lf 16309215443)) (lf 8389566573)) (node (node (lf 26939175854089) (lf 1144037461594194016) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633159703) (lf 123157382692916) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 8707529812508821061644) (lf 15101305037) (lf 15101305037)) (lf 3490077)) (node (node (lf 10478020865789331144716) (lf 7084324429206577840156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 123159530176596) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 8707655917696434176020) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 97318121824393) (lf 105563719991326) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638077641) (lf 16845488142) (lf 15638077641) (lf 15638077641)) (node (lf 136905641320661) (lf 9076897059339120836656) (lf 136905641320661) (lf 136905641320661)) (lf 734173611149213724)))) (node (node (node (node (lf 1204357) (lf 774708756708950046) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 810742502201393196) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 137998776074262) (lf 59928820162573) (lf 59928820162573)) (node (lf 140204444672243) (lf 134154378182736) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783081) (lf 7896026214343152943150) (lf 106114751783081) (lf 106114751783081)) (node (lf 1540295950055694418) (lf 1062963871671484496) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 8523849825)) (node (node (lf 29139004465171) (lf 105564391079952) (lf 29139004465171) (lf 29139004465171)) (node (lf 1405189058262908980) (lf 9298167919530025418806) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827031) (lf 1062926485121597452) (lf 1827031) (lf 1827031)) (lf 3391789)) (node (node (lf 1843359) (lf 7527136358968959959068) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 698139315229851656) (lf 12819226783) (lf 12819226783)) (node (lf 16040960235) (lf 936831191234314262) (lf 16040960235) (lf 16040960235)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 95668787241006) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 12886278208) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1098968479434702884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9372063017957968363702)) (node (node (lf 112711552835717) (lf 954868685058244672) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 9150503890549486485550) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608356753915930) (lf 1130538761970434152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293443)) (node (node (lf 47830836371463) (lf 918834384642424848) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056383) (lf 8265105220901695832128) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 6493992582353198022670) (lf 1990887) (lf 1990887)) (lf 3408183)) (node (node (lf 10773348927598900822020) (lf 9371864809538799108124) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 738675560435449868) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307833036972) (lf 11006312484) (lf 130307833036972) (lf 130307833036972)) (lf 3359103))) (node (node (node (lf 1006706695) (lf 918828892922937388) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 98967589650476) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750363153) (lf 96760781733915) (lf 53331750363153) (lf 53331750363153)) (lf 136905708437736)) (node (node (lf 9961448974183116652550) (lf 1008922875703066708) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 9372062977818008420398) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (lf 3375377)) (node (node (lf 10134659209) (lf 16912449552) (lf 10134659209) (lf 10134659209)) (node (lf 4094009373) (lf 139651399532616) (lf 4094009373) (lf 4094009373)) (node (lf 7449944167) (lf 107761669537806) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 96218610196615) (lf 94568603549726) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646727) (lf 1130485979371716622) (lf 1646727) (lf 1646727)) (node (lf 16577896691) (lf 1062946276330897456) (lf 16577896691) (lf 16577896691)) (lf 116559171977232))) (node (node (node (lf 40133315338247) (lf 11678277678) (lf 40133315338247) (lf 40133315338247)) (node (lf 7010555477762724118670) (lf 9298077842039919706156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 138004279394360) (lf 64327135043605) (lf 64327135043605)) (lf 139104127525053)) (node (node (lf 44531361882121) (lf 16912449603) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 136351522422836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353237) (lf 8707538819708075819020) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 85837127663780156267462668) (lf 8264916049926136627228) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 139652204838996) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 9932570644) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 128104984289445) (lf 112160789856286) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 1130533258372415502) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104933028053) (lf 1044949469739221048) (lf 139104933028053) (lf 139104933028053)) (lf 810737553593761820)))) (node (node (node (node (lf 1335431) (lf 864780749256523806) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 1008900885806055468) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 16845553686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140204444672215) (lf 130857453863016) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11476787339) (lf 963870386754863158) (lf 11476787339) (lf 11476787339)) (node (lf 105564995961000) (lf 9371765740242601426990) (lf 105564995961000) (lf 105564995961000)) (node (lf 16577650899) (lf 1130537660848177232) (lf 16577650899) (lf 16577650899)) (lf 8523620417)) (node (node (lf 14295408787) (lf 900814488306286608) (lf 14295408787) (lf 14295408787)) (node (lf 1007677) (lf 139650191573046) (lf 1007677) (lf 1007677)) (node (lf 1826975) (lf 9076680866765797359628) (lf 1826975) (lf 1826975)) (lf 3359023)) (node (node (lf 123158188507292) (lf 9298023790048298139676) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 85221278416904) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 114359276273686) (lf 16040943787) (lf 16040943787)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 112161461657676) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 14362673238) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712271) (lf 1130511269750145062) (lf 1712271) (lf 1712271)) (lf 9372058511608756486326)) (node (node (lf 918828891447050372) (lf 12885450816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 9150539919346505515054) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056413) (lf 630578718380752904) (lf 2056413) (lf 2056413)) (lf 3514795)) (node (node (lf 12282159251) (lf 918844280247222288) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 9150593972437638709312) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 7674593210272011567118) (lf 1990819) (lf 1990819)) (lf 3277113)) (node (node (lf 99517413499013) (lf 117658213859356) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 792710508485935116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438291503) (lf 792724797640802342) (lf 69826438291503) (lf 69826438291503)) (lf 89620666875920))) (node (node (node (lf 2617368583) (lf 1116987276527599660) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 7527136367765052981292) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206729) (lf 1130517867491098672) (lf 15101206729) (lf 15101206729)) (lf 1040507)) (node (node (lf 96217938911367) (lf 1135023662652096579) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 8265006135112823734324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321693) (lf 135249057988616) (lf 6510321693) (lf 6510321693)) (lf 3195157)) (node (node (lf 237595) (lf 8264852999531353325596) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 117661435084876) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719)) (lf 3342661)) (node (node (lf 100617059360903) (lf 8264925058224903012382) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 1130500273023090702) (lf 1646665) (lf 1646665)) (node (lf 16577880243) (lf 7674728336952530599984) (lf 16577880243) (lf 16577880243)) (lf 1335312))) (node (node (node (lf 9740205138888510980100) (lf 1135002771931029550) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715618958) (lf 8265105209906579554348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726246480931749908) (lf 13154345028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1139548160517701820)) (node (node (lf 10035389073414974177288) (lf 1135043453861691459) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802505322663) (lf 105565330604086) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353181) (lf 9002749775282748817420) (lf 16980353181) (lf 16980353181)) (lf 3178789)) (node (node (lf 103914386137229) (lf 7084333436405832597532) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 138552827412566) (lf 4228309023) (lf 4228309023)) (node (lf 13282196222757368004680) (lf 8781587009179482718228) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375457)) (node (node (lf 1044931881915957412) (lf 117658348077086) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679563) (lf 738675560972320788) (lf 1679563) (lf 1679563)) (node (lf 1135043461982863572) (lf 16509747256) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 918823944650850332))))) (node (node (node (node (node (lf 90119) (lf 10469531676) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 10403086356) (lf 15772246155) (lf 15772246155)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543))) (node (node (lf 13490004103) (lf 1008905283517022260) (lf 13490004103) (lf 13490004103)) (node (lf 35737416622097) (lf 136350985551916) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364932) (lf 1130533261996294212) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310388927)) (node (node (lf 82814444134824463330082835) (lf 1116978477548142608) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986125593821334) (lf 8265060179407863906358) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 7231916387398939181068) (lf 6510338079) (lf 6510338079)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 98966515908636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 9372063005305799114848) (lf 12953575607) (lf 12953575607)) (node (lf 128108608430249) (lf 7674593214670058078230) (lf 128108608430249) (lf 128108608430249)) (lf 3309923))) (node (node (node (lf 1089541) (lf 10940039198) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 1008905283852566580) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 792723704772952100) (lf 130306155323589) (lf 130306155323589)) (node (lf 140204310421719) (lf 135256305746036) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 42333143965709) (lf 1116992771199623222) (lf 42333143965709) (lf 42333143965709)) (node (lf 7717953587) (lf 9150449847353957941294) (lf 7717953587) (lf 7717953587)) (node (lf 778333) (lf 15973179502) (lf 778333) (lf 778333)) (lf 3162371)) (node (node (lf 14295408773) (lf 819750793317302288) (lf 14295408773) (lf 14295408773)) (node (lf 1548467) (lf 9150503900445091135552) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 134149814779916) (lf 15101305041) (lf 15101305041)) (lf 3211569)) (node (node (lf 1400995) (lf 9298059818845317169180) (lf 1400995) (lf 1400995)) (node (lf 12953575601) (lf 16845438984) (lf 12953575601) (lf 12953575601)) (node (lf 13429720636300764741676) (lf 8707610890496253411364) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 138549740724348) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 17047027838) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1826959) (lf 1044926383417786406) (lf 1826959) (lf 1826959)) (lf 8121147449)) (node (node (lf 17043571204107) (lf 954875282128011340) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 9150593962542034059310) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 639585917635510280) (lf 1826971) (lf 1826971)) (lf 3293449)) (node (node (lf 12282159239) (lf 1117004865827602448) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 139650862661696) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 96766553096206) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 1368103) (lf 136349911810076) (lf 1368103) (lf 1368103)) (node (lf 116561924391109) (lf 16845471756) (lf 116561924391109) (lf 116561924391109)) (node (lf 140203773485231) (lf 7674728331454972461094) (lf 140203773485231) (lf 140203773485231)) (lf 98966985670672))) (node (node (node (lf 10134610055) (lf 810743601377476654) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510375) (lf 109962706092076) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430150867) (lf 1062946279485440048) (lf 14430150867) (lf 14430150867)) (lf 2056435)) (node (node (lf 9346855575561) (lf 15033720928) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 9150503893848021368884) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241755165) (lf 6493920523659648335884) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 1269907) (lf 1008898685977493532) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 138552156323916) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 792714902036152340) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 97318121824421) (lf 9150395795362336374814) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399365) (lf 936833944174329870) (lf 14027399365) (lf 14027399365)) (node (lf 66528305913909) (lf 130853695766576) (lf 66528305913909) (lf 66528305913909)) (lf 138546787147792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144003926019784732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 9372062969021915398174) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 1107970730417373204) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826975031351) (lf 135253084520516) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13490266249) (lf 1116991671687995444) (lf 13490266249) (lf 13490266249)) (node (lf 1369129474381414416) (lf 98967723868206) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 9003002017000365523092) (lf 13959913552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555359906676926)) (node (node (lf 14161207443) (lf 1144001175226662928) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 117659958689846) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101321431) (lf 9002803818478277361676) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 8264961085922410414108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 139654889193596) (lf 12819292335) (lf 12819292335)) (node (lf 128108541313192) (lf 96767089967126) (lf 128108541313192) (lf 128108541313192)) (lf 3260777))) (node (node (node (lf 4630585349) (lf 1144003926154002462) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 12215189558) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 1044925283906158628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140204310323383)) (node (node (lf 81000834017453136196747268) (lf 1144014369366499382) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16308936883) (lf 7822338317239982850094) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 16846340214) (lf 778315) (lf 778315)) (lf 3252619)) (node (node (lf 30238650327059) (lf 1135002771930857488) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 9150539929242110165056) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 6493929531958414721038) (lf 942183) (lf 942183)) (lf 3424565)) (node (node (lf 55528894341157) (lf 112160655638556) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 698139315498287116) (lf 614467) (lf 614467)) (node (lf 139104127393965) (lf 8781442902787499622436) (lf 139104127393965) (lf 139104127393965)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 810742501865848876) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 9371729710346070769708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1130534359494672422) (lf 53331750395977) (lf 53331750395977)) (lf 8121032761)) (node (node (lf 25840603766799) (lf 1117004865827602499) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573477) (lf 138550143057966) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 792708304966385672) (lf 2056395) (lf 2056395)) (lf 3244301)) (node (node (lf 118209782210711) (lf 14362001424) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 123158724870216) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 936826793187803150) (lf 7852564517) (lf 7852564517)) (lf 3440961)) (node (node (lf 10847144907794593103878) (lf 7084324430306089467934) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116561924366468) (lf 1071941932861472780) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040911023) (lf 135251071254566) (lf 16040911023) (lf 16040911023)) (lf 109962102112272))) (node (node (node (lf 1237127) (lf 918829992434565166) (lf 1237127) (lf 1237127)) (node (lf 96218744414351) (lf 8265060173910305767468) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 138002668585016) (lf 14430134419) (lf 14430134419)) (lf 114852565098911132447113276)) (node (node (lf 44531361898505) (lf 16644333688) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 9150593965840568942644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980386013) (lf 6493929530858903093260) (lf 16980386013) (lf 16980386013)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 7379472334386467536924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9298023808193998979228) (lf 9371954912317672259668) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2023655) (lf 9002803822876323872788) (lf 2023655) (lf 2023655)) (lf 3408215)) (node (node (lf 128104984289447) (lf 9150449838557864919070) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399305) (lf 1044920335231418382) (lf 14027399305) (lf 14027399305)) (node (lf 136905641320629) (lf 936856480001851448) (lf 136905641320629) (lf 136905641320629)) (lf 92369916755996)))) (node (node (node (node (lf 1335429) (lf 783715955963707422) (lf 1335429) (lf 1335429)) (node (lf 15771984011) (lf 864785697729937452) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 882790749182656534) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775538391) (lf 135253889826896) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9597722763) (lf 864791188510081078) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766697) (lf 8264961095818015064110) (lf 106114751766697) (lf 106114751766697)) (node (lf 1540282755446358038) (lf 1130533262801600592) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 8523849793)) (node (node (lf 46732801187861) (lf 109962437656592) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732695606) (lf 9371954895824997842998) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 17114587351) (lf 7674728317161321299980) (lf 17114587351) (lf 17114587351)) (lf 3440941)) (node (node (lf 1581213) (lf 8265006121918684200988) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 738675560167014408) (lf 17114325167) (lf 17114325167)) (node (lf 15906726091) (lf 10066788374) (lf 15906726091) (lf 15906726091)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 98967322124340) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 13423149128) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712331) (lf 1107975678689460260) (lf 1712331) (lf 1712331)) (lf 9372063017957968232630)) (node (node (lf 112711552966797) (lf 963875884313002048) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 9371864819434403758126) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 1130537662727225452) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 47832447049751) (lf 12214255632) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 117660629778496) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 90169483231246) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 99517413531813) (lf 8265096193911231774748) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 747682759690207244) (lf 55530505183301) (lf 55530505183301)) (node (lf 138554371571884) (lf 1062939679261130788) (lf 138554371571884) (lf 138554371571884)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 954857689941966892) (lf 1543577607) (lf 1543577607)) (node (lf 26941189316623) (lf 7379517379178834346028) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513254010118275088) (lf 96765278093360) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16712122600)) (node (node (lf 96217938911371) (lf 14228414548) (lf 96217938911371) (lf 96217938911371)) (node (lf 846776247694688404) (lf 9372080992216517935150) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321749) (lf 114358336749576) (lf 6510321749) (lf 6510321749)) (lf 3408145)) (node (node (lf 1237129) (lf 17046683664) (lf 1237129) (lf 1237129)) (node (lf 8389107757) (lf 8265096220299510841420) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 8560172033800502018062) (lf 7986815079) (lf 7986815079)) (lf 3195205)) (node (node (lf 127005338443943) (lf 9150359766565317345310) (lf 127005338443943) (lf 127005338443943)) (node (lf 1892567) (lf 738675560569667598) (lf 1892567) (lf 1892567)) (node (lf 16443662547) (lf 1071953475719856176) (lf 16443662547) (lf 16443662547)) (lf 123156241842192))) (node (node (node (lf 40133315338245) (lf 1116988376039227438) (lf 40133315338245) (lf 40133315338245)) (node (lf 8781505959783715651750) (lf 9371864818334892130348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879364) (lf 138004682096696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1139548161054703836)) (node (node (lf 44533509398541) (lf 17046986878) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617327796375) (lf 138550545711156) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 6493992581253686394892) (lf 14832803997) (lf 14832803997)) (lf 3473695)) (node (node (lf 10537312397) (lf 94568469331996) (lf 10537312397) (lf 10537312397)) (node (lf 4362592287) (lf 123159664394326) (lf 4362592287) (lf 4362592287)) (node (lf 66527500738633) (lf 7674728321559367811092) (lf 66527500738633) (lf 66527500738633)) (lf 3391835)) (node (node (lf 128104447385737) (lf 9150503881753393463326) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1071941932995690510) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104933028021) (lf 1071971067906097208) (lf 139104933028021) (lf 139104933028021)) (lf 819744752848519196)))) (node (node (node (node (lf 1204363) (lf 918823944785068062) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 11544100908) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 1130531059885998102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140204444672183) (lf 134155988795496) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7453250302387237781643) (lf 1008906383028650038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995944616) (lf 7527136368864564609070) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430134423) (lf 1130538760359821392) (lf 14430134423) (lf 14430134423)) (lf 8389599329)) (node (node (lf 10537312389) (lf 918828887084204048) (lf 10537312389) (lf 10537312389)) (node (lf 1007679) (lf 109964048269376) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 114358605185036) (lf 17114587295) (lf 17114587295)) (lf 3408175)) (node (node (lf 303139) (lf 9371810766343270563868) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 882790748243132424) (lf 4362592313) (lf 4362592313)) (node (lf 9224444023324234301610) (lf 8560226081394077073430) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 116559508168788) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 15033761888) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730767) (lf 936839992360697894) (lf 16040730767) (lf 16040730767)) (lf 2039929)) (node (node (lf 918828892453707914) (lf 1135012667535679552) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412517) (lf 8265105211006091182126) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 7231754255613330292744) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 14429642899) (lf 1008916274136809488) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 9298167925027583557696) (lf 2056363) (lf 2056363)) (node (lf 133056612319394) (lf 91268994875406) (lf 133056612319394) (lf 133056612319394)) (lf 3309881)) (node (node (lf 810742502202319010) (lf 123155772080156) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 97926681115941660810297348) (lf 85221546852364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13503584176538450182190) (lf 7674638259462424887334) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 89620801110032))) (node (node (node (lf 2617434119) (lf 1135001675037114412) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 8265006130714777223212) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 11812429872) (lf 123709085556937) (lf 123709085556937)) (lf 1007731)) (node (node (lf 10671480967) (lf 1144030864524427348) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319459988) (lf 105565196386356) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241820749) (lf 6493893502061884063756) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 123158993305676) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631)) (lf 3375437)) (node (node (lf 127005875364007) (lf 95668115193886) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 85221681070094) (lf 57729796874309) (lf 57729796874309)) (node (lf 16309182643) (lf 107763951239216) (lf 16309182643) (lf 16309182643)) (lf 548880))) (node (node (node (lf 1188989884648439812) (lf 1144009973803499566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 117659287601196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 16845930564) (lf 134704470319301) (lf 134704470319301)) (lf 9335178535360133824700)) (node (node (lf 10035389090457605750796) (lf 1144052854756982908) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135801968320663) (lf 9150449851752004452406) (lf 135801968320663) (lf 135801968320663)) (node (lf 9298167940976408625308) (lf 6494001588452941152268) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 7822203199355556839452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 139652339056726) (lf 8523341879) (lf 8523341879)) (node (lf 1621361843598311496) (lf 6493992586751244533782) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3408225)) (node (node (lf 8560081976655523119240) (lf 9371909846634584522782) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772262603) (lf 747682760227078164) (lf 15772262603) (lf 15772262603)) (node (lf 1135043461982863540) (lf 114362363281476) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918820090991370268))))) (node (node (node (node (node (lf 155655) (lf 1116982328255512604) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 138549069316126) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1044920335634071572) (lf 1679437) (lf 1679437)) (node (lf 69827109511223) (lf 129755526299716) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11342520453) (lf 12080021539) (lf 11342520453) (lf 11342520453)) (node (lf 35737416605713) (lf 138550008840236) (lf 35737416605713) (lf 35737416605713)) (node (lf 990909030104334484) (lf 1071964473856475204) (lf 990909030104334484) (lf 990909030104334484)) (lf 1148555360443678942)) (node (node (lf 12013707411) (lf 1144000075715018768) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 112162400469046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 7674638245168773726220) (lf 8523604055) (lf 8523604055)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 9150395794262824747036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 9372081019704308629600) (lf 12953575599) (lf 12953575599)) (node (lf 136904835670185) (lf 91269531746326) (lf 136904835670185) (lf 136904835670185)) (lf 3178857))) (node (node (node (lf 872488965) (lf 10603749406) (lf 872488965) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 12080971828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 90170355810340) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204310421687) (lf 9076897093423981297774) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 42334217707533) (lf 1135007172595253302) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 9298023799943902789678) (lf 3691405331) (lf 3691405331)) (node (lf 761931) (lf 16846274670) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 14295670933) (lf 900815587817930768) (lf 14295670933) (lf 14295670933)) (node (lf 1548459) (lf 9371864829330008408128) (lf 1548459) (lf 1548459)) (node (lf 123709958095056) (lf 135249326424076) (lf 123709958095056) (lf 123709958095056)) (lf 3244337)) (node (node (lf 1466531) (lf 9371846795140289593372) (lf 1466531) (lf 1466531)) (node (lf 12953559217) (lf 1044920334828765192) (lf 12953559217) (lf 12953559217)) (node (lf 139104127639757) (lf 792723698129174564) (lf 139104127639757) (lf 139104127639757)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 138549740404803) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 7527055302971760164908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1958031) (lf 1130531060959739942) (lf 1958031) (lf 1958031)) (lf 66528440295481)) (node (node (lf 25839664226315) (lf 1008918477656555596) (lf 25839664226315) (lf 25839664226315)) (node (lf 93089501971846011145191444) (lf 9298167915131978907694) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728715) (lf 7674485120582419595272) (lf 1728715) (lf 1728715)) (lf 3326217)) (node (node (lf 14429642887) (lf 1135019264605519888) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 9298276011418640646208) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 8707655914397899292686) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 56628540203047) (lf 138548935098396) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284611965060) (lf 1044920335097200652) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040943791) (lf 107763280150566) (lf 16040943791) (lf 16040943791)) (lf 100066497314832))) (node (node (node (lf 11208351879) (lf 819750800632234030) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155303) (lf 9371846803936382615596) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 1071953478740197424) (lf 16309199059) (lf 16309199059)) (lf 2056427)) (node (node (lf 26939175854093) (lf 15033172035) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508503) (lf 116560312827956) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369885) (lf 666609714423037964) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 1269899) (lf 11275567132) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 139651667968076) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 7231916391796985692180) (lf 16577847527) (lf 16577847527)) (lf 3424597)) (node (node (lf 92919941079177) (lf 100066161770526) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012101) (lf 1130517865209397262) (lf 15638012101) (lf 15638012101)) (node (lf 68727329169461) (lf 134152230699056) (lf 68727329169461) (lf 68727329169461)) (lf 139648916504592)))) (node (node (node (node (lf 1106053) (lf 1144000075715338268) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 9372080983420424912926) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 738675561106538518) (lf 59928820162629) (lf 59928820162629)) (node (lf 113039213253971786519461942) (lf 127557308317776) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 900812293645844612) (lf 1135006073083625524) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524526761) (lf 9150395804158429397038) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653250196) (lf 13959651408) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 94569274638352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 123157516910646) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 882782497342423052) (lf 1843423) (lf 1843423)) (lf 3326247)) (node (node (lf 1302685) (lf 100066027552796) (lf 1302685) (lf 1302685)) (node (lf 12819292319) (lf 698134917183275016) (lf 12819292319) (lf 12819292319)) (node (lf 1117020816129196200) (lf 8707655918795945803798) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 1144001175226966046) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1116992774421282870) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1062939682415673380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140204310192311)) (node (node (lf 112711552835723) (lf 900825489529700416) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 8265060175009817395246) (lf 12282388627) (lf 12282388627)) (node (lf 680011) (lf 1071984265065775208) (lf 680011) (lf 680011)) (lf 3260675)) (node (node (lf 47830836371475) (lf 1144009971319816208) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 9298113881832055013440) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 7674521152677973508110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522869)) (node (node (lf 10773132750418740527108) (lf 9150503880653881835548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 666609718919331852) (lf 680003) (lf 680003)) (node (lf 138554371817676) (lf 9002803831672416895012) (lf 138554371817676) (lf 138554371817676)) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 819749701120606252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 7527082324569524437036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388905489) (lf 1098969578946330662) (lf 44535388905489) (lf 44535388905489)) (lf 136905775554793)) (node (node (lf 25840603750411) (lf 1135019264605519939) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573461) (lf 139649654702126) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 7674638242969750470664) (lf 1663131) (lf 1663131)) (lf 3244303)) (node (node (lf 7896026205551422750854) (lf 15033171984) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 136352864600136) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 9529917454) (lf 6778560549) (lf 6778560549)) (lf 3473729)) (node (node (lf 10847144912192639614982) (lf 7527046288075924013086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1761481) (lf 1107970729880502284) (lf 1761481) (lf 1761481)) (node (lf 17114718383) (lf 9076897053841562697766) (lf 17114718383) (lf 17114718383)) (lf 112155286593552))) (node (node (node (lf 1368199) (lf 954858789453594670) (lf 1368199) (lf 1368199)) (node (lf 131403384971431) (lf 112161729380396) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771796639890) (lf 1269816) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664527069)) (node (node (lf 44533509398543) (lf 16643981379) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 9298167918430513791028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304989) (lf 7231799293808627335180) (lf 15101304989) (lf 15101304989)) (lf 3359007)) (node (node (lf 10478164998020038606868) (lf 7527046286976412385308) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 882786895388934164) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 128104447402121) (lf 9371810767442782191646) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 1130531059349127182) (lf 15638012041) (lf 15638012041)) (node (lf 139104664576213) (lf 13153894456) (lf 139104664576213) (lf 139104664576213)) (lf 774708756574732316)))) (node (node (node (node (lf 1138823) (lf 810737553727979550) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 918828893258481708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 936833944711200790) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905775538359) (lf 8781695128555888640080) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11476770955) (lf 918834390481076278) (lf 11476770955) (lf 11476770955)) (node (lf 97318457409704) (lf 100067235512366) (lf 97318457409704) (lf 97318457409704)) (node (lf 12618104422856248672278) (lf 1071971070926241872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523817057)) (node (node (lf 10182981059645083369476) (lf 1376272) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499763) (lf 136351656640566) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 107761535320076) (lf 14967038111) (lf 14967038111)) (lf 3457325)) (node (node (lf 1843357) (lf 105563585773596) (lf 1843357) (lf 1843357)) (node (lf 17114325151) (lf 747682759421771784) (lf 17114325151) (lf 17114325151)) (node (lf 15906726059) (lf 7674728322658879438870) (lf 15906726059) (lf 15906726059)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 100066833752118) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 13691584588) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827025) (lf 792724804284579878) (lf 1827025) (lf 1827025)) (lf 9150697582724241866934)) (node (node (lf 774704907278172292) (lf 1008911880586788928) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579237) (lf 8265096203806836424750) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810643) (lf 5239505895649074839560) (lf 1810643) (lf 1810643)) (lf 3449251)) (node (node (lf 10256777044238822162438) (lf 1116992771199516688) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466523) (lf 9298122889031309770816) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 9076536752677232869390) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 95119098552453) (lf 116558702215196) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336097181701) (lf 792710503452598284) (lf 42336097181701) (lf 42336097181701)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 2617319431) (lf 1008900885470511148) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 8264961094718503436332) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432137) (lf 882802294390292528) (lf 14027432137) (lf 14027432137)) (lf 16712106216)) (node (node (lf 10671480971) (lf 14227767363) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319574692) (lf 8264961099116549947444) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321741) (lf 127552476479496) (lf 6510321741) (lf 6510321741)) (lf 3457297)) (node (node (lf 1220745) (lf 6641539521041959993372) (lf 1220745) (lf 1220745)) (node (lf 8389107741) (lf 116561923440716) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 114358739402766) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 100616656707719) (lf 9371720695450234617886) (lf 100616656707719) (lf 100616656707719)) (node (lf 1761415) (lf 747682759824424974) (lf 1761415) (lf 1761415)) (node (lf 16443662515) (lf 1098975073886732336) (lf 16443662515) (lf 16443662515)) (lf 123151745310736))) (node (node (node (lf 1188959098322862084) (lf 1116988373153112110) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8781442908838841073806) (lf 8265096202707324796972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544200348022960848916) (lf 936856485035114564) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1139548161054703804)) (node (node (lf 44533509398537) (lf 17046683715) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968418983) (lf 139650057355316) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 738667308461096972) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 14832345229) (lf 9150359765465805717532) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 9371954913417183887446) (lf 8523358271) (lf 8523358271)) (node (lf 1621361843598311524) (lf 107762072190996) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3539291)) (node (node (lf 128104984289417) (lf 116558836432926) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249731208) (lf 1130534357884059662) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905641074869) (lf 15570108472) (lf 136905641074869) (lf 136905641074869)) (lf 864780749122306076)))) (node (node (node (node (lf 1335435) (lf 954852741804097566) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1144008874627416108) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 1130534358420930582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905775440087) (lf 135255500439656) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7896071250339426730030) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 15570526312) (lf 16577716439) (lf 16577716439)) (lf 8389599297)) (node (node (lf 12147990677) (lf 11543085072) (lf 12147990677) (lf 12147990677)) (node (lf 417835) (lf 9150485886046581620800) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (lf 3457327)) (node (node (lf 319523) (lf 8265042150715703230492) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 936833943771676680) (lf 4362575929) (lf 4362575929)) (node (lf 1941613) (lf 8781587010278994346006) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 123156577935456) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1144037461929738336) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958091) (lf 1130517866820010022) (lf 1958091) (lf 1958091)) (lf 66528440393833)) (node (node (lf 7527046286980775231620) (lf 1144019869408149568) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 7674476113383164837896) (lf 1827027) (lf 1827027)) (lf 3178761)) (node (node (lf 10671546503) (lf 13422362640) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 9371954901322555981888) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 792711603501269006) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 774711505958748292) (lf 9150593952646429409308) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943859833552900) (lf 882790748511567884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1648378493627318318) (lf 8707655927592038826022) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 11275624464))) (node (node (node (lf 9597689991) (lf 1135001672419401772) (lf 9597689991) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 105564659515436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329734856) (lf 16845766704) (lf 123159329734856) (lf 123159329734856)) (lf 1007723)) (node (node (lf 11745222791) (lf 14362001443) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 9298023803242437673012) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 639588116658765836) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 221203) (lf 9150296715071022415900) (lf 221203) (lf 221203)) (node (lf 16980123837) (lf 9298167931624653324364) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 135249460641806) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 8486285992611741450374) (lf 9150368773764572102686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 137998239203342) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224480056519836713138) (lf 114361021104176) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 136350381572112))) (node (node (node (lf 1188989885118226438) (lf 1144009971319988270) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 134704470319253) (lf 1044942876092203076) (lf 134704470319253) (lf 134704470319253)) (lf 2089087)) (node (node (lf 10035389090457605750792) (lf 1144052852273938499) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 855784546461073558) (lf 9298023804341949300790) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 91268860657676) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 1302559) (lf 8264925057125391384604) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 136354475212896) (lf 4228243487) (lf 4228243487)) (node (lf 1621361843598295112) (lf 7674584207470803320854) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3473761)) (node (node (lf 1044928033423917192) (lf 123155906297886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 792714906532446228) (lf 13758980235) (lf 13758980235)) (node (lf 1117027414004367540) (lf 8707800059272789360708) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 954852741669879836))))) (node (node (node (node (node (lf 286727) (lf 1116978477548462108) (lf 286727) (lf 286727)) (node (lf 3154468875) (lf 139648580960286) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921925) (lf 1071941933398343700) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528440148023) (lf 130855037943876) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13490004101) (lf 12080930868) (lf 13490004101) (lf 13490004101)) (node (lf 1369129474381430828) (lf 139649520484396) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653364884) (lf 1098986071620747332) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1148555360443678910)) (node (node (lf 14161191059) (lf 918821190502694928) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 9150503894947532996662) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 96766418878476) (lf 6376054815) (lf 6376054815)) (lf 3227943)) (node (node (lf 86441664369572064459407374) (lf 7084369465202851627036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 138555109113976) (lf 12953575583) (lf 12953575583)) (node (lf 136355080093896) (lf 792716001547780118) (lf 136355080093896) (lf 136355080093896)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 1134996726899245086) (lf 1409359877) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 918834390816620598) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 882795697320525860) (lf 130306155323533) (lf 130306155323533)) (lf 135805995245751)) (node (node (lf 42334217805837) (lf 1135007169977540662) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 109962840309806) (lf 12282405043) (lf 12282405043)) (node (lf 1007709) (lf 16375832692) (lf 1007709) (lf 1007709)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 918829986595848208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 8265096213702441074752) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 6493920524759159963662) (lf 843877) (lf 843877)) (lf 3309873)) (node (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 1071941932593037320) (lf 106115624304816) (lf 106115624304816)) (node (lf 139104127639725) (lf 96768029491236) (lf 139104127639725) (lf 139104127639725)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 139649252352126) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 8264925065921484406828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 1130533259983028262) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 8121131065)) (node (node (lf 17043571204103) (lf 13691543628) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593337364) (lf 9371954891426951331886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 78074452492296) (lf 2056403) (lf 2056403)) (lf 3178765)) (node (node (lf 14429905047) (lf 1144026463994478608) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 112163608428616) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 8781442890692871716878) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 10846928735012479320070) (lf 139648446742556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112163609419908) (lf 1062934733606715404) (lf 112163609419908) (lf 112163609419908)) (node (lf 17114718439) (lf 114360350015526) (lf 17114718439) (lf 17114718439)) (lf 100060054863888))) (node (node (node (lf 1171591) (lf 819750794189783086) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 7822338316140471222316) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 107762541953080) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 44531361898509) (lf 1135030262339436640) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 7231790286609372577804) (lf 15101305045) (lf 15101305045)) (lf 3473693)) (node (node (lf 1286173) (lf 1144006674798854172) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 117661971955796) (lf 16980091053) (lf 16980091053)) (node (lf 1958119) (lf 96766955749396) (lf 1958119) (lf 1958119)) (lf 3539285)) (node (node (lf 128104447402149) (lf 9150404802561591132190) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495625) (lf 10403037198) (lf 13490495625) (lf 13490495625)) (node (lf 139104933028083) (lf 135251742343216) (lf 139104933028083) (lf 139104933028083)) (lf 139646432993296)))) (node (node (node (node (lf 1138821) (lf 92369916772382) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 783720904437121068) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 747682760361295894) (lf 44535388872717) (lf 44535388872717)) (node (lf 113039213253971785714155574) (lf 129756331606096) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1138699) (lf 1144013272338382900) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 7379517380278345973806) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 1044949473161969744) (lf 1761367) (lf 1761367)) (lf 8523849849)) (node (node (lf 1220629) (lf 95668786282512) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331252) (lf 9150593966940080570422) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17114603743) (lf 9395699724) (lf 17114603743) (lf 17114603743)) (lf 3375405)) (node (node (lf 1581215) (lf 9150404801462079504412) (lf 1581215) (lf 1581215)) (node (lf 17114325175) (lf 698136016694919176) (lf 17114325175) (lf 17114325175)) (node (lf 7449976939) (lf 9076590800270807924758) (lf 7449976939) (lf 7449976939)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 94569275613228) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1008911880922333248) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1071946881670430756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9372063017957968363734)) (node (node (lf 95118293049477) (lf 918839888039215168) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 112161863598126) (lf 16308953267) (lf 16308953267)) (node (lf 1007699) (lf 1130534363923857512) (lf 1007699) (lf 1007699)) (lf 3285391)) (node (node (lf 30238650327047) (lf 12080021520) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 9371900858127027437632) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 82472901722126) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 10773348923200854310916) (lf 9298077833243826683932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 698140415009931276) (lf 1613893) (lf 1613893)) (node (lf 138554371817644) (lf 936838887815708708) (lf 138554371817644) (lf 138554371817644)) (lf 3539325))) (node (node (node (lf 1105927) (lf 864785697394393132) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 1107976778201088038) (lf 53331750395921) (lf 53331750395921)) (lf 16712122612)) (node (node (lf 25840603750407) (lf 1144026466477916236) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702859460773) (lf 9298276001523035996206) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956932425629850) (lf 96766150443016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293455)) (node (node (lf 1237141) (lf 16643981328) (lf 1237141) (lf 1237141)) (node (lf 8389107765) (lf 138551887888456) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 7674728318260832927758) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 100617059377319) (lf 8264916051025648255006) (lf 100617059377319) (lf 100617059377319)) (node (lf 1892553) (lf 698140415144149006) (lf 1892553) (lf 1892553)) (node (lf 1144045712696983726) (lf 11811618864) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 112161125400592))) (node (node (node (lf 1122313) (lf 1008901984982138926) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 9150503889449974857772) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 2056248) (lf 1744981) (lf 1744981)) (lf 139104664527037)) (node (node (lf 26939175837705) (lf 16912769148) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 9371954894725486215220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 82472767504396) (lf 14832804045) (lf 14832804045)) (lf 3408159)) (node (node (lf 10478164998020038606860) (lf 7895981168451274506268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 138552693194836) (lf 4362592311) (lf 4362592311)) (node (lf 1892519) (lf 936830091722686484) (lf 1892519) (lf 1892519)) (lf 3539287)) (node (node (lf 97318121808009) (lf 109961766567966) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 1062934733740933134) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104664576181) (lf 13959299128) (lf 139104664576181) (lf 139104664576181)) (lf 783715955829489692)))) (node (node (node (node (lf 1204359) (lf 819744752982736926) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 954857690277511212) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 10403102742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140204444672231) (lf 9076870055333542608976) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13624254603) (lf 954863187500105782) (lf 13624254603) (lf 13624254603)) (node (lf 105564995961004) (lf 9150404811357684154414) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672278) (lf 1130534362313244752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523817025)) (node (node (lf 12147925139) (lf 783720896249823248) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 138550679928886) (lf 499755) (lf 499755)) (node (lf 2089183) (lf 8707745985290935238668) (lf 2089183) (lf 2089183)) (lf 3506477)) (node (node (lf 1843393) (lf 9150449837458353291292) (lf 1843393) (lf 1843393)) (node (lf 9371810785588483047582) (lf 792718755695558664) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040943819) (lf 107762206408726) (lf 16040943819) (lf 16040943819)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 105564391891008) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 14228455508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958097) (lf 882796796832153638) (lf 1958097) (lf 1958097)) (lf 9372063017957162926262)) (node (node (lf 918820095354028164) (lf 12886237248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638579221) (lf 116559910174766) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810635) (lf 6493884492663606050824) (lf 1810635) (lf 1810635)) (lf 3482023)) (node (node (lf 10671546515) (lf 12885426192) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 123158187999296) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 6494001589552452780046) (lf 1925283) (lf 1925283)) (lf 3211577)) (node (node (lf 99517145063557) (lf 9298113862040845713436) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412128261) (lf 792718755963994124) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826438324271) (lf 8781587017975575740452) (lf 69826438324271) (lf 69826438324271)) (lf 3506559))) (node (node (node (lf 1543626759) (lf 11544059948) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 100067101294636) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206733) (lf 936845489918836784) (lf 15101206733) (lf 15101206733)) (lf 1024123)) (node (node (lf 11745222795) (lf 1117009263874179139) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574676) (lf 100067638165556) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389402717) (lf 130851011411976) (lf 8389402717) (lf 8389402717)) (lf 3358995)) (node (node (lf 10067542152) (lf 7084261378811794538524) (lf 10067542152) (lf 10067542152)) (node (lf 12953559221) (lf 9150539935839179931724) (lf 12953559221) (lf 12953559221)) (node (lf 7986864231) (lf 9076734911060837531662) (lf 7986864231) (lf 7986864231)) (lf 3293509)) (node (node (lf 127005875314855) (lf 7084333437505344225310) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200129670) (lf 792718756098211854) (lf 126458200129670) (lf 126458200129670)) (node (lf 16577880275) (lf 1107982273275691056) (lf 16577880275) (lf 16577880275)) (lf 286736))) (node (node (node (lf 9740205138888510980100) (lf 1135002774548742190) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651726) (lf 116559775957036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308438262509879316) (lf 13154607172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1139548161054572732)) (node (node (lf 10035244958226898321416) (lf 1135043456478969976) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105015642742935) (lf 8265006136212335362102) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 8707601870102859120652) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 14832607389) (lf 9371720694350722990108) (lf 14832607389) (lf 14832607389)) (node (lf 4228309039) (lf 136353804124246) (lf 4228309039) (lf 4228309039)) (node (lf 1621353597059760200) (lf 114359142055956) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3318163)) (node (node (lf 792726454291169416) (lf 9371900839435329765406) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 698140415546802196) (lf 1663051) (lf 1663051)) (node (lf 139104664330421) (lf 16375513144) (lf 139104664330421) (lf 139104664330421)) (lf 864776894858919964)))) (node (node (node (node (lf 1335443) (lf 963859941058854942) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 864786797241565230) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 1130538756467507222) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905775440055) (lf 134156257230956) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 24740957888523) (lf 12214362166) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 8265006131814288850990) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 16846225512) (lf 16577650839) (lf 16577650839)) (lf 8389402689)) (node (node (lf 14295474325) (lf 1116987273641295888) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558540946620442) (lf 7822338327135587500096) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348688) (lf 129751768203276) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506479)) (node (node (lf 1351843) (lf 109961632350236) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 10402988040) (lf 4362543153) (lf 4362543153)) (node (lf 59930162339885) (lf 135249997512726) (lf 59930162339885) (lf 59930162339885)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1376419) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 16644374648) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663119) (lf 11141341222) (lf 1663119) (lf 1663119)) (lf 66528440393785)) (node (node (lf 918828892453707908) (lf 1144019866924638272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864357) (lf 9371909855430677545006) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 76974940848136) (lf 1827019) (lf 1827019)) (lf 3211529)) (node (node (lf 12282224791) (lf 954875276826345488) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 136352327729216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 7231916388498450808846) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 810740302977712260) (lf 9298167905236374257692) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747322053) (lf 936833944040112140) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503584176538450182190) (lf 9076590809066900946982) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 94568939094032))) (node (node (node (lf 11208302727) (lf 1144008874291871788) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169894) (lf 9298023798844391161900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 1044931880975925296) (lf 1728595) (lf 1728595)) (lf 2072827)) (node (node (lf 11745353871) (lf 14362632278) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796967) (lf 109963242962996) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 7674485122781442850828) (lf 6241820701) (lf 6241820701)) (lf 3293463)) (node (node (lf 1286299) (lf 9297870667660967264284) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 9371954907919625748556) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 6493992585651732906004) (lf 16577798375) (lf 16577798375)) (lf 3457357)) (node (node (lf 8486322021408760414342) (lf 9371729702649489375262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 882790748645785614) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007157) (lf 8707800048277673082928) (lf 2007157) (lf 2007157)) (lf 136347495456784))) (node (node (node (lf 1188989885118226436) (lf 819754099167117364) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 35737416622125) (lf 9298167914032467279916) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 1130531062973005892) (lf 134705007206597) (lf 134705007206597)) (lf 8523800687)) (node (node (lf 10035389090457605734408) (lf 900805692213133328) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1107989974220161190) (lf 9371810780636921724982) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 8707610877302113878028) (lf 6510338135) (lf 6510338135)) (lf 3309861)) (node (node (lf 10551816850382935736334) (lf 95667980976156) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 138553498501216) (lf 8523341871) (lf 8523341871)) (node (lf 136904835915977) (lf 8707601875600417259542) (lf 136904835915977) (lf 136904835915977)) (lf 3514795)) (node (node (lf 1044931881915957384) (lf 9298167906335885885470) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1925323) (lf 882790749048438804) (lf 1925323) (lf 1925323)) (node (lf 1135041812513849524) (lf 8781587035567761784900) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1008895937198424092))))))
set_option maxRecDepth 524288 in
private def p28174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11541f482351ce2077417d81e3075e0274028806f009e053c09c8d5d009a2fd401081650136082c14b81930ca6098e48f89ad014a25d211ac56f009e34a41eb83e9086e10cc4d1843914ca0bcc0e782fb075e01c404e805100de013c0a781391aba2fd41318d5b0d662f9c5f48d3304ca08d41d2829a84c7098c0d08beb17da026c1328021074a013411a829a94cb15bc02789a30342077c1488a649a53268c04e804f1a52051c7384d29879a051c6a34bf59ab219146a6468d8cc21a325f7c7990e71002607780f100120b74029805500a2013c3808d891b061b2c738470180a601443804bd9833e012c01049a188c6133a3cbc3cb08aa0f22004c2dd01e20154028804f001239c46e382dd1a751b6627484e70795002602a80f10012371c304c05500a234ba004c0ef01e201440048d5504ce37722ddc7a70db102ae3d2879680130b7402781a10ade077c05580ef00a2182413381eb00122fac5f685bb1aa51e0621984350936133a004c2dd009e15bc04e80ef01561824133814f00a201bc219843502ee35141eb8421093600245ee8bdb099d00262b7804f00de014404e82dd015603bc304826702ee0f5c24f80090c8a3572004c051013a01c407780ab0c1209a4133856f029e0b7402781a103be078c219843500de05dc6a2842107ae126c2df849f049e00244d045bf97ea2fcc26740098aa200243c04177886a10cc0d0856f03be0a44133814f08b20f8c5ef8be10b7e0424085813704ca133c0bb8198934310d421981a10ade077c0f5828d0522099c0a7809d0282126c1e68d4508422f6422e81950ca6247c4d04bd988ae108c0cc8bef12cd1e0600380011a5234d4352c543057a15e40d88e550f0d1826027856f00a210e469f8bd917ae16ee1f183d7086610d424d84cf0843148c210845c8aaf012c1e340098aae0024003853d0b1e15e43c286a50f021e5c29686090b751d5e3bb8756815702ac16e8ddf01e201540278e711b8d377e16e80ab1bbd39563d386fa9bbf0154028804f1a7739c4697c4391a752696082833e815702ac16e80f100a6015402889a514ca1b2c380c4391a5d1ace2a88541000e000472a8579014a1e3c0d786b30e0129964d28a6501e201540288dc71b77099c6aa4a65934a02745328d47829e0ebc02a805100de013c21984391a7635160d082630ade077c1eb81e3027601340108d4382ca026a532c14f134a0274532816101be04dc1d7805500a201bc02784331a7616fe0d082630b7e026c0f1804d0041299622c809d0332057c02a8051009e10cc21c8435079a0534084810b12ce12e40bb8d3b04cb0994131833e934b03bc0788ddd134703bc02884391a85267605180a512e5259e267832902f51b2e69682671b0516fe0d08e62815703bc0788071013a268c05580a30b7d1b1e27483f908ae10b22dfc38505ba014c02a8051009e16fc36589670d8e065c4ce8a6a92cf0e144b38ddd08aa298a4cec691074e0d74538496b8d222a12365c05100a616fc1c282dd00aa013c36586c71ce629ca365c3850d96259e1ac82090486067c4b38c5918ae35046c48dbb067e035c2b7810903be06d4010496784121bb621c8e848d970e147458e7314c91aae73d86ec8b7f0a3c1488a1a8157268c07780f100e2064c055899d080a104c3558ddd03261aac1c280510b7d1b1e1c28e6e8d570a3c14889608157064c4d1818f070a03bc078807112ce02ac202841312d601440298967070a0b7402a804f079a16fc62c8c571a8236246dd8ddf029a09ac084833f06ba0d642d945bf887210dc6a28277042208242d840ab81e2259c0c989a3070a03bc03880090006000405586c70d961a9435587970eaa0ee429385290b7e25ae737896a8b7f01444b38ddd0326093c74685cd0b7e10e46a349a381de03c403880a1014a26944cece87070a065c0c98e8f133a1a441d3835d13453a3e7438ddd032611544d549a5870a064c7478e7313493a3e0c98e871d1a173428b83851d113a364d88e8b88aa3772744c6610d153a1e148819312c9259e1488385032639cc4b34e85886e09da741c66103c215a42b6868c9d0306840f04e7f86b20a4c1d34e7d84120a3413b4e7b8f661de273cc1190246008273bc0df041209da73ac4ef090939ce33085170b9a1a2a738c1a10ade0782737c359074d39b63aa8e6b8f3e1b2a72ac5511ca91b6e3cc86da8f271e7c3c9472d8ba217e235dc6bb0e5939a627583631ccf197c33c4e658f4e1d4a731c56f03bd39863bc87698f661da23b6c6e30ef51c463d587108d6b1ad43b64e5f85220e9a72ec7570eee1bfa72dc58507e9396639587a30dc9395e2c286528d0f19843434e55801200042a083b90af21d4c3d387869ca708241394e518abe161a3d6c6b90f59393e2b286309c9b0ccc13d4e4b8346069419f4e49927a0a145314e478cbe0d9c2d5867a9c8b0dbc71a46b78d6e1b5407d4e438e921b8e3d586e29c8306cc1af82428e531eac3944e3f88c211da71ec461092938ee1538e3984120d7c19f4e3782b213940b64e35853e0bba719c7a50e051c763ce871c8e331ecc38c4e3188c6121a3d4c7ab0f5138be3a38e2d8f661bb237ac77f0de91ec63d987b09c570d7c12246b98d721ba2714c159014205bc537c0fb12871b8c3d586d2923f250c53780a3123d250e05080a71285389e2cd8339099d) (q (ReplayFast.packedGroup 6 0xc7a081c6d70205002e356800a8d471a8c00546b18d62002a6d7c6631b5d06be2a381ae99cf00cc673468b82c21a2a365c65f0d9508d62b18234821b058c08645dd8cc6177210ac1a304291a1633086848d13198434441dd834207720bdc15f02f507060cf81c0837f067c0df41bb833e06ea0dec19f0379166e332859a8cef197c33b46758cbe19d2339c65f0ce50ac60d282b0831705840c5467b8cbe19ea768c5171da939c62b58ed0935b0e3c4d640bf8cc202fa723c06d1ce116f627a8e468a5310941e34137826e0082126c5290b79091e123832504993bbe25b84469ddb1a6457a4eeb803602d271dc5910b591dfe1c58e3a8dd31ba418f877f0e851c363a2870c9a8b067412a8d449dd315942c8853a9dcf1dec3b1c7ab0ec53b96015807a9dc705f40cc4ee19c860e821ddc3a9077507360ce81cc9d6f06742aa8eb683c301a40d082fb03c13b7e013807a8d87035c010431386261b0a76ec4e70a493a5e0ce8e9686271ddc39d83129db7159c1eb4ed98aaa3a7276bc5410aa215da6facdf50d893b562e684349d5714f42bb449d893a3aaa769c07504421b0c14487770e4d1c0e38187a50d7a01d2221c443099d3b46035849f07ad3b3e074807485b7016c16d4ecd8ac2161a3c8c7a70f213b2e1fc84ce8e6b0b8c39a807e9d9308842a284131d613b1e39082888f3716f438687450f351cf63d9873d063d3b162e0853a9d3b067474e4ec38a1a1492760c5d10c5d3afe1b182d29d7b016c2ad82da9cc706847314ea19d421c32246c6210605122624484b509193aee1ac82428e431c843814eb9864a09c275bc2e103993ab60228eac9d6b0fe4223407f833a01fa759c28314413ac62c785a29d5f01141f28ead88520f1a755c499099d3aa628884ce82e705cc02080b69d4f184429d4ea58baa0cfa189c39f06253a8e17a82f9067d3a562b08e949d431d143d041df8342077a74fc3e50b1518362b0858a80ef183403b4d9d833a015403fc55b1b3901f62c885b0800301f4000807e9d2b0f942c34d479d2a16b23a9c6e30ddd183e108833e8c1b351c3a9417982f2049a295c60f0a5618326bcc19d05c235e403e4e9d84a6072a748c04902ad1e3e748870c84771b143a2878f0aed08be11d822f067d3a6e25f842a9d3314d42e74e9784aa072a74ac5350bf134ee1f38d3a9d27118c2504e918e8a1e3c2ba4be98eee1b0a3ccc56b060b01841eb430386060cac182470983362fa236ec7070d9b1e7c36642db833a040417081cd026a1c243cc86dc85b30b6c19182d89cc701b47314e73872639ca747c3ef0b0d3a3625c84b3071e1a22745c61b00111c563ce87149d0f08141304e858b22173a73dc5d10bf539be1c582fc9c2f14e40104df39be6383270ac64b1ab137d63a2878e835f066c0178223035d37ce70886491bdd37c604980e08c6f17442fe46338c6614c431b4ddf834207862b681e08e671e8c3994dbb812602da6dbc16502be02da6d7c4650bb911fe23f8de08417068c10580209b3b0b8c0e64d9b803214ea6c4ce230c9237e26c1c2a7067d18fe31f8df49afb06842b4853a9af307346adce330d79354e03c86fb8df6351e3d386be8e4b1e7c3924d458aee072c71987848e431e943904d3f841209c23b2c7a30ec934ee01f83c89a6b14ec33185d7099d34ce2ae858887730ea41dc4ce7805e00dc6734d2f897613342164d2d833606ba5fac66317e934a61d4854107b60ee25fac5d3099d2fa615e8543006606c239ac3110e061e9439a4be18bee19da345c1410a2a062a05fc51b072a1a2a05dc0bb001e02fa532c44f01f5294e27783bf085926b633085130c5a1a224d1c38913131984308868892eb17b429d46798cc20e2428786890aca0d74275867912cf1644357441d8a1e1e2a20cc419094a10723c5c66107121a2a39cc4950d6a1bc2380cb3717021a4c5bf46cb89ea19e2359c3ff0cca145c2e0868b065a166a357c65f0cee1aa62e8853a8d4f1afc352c00b0d521a9a304c6610c221a2425e85dc88ff373c3228de6886b0e4c346423583ce162a026c543035d00261c78686800f013400480ef01e201c4029805500a2013c21a8d891a5a360c36581a10ade05dc0ee8d9b03c635f46c8864b000e11146ce40079b3615442a18d91000e000411a4435809a1c02210c47b08fe133a17bc51d033108d62bc87870f161aa435786fb0e7206bc189821707320a5a0bbc1a10ac607ac0ee404d809a03c402a8dc7009a182204dc3e9013315841eb404d82ee0bcc17b82fb0136013400480f100e201440a7813f1aaa15bc0d0804f000e0004133844503ba03840f581e302ca026421082351c2e36dc6bc8df31c2a154c3524235846a10866f78e0d0c8a384a11ac007000210846d78c6b1be2150c19f85510af20e943c382970d52085c11a4421800e00046bb8db51c1a0af42a183110362099672a873682ef026c02680f100a2013c6dd8e708137013407780f11bb901362b78051009e10e4026809b02ee39c211ac6fb035d05de027814707ae0f8c6a8409b809a268c028804f01360bcc0e784390ade051c09f83d708b20f8c5f08bdf04ca0e9414d83650331026e4d1856f009e06840ef828d009a10e40048071013a0144037814f086610d40bb83d714a6351424d80a1084226240af8966809b268c21c856f0342013c69483d70866) (ReplayFast.packedGroup 6 0x3ffc61182231fea10c401081a11eaa20ba7facc230446058c0b28ff70822104c62b8c55004206841e383f107de07ec4174c819ffe0cbc193833904923fd422282711902058c0b2900320020082802cc3704a62f7a801cbb317522ec4129821f1fe5400619383390492320411088569fff058c0b28ff89ffb215c0104ffb9ab601e27fcc19f00413fde0b1816510a20082648cc91082210345de4c91977e104c63a4c81864e0ce41248ff502c605945e38021033e30b410e882f192232047aac4cd09763fdc7aa83c69fef0f9c1f281fa99230c9c19c8249033e30b45e3821d099a12ec1d7843110a2103c21b8c909feb058c0b281a100413fce0b18165109200827f8c21f17613fbe0b2816317b22ef4011803d171a0f7c2bb878d17d23fb67678439175119e627883630cf13fae053816e9fd3073c0ff474b8e661d2a7f3c6650b2f165c2674fe5834606841384fe38a0219640ac84d90e7d3f8616881c09fbf083c13b4fdd8bde14ea298c5310bf90c5e26c8fda8457131425f84a0844f08ac18b82269fb70d44050816e93db140428189ec9fb313cc2f88fd49faf07541814fd586d219da7d1c4f91f453f4e08e82d89f930d1413f8fc89fa312b4203847484f31864289868884eb09e419682749f9f144409d84a09f9b18647684fcb80ce0f5a7e4c20504513f1e0e783029f7718b47dd4ea39d4607f27e2c50f07263a227e1c5e5058d3f06235810c9f7f0d747334fbd896a12827ddc14706013ee6289878a9f6f10046a14fb5813a08927acce671eb216c274cc5311d313ece2eb846c9f6319847544faf84320b127d6cfa704c13eae28b878a9f53186c3444fa78dea1c7a7d2c1cf04e53e8e1b48e669f4307440104f9f8be619da7cec1d91cdd3e6e27583670a1e0e3c73386891d12169c7c64f9983660b4a7cbc5630b0d1aee35d87669f2b0d9c7c9c4eb0ced3e46092848685db070c176418786f2141c0998607030e0bbc7c7c7330de13e362b286ae9f17119c0864f898dd61d9a7c3c1bf04853e1608e82d69f0706cc16a4f8187a614ea7bfc06500413df65fa85fc9ef7118c2414f79865a09127bbc4ab08353dd62d089c49ee7182c09982ee85770aec39e4f71853e1cf27b5cf6b082d3dbe1a584db014e3db608981709ed71d7c3734f6988c63d9e24384831ecb01241e34f63839e09c2532c0a501960a040c28a651e631b543794f25807a06f26a2c3ed1a89099679882bf04c93b3e0288ece8df73c9437d80009ec3149c0e5426f80ca09ba003c00700f53d7e38d82609ebb15542a185769eb7143c344454988e215223cec0650f393d6629a85fc9eaf04ac3524f55886e10ba0d6c2bd0359152e2a582c300ea1bec0d84f538baa0ac27a8c5170d1105e602081789e9f011c16881be9e9b1dac2484f4b808a0f127a4c543005d3d1e02583ca9e8b1c94144423b8a8608ea7a1c5171e830e3c3444f3f820e11b2003c00700013cf602583c8847708ec03c4f3b84b61e9a79cc3e30a513cde2a885771e2f1e345f480009d2f0874144444383ce3c5a21fc43f08851d0e2ac8e9688a7114c3a186c09e630afc7984f35880a3cce2a683b89e53156401280e31e513cc62a581b09e5f049416b4f2d87f6166a795c2a70601099613283108a5301142944f2984b601e46ad81ca9e4f0f941e341dd8ade077236ec0590db900be017821d1a593c9601a82bd03613c8e02d82e103991b7604880e50db93c86153838b06013c7e25984a09e3b04947184f1b82760432754c4631d513c6615683009e2f158c78ac1df03ba06fc3bf81bc9e270cb41244f1180c2023275ac5111d693c360308f0c9e1f0f9c0464f0d87da0232137c26f0ad23a023cec26f0f393c2e2f3853a9e1308cc77dc5951df51b5e38a86d69e0f0a9c1694f05842214ea781c48107953c0629785ac9dff14640c54efd8b323bee04a82149cdb1e8c2078754806315140488031044202a473683b89df3103469447558eaa114a77bc4e90a493bd61c7833e9de713ac3394eb780b63ada778c7410dc13b6627384849dab13a421547a380621e8a2a4c54907753a7628c838d03153a0e01f83c68dbb094c36e4e458abe19347604e29926604cc4a547558e861d522bec6f7096115ee2be85270af5389e3a184529a8b018404c4be18a36062a3d9c50f0a490ff61fe8d428f57016476c47a78aaa072a3d2c5410aed1e8e2078d288f3f19542e886528dbb034436e81ca8f3b15a40ee46db8db6002a3c1c56f07ad1dde1a88e288eeb15546a2473580aa1cd23b9c1a11d051dc63328e268ec3014476c475180aa3a7231fc63d0c7d01360cd804c8cf3197c5f0441d8cf210720b6c15902d905fe0ad817e830b056c0c2466b8cae19aa0d6c19b035906c60cd81b082df05640b7417182b205c20b4c15902d105ae0ac816a877b0ea41de4745860e39120c3c15b030d060e0ad81828303056c0c041c7833a071a0e5c19d039507260ce81c88d03196434046f78ea21bda375c7510dd51b163a286c48d631ddc35846df8eee1b7a367c7770d9d1d7e3ce875e8dab1e7436a472b8f461caa39fc7ab0e7d1ab63d586ac8ebb1eac3ae47418f661d02081c7b302051cbe3d9872e8e871e7c3b046c98f4e1b22351c7a50d4514b63c1852c89631dd425847418ee212c239fc77309610c7e3a1831e8daf1d0418f46ad8e7e))) (q (q (ReplayFast.packedGroup 6 0x67c5cf8c5b0f3600843ca85910b6206d448a4795899a12ec0b2816312da2f642168c5b173e1e6c2b8879518ee0fd42078b468f2b05940b18bd90f2a31d24b6cc5b173e00be0178c288f2b00943ca8ed71cda3252017c025005d246e35786008f3703d40778bbe8e4f03a40778ba88d931e345f486c8800f009400346c99fda000400380f5177d151e2c88d7c8a8b058c0b280208917164474443bd82c6059470b431388460f1a0d7c5f10ced02a605087bc8007000c62d403181e6103c48d4003994230b41938339049206bc00184c9097600fc01d8485099a10c401e8bc1044200c42098a671806057c4b68327066a044c1698a4c806300fc110843718ea3244079891a80072e7c0d78003185a008c0b18165086e2efc07a803117b22ef4648854507ba1d541dc4031800606bc61680231762151c01886ff17d211147554031978e34b45d84003835e10dc00181af185a008c01884111922323c0258db51e921bfc5f484451d9e2f8a018c4cd097610bc0778221064e0ce4124891a805f3d2437f8be9000d000e0d78c2d00620ef42a3802f0dfe2fa437e8e6b01de0884011807500060144054841106250ef621b81ae862711145f14053873e2972018c0ef044230b40118327067209242668163097613240b2803100a60c4c5ec8047036e10c41de848b0826319c61b805500ea1af4719807f1912174432684850bf9122e0af896d149a12ec264879b18050ef625d84cd08620c9c0af84c90cf6122c1de8a4d12da29c453385e5022630221dec41318ce321c5ff82c114a10c4e03781f680a70884631403184420c9c19c8249143606bc2ae80ef044230b401184bb0992079c2228bd3077a00c404883130d7e1b2405484050826309c02483ef1d1e0f0c6be85e9090d00c601881af0aba03bc1108c2d00462f4c1de809106261afc36480a90826309c74780530b8a3a02189c0231d9d014e31d82dd0626014a018c03103ce3092018c1af01de058c0b2879d184a2f6411a83d917b6319c2098030877b0c9c19c8249099a12ec2178db50822246a0d7c339077a093c6168023064e092439381af139a37d410f85471a5a1bf43c98a45174e00fc6424a459bea151c10f8339065e163c2d18a45007e1bb46484a4586720cbc76449cd864e0ce4124824f035e0cbc13b84cd09760ebc21889cd148a3b265c680f30dda2e72522c4bb099a0ebc218803d178e29145d849cd8a8a008c10f8d2d0dfa1e4c4e68bcb174e29162098085142927362a283af0b1e27342d141af804629140d78b8d007e00f45de8bc7176215141448d2d0e47395439141af84420a2439187911caa3b240d78df59bea012c01f8b929beb2e6c01e8c26948b133425d8bcb174e088401f8431190a104c48d472786720cbc1de8277049e30b40118a45178e1c9c2a38d2d0dfa1c941448339065e37d2522c339065e0ef413b8c2d148a37d607a80ef0dda2efa522c16502c62f641278023148a3fbc7698df49fdf3fbc03c4a4582ca058c5ec8a4500023fbe3608725051208845e04a45800629146fa4ef9887232526facbbd07ba10e45df4a4584420a2439186c90152273621c8c908e4f008c5e38bb101de0a2439187270d922fa403a8003015210447f743bd985a0c9c19c8249077a2f1c4e68a4517823be45c980ef1fe637d46104ff3877a291477c8bc1172603bc6168bc70ade3a0461280530d823fc6392839f0515014e011800701de008c1ec807500a630340a387829fdf10e46da4ef9978229141938339049230b41de89cd178e05940b081af0dfa1c946028ef901c22e3a77ccbc1064e0ce412483bd178e03bc48e4eab9d9e2ea2631c3270672092450d4a45864e0ce41248c2d077a27345e38a4519022ea412b8085141d291625d84cd185a00fc2188327067209241de89cd178e05940b08a45035e1bf43c987251d9230140708bde980b095c0728288948b00fc0b28161184e104c522825701c22f4a4e6cbc7099a12ec5e58c2f139a318c5d3803f086230146424c63939a2f2c077890c980b104c50a49cd8a8e2f2c01181af0dfa1bfc7358be90eae273401f8ba701de301464a841118c5301626684c3097613247678c0498c702a40018074939b2f2c01184cd097605842188c85082629144e683b918c602145d34c63899a130c25d84c901de0f740548c95019a301621c85be877b30b41938339049213340b1815f097613240b28bd9008e10c41de8c851796301c209822112da28540db8a4d0f37044c2428a66877b12ec266816502c62f642188c2d007a0c9c19c82490b1e0ef46028b8d0f3607745d94c058442286a1dec047007a008c0db8c63077a30126fac2550ab201541448721039530160b2816317b231da3cacdf5000d0ef6110815f082615147648a4512da29343ca82550eae0ee41de811317f62e440f383df1809318e2c7803d02ca058c5ec8023177a2e342a2879b1766079c5e283df0aa23fbc7558bbf0f0e399477c479b84aa156402a879b039530b67ff8327067209246318bc702c605947fe4bc7985a3fc45e34c2d843a08846164f559eaa095c1298c489eab133426184bb09922f5412a85be990305940b080e098c7320419383390492058c197816502c2318c5db8c651846088c01081a104e630d47f9825b01c22f5a640c327067209242668163097605946408c63176e) (ReplayFast.packedGroup 6 0x39c5ce4453971a03ac5df442d971e2ea40788be287e3057c054c1610331027e12a8ec70e85022636d8114805f00bc018808901ca03a45c64089800602240338ba8811300c401780ef171e019c001403180c2000a017c003176e019c5eb80e300c22e5a001c00300620c9c0af832f02c2115c22940038062000c01780a9013e021404440a982c60594010800306720c9c0cf85370f35027e01f83f1062502260188c5b06720c9c1978089033e0684121882f013e08740548c81087609ca054c1a117660cbc7f28ba904a620c204fc15f0fd6067c0548bb081130c9c19c802f0a8a00f41218c5b011200ec60184c9097600ec242803d013e08745e0409f864e057c19a8a1712c2044c1698a10811300f46144031805e027c0d0816302ca293404f8031005e06845d280030b22133425d842d06720c9c3cd4031805e027c0d08ba502c6057c2c686fd03ca322c0188bb1178a2f2c5de8bbb006e150c1ed8ed70f0e399472a83bb03621c2423782b3175600ec093403198b600bc04f81a1174a163437e81e519160c9c19c8243099a12ec21680f303ca06845d284cd02c6057c261816502c2008404488ff088e0384127872300620f6c3ab46fd8b1a133425d802f013e06845d2842d18b60ce40b1832702be059437f8725177e323c0ee8021049e00f41218db51e92258450a86fd01463d12392c02f013e06840b18165149a316c017809f0b1a1bfc26684bb03422e942168339064e090c0ee824f178203cc018872398fa309c5c987231e911bfe5c8872503422e9437f875507b62f143abc21d18551d560d08ba50dfe058c0b2802100462f04079821d081e30ac3aa8d288b1b00bc04f81ed0ac616340ef4725977e08746da46ff97322ef22c6c32f066a35141f6858d01a3051c3108300813f245c1938339172a090c392802f18b6000c48c809f1eaa0344367821d12723d2437f875717361e8c8024b9b90ae2e9249ccbeb04a6310a367cc2104a62f4a068c591064e12ec03e8d2f0b5e34ec0d78e94813f1c9462d891901e60cbc19c8271064e2e54121802f0006057c25d8b9b0a6e21243f7821d014e027c6108bd310d601646978d3b01a21b3c385893918421eac6154b9b86720c9c5ca8243005e000c26684bb174a10b426684c317352e960b18165007e00825cdc07d088d246619c8327172a090c0178003099a058c26184bb02ca111c5cd8021007e24625cdc725065e0ce41388c5b17662ea407682530f8124e674a81af0b5d2466216807c91ff24e447f80a712312e6610e8c26972b00bc5c8c16302ca067c526c03d00411c965df8c5b122e2f8c0728724922f0ce4197816502c2038422282728f37090c2d8472598762efc0178c5b0672058c193832f02ca09c45f182530f82008401e82431b6a087448b428b83ee162a029c5e70bb900be017828b00a62e7c360cc7707ba322a145cc5b00a629343cd84cd097600bc2168327065e0e9c5e08c6d00021b04392815f073e265459080a7051529c60f38588949b133402984bb005e10b462d8b8d173a2e6c2078b99064e0cbc1d3839f164125b62928453874e0662144ce7102ad00be62d8053005e0c9c19c816502c62f6412182890f362f040b2816317b2247410e8c28851305940b181a1004201241d78023171a2e746fa80f3043a2e445cc81ad1fe21bf2017cb9f1782114c017856105120f640128c5b00a61e6c26684bb085a25b4526870314e12e4e74b8c2694e330ec1ee8c368e0701543818742949b32541ee8c8492db000c19c8163064e05942c885b10b16090c0da8ff888a7316c029879b005e158400184cd0672058c19384bb02ca0a2421684530b2216c42d68243033e008429d81b51a661b362f3867688a70094229805500f21af471987431945114e61d8c37081e114c0004289805e058c0b28bd90ac207dc74f402f80a600bc62d833902c60c9c0b28bc5174a323c62180ef051231f45ec8243185607ec10e890c85130a24656805501de009420783dd00f21afc35e8e651c660ee4293875112d90a2602a80ef004a058c0b282550e861c1c385872517d20a2403c821d07ba30ac5ec8c7c80a7316c0178053174a10dc21c8bc517d60244656825700a203bc01280d10d9a1b0476740538ac20ce419380530486067c0b1816507d200840da858a8e4f00940158bbc80a7316c0298a4d08721c9a526c43706720cbc526843904ed2936193832f074e316c36ec929126e06ee13f891c80a710dc5d38b8d18b60ce41978053172a09cc2ac8c810dba2e3a029cc5b086e000c5c681bb0b6616bc29784550b162e3462d81e700a506ee5d38339065e014c0dd827303762e5412a8b99064e0cbc1d3839f154106ee19383350ac6079c2c481bb1ffe17cc02382d680a72e4c10e8b99064e0cbc1d3805292db11145f54795808e3f82017c795086e00ba3cac795005f00bc5cf83e119151e5662d87951782328c21c8c2917ce08747a4872318091e560178c5b06720cbc3ca8b8d174e10e45c7827701ca095c494479582ca058c5ec86c987be31da017c96d173e1e5401786c902ca058c5ec800717d21e34522cca31dae31da4e6c05117cd25b621b87948d9305940b18bd9177a00ac2a086c8805f1e5462d8b9f005e2ec42a180290d93316c21b8bcb0aa21b242bb47959782133425d816502c625b45ec842d0006)) (q (ReplayFast.packedGroup 6 0x27c6108709186d109e0008c5b000600bc2148427009e013419c832f0e4601ac0338f2704e21c9c03c86bf0a862ecc5d78ba90f362eea2a1c335065e0bf40b08543186e303c5ea83a9081e02443e689071eae24c22a1c54b0a86304c2a48bce8a97319c5ed8549881e1bf22a1c32f066a0b843cd82fd17be103c4984429809e2efc391806b00ce009461d8c1517c61e6c63444279a5e000c00c802f18b60004650804d06720cbc21385610e46019c13889251eaa16442e7853b04763a52213cd2f07ca01321ddc0290056057c0b281b10e4e309c2138a4c862703d4354423b89860cbc4c441b187de0c4a068c405172100060008c5a8047130c1978e8880030034001804d00de00040e181b100aa15840218041008a008c0098ca10d82034411d8bf9180203d403c87090d7e1af410b8e651c663ccc3a1840500fa301a11dc0450d820154021802319423b7c35f86bd1cca38cc3a18c8b01ea08ec1dc8c2919461014384821700f908ee0218ca10a4e15340e58c2f049e004c19384bb0b22173c50b85ad016216ba068c6c100aa32845ff8c2718ea03d476f87030a961af46428c871c66164429d85d11912156c3a8844517bd00060268561001a0ce4261832f099230fc00083e901361bb42c38e470c42051c2504001800203d46454001801a000c02180d1008a000463b8c2918da153437d400181a20034001804300822fe40228bff0a9a008c0af80010d7e399472a8f331a5a101410b80ba83631584006800300860fa414540d1987e013400683d901321584001804506720cbc19a86c10dda161c0688e46809b3284489804d07b23ab43648c9c809b3274489806f1942057c0b281b1009a008c01580290e462e3c5cc80bd1e7208fc6da404d8362244c026823b0b7e1c8c022843718e908ee48981b1009a08ec3918045008631d462a83bb01d210e45ef423b922606c4026823b02c605942a48bd91e7236d464a8c571876150c2144549986e245c02a8c5517be03a403c8c551eaa152211dcca1171e00346db404d8362244c650804d04760034027806711fe315c2bb8c3a847701340d8823b0b7f10dc61d80550b7e10dc222857797c603a47fd8760847701342a083af0362316c48b8f55047601442a480e900f1152635e8be91c661e343d3896084772f5411d842980aa1dd2026c1b112261c8c02185490d8a01340378339065e315c21c8576809b1b1439180431942057c07484290f0e1e347328e5517d2285403d80bb139a085c21c804d1b691b16222843718ae1aa60748be28a931c8c48980431e2e06c465080010d7e399472a8a150a92164421b8db5009a085c2d845bf886e315a2a4c723008601bc19c832f0a9215de13b820103b9152606084299dae08ee26684c30976132477c85be8363244c5cd8429008a08ec35481b1088a3c5c52243bb984e150c79b8c84836301143548043008232841dd8c2717fe2f7c2a1805100f21afc5f48e550f1a06c42bb82c30aa615446438c89171a32121ddc0450d52010c02080130d8a2e5c78b8e550a820eec23787a50af6154c31d854917f2302c0d882b30bc618dc60445498af618ec3d285531dae39542a083bb08de15bc6508549172606c41598ca1064e12ec6538a45123632a25c9cc2f186630c45c6c5910ba235f248dc59112351aa6650815f01ea03ac62a8bd7088a31942a887a50f0e399472a8b95172602ea11dc429001a08ec07a80eb122e2f5a11dc001122610a40218041008a004c5cd8be90f1a2e34354805504751aa65f4878d0d7e39946508c3712c22fec2c885670a921e9462685530d52313a5c6cc27184215042aa857688532e6c4898ca102c605943918b9d080a10a45db8ba5174e01e435f86bd1cca38cc5ca8d29184e30dc0cf87610042019c5c64ba782c6059402780550042067c6104ba592262e6c5ce8bb70e4601bc0d381fb174e2e925dbcca102be059407a80b5172639745ca4ba5974a01e25d3cca10852101435f8be91cca1e346948f5d186d2e960b18165009e1ef40104b9d9b6e244a5cdc91300de32840af8165004600ac0148723173210a405e823f18512e6661381ff120528562028a15171d2e5e35f8000972b1014213842918ae34a462a4b939942085c11f804d18452e4610b80bc971f109c2148c74971b057c0b28bdf17a610a4526c23f0179285e35784c3065e1a2250ac5410771244e017800300de01b448981fb122928461f183129227000c036806f03fe244a4b0cc4318923b5c61b493987c62582489c003005e24e462f8a1118ae0f844894a11976e000c0338bd700da30d40278ca114223ca421b8c6494230f641ef8c5512c3108c2ab49398006019c036802f12c224e4508891387a2244a508cf5507c210dc61d825317c52586197800300ce0ce403682711441240e0218902923f0fa4223475980961d6248cc23d084e02ea481c23f037923fe2138db68f47058c0b2853700411d6611c81bc8d8b1d6436280008f37094c1708ecf1ab6071a3abc1f10b15109602284251b6d1d5619c832702be059405b80bb00860912392c03901191c8e0b18165034201b401047098a9a00dc6a98d2c8dff13340af84bb02ca02ec05a8045085508ee1f0855504751bf612989268db714240c2458d98ae32543a18c3a83bb01b40ee45458e2a1d32229c91f120510b6216845301c6) (ReplayFast.packedGroup 6 0x8146168c2b023a309c377871b16a618643614c2786c2195c38886ad122e0a746138b5a985b0d2432b86e10dc61ae438c874900fd30ae53e896113752fce1c785171f522e4a50ccbf3158102ce0598a1880f3145c33382b300f22e4c1dd8c2d023a30ac2e086b307fe1a142d4861908ba3f2c2234c2b86be30ac5ec4c2d83322f5e05f85c70b820e545c98bd717b130ae15585eb05ad30a628b8e88984f0b4c27b81a71f6a05ea35bc6b70de52ffe2ce866a81b7036c5ff4c258d3a2b0a611c1b303f130561be81848d870ddc065817f04ba0ba41708dd681bb037436140d982c60aa471c40d381b2034a603c1b902420b6221ac2a702be0d8408e82d3178a06f421a8043180d304e065837d1499303e7e48c0b8e2a1b9a604c0c1013d2c0e4c5823b160508564be823b1559035606a8214980f12cc0bd4c05827e0b32215c4ef085501e603c8b9298070dc41b989d8980316441224bf3819627f203ccbeb15d21c045f9807897ff0354010477383c21dcc032809e96a72b044fe8b0d16e6032c5a94bf985062b0203cce8b175e02fc1a48657158227f4586828302b6032c5fc86030c322dcc2838133030a1bcc3788e2d0dea1c74399874700f20bc451d81c30b0a022c03f81fd036629f25fcce5714752fce5748bf30e0109be137877300d2062a5f9cbf30b0a28ea5f9c6550bd6194c2b285c117b12fae739870097c70ccc1928339177d034e069802097c3022c1004bdf855617725edc2d505ae011c0de4bd991c614ea5ebc2ab0bd618225eac3ff0b352f3e28d8bc697970d7c71c8e4b055614ea5e3c14f03150b9e12e82e702fd2ede7168184943313dc0bd40378c5600da37fc285143113361398bb704ed10be25d84cd0dfe10ba5e2c3930cc218ac3128bbf9c963c1419f4a4785060a145234baf86e22eba5dbc06503bd2ebe1b78a92974f0aac19f4ba5819606125a9c13302fd26ce4d9823b16a52e7619f8e4b041a14ea5cdce2f07412e662eb853a972f145c342442b877e10aa5cac28514f91e9e1af827d050628ec56081b30f4d2e4e34e8b7c9723146c1ca868c8b93172429d4b8f9ce60a5a5c6c4650905245e2d0891694cb08347964a4d8a0e0612522c3730309285e22a8a52942b0dc41b78ac70efe2c4a4e6c1331313141c0c1496d824a12224b0c4e51fb524c629d891b03b60bfa492c3330495246e30a861f0a75245e05282289227112403780fe920f098438c874691ff022c0d982008f9b144422347a7841209123d2c37d14c912962528fd08f3713fc71e41bb850606ea3c1c38f1f751dd62358fce8ec30d847c2475186be3e0a0d6c0330359057602a8f3a8207057408146fb851a1bea31ec3510d9d0b7e28682de87d30d8c1f443bd86aa0ef21ddc51707750ee627483b88b7f362431e86451bed0b3628c85be80a30b340284727809606f2384c4f91fa90fce1f98e828e0f01b43c147038096070237ec3890f163ba434446fb872617240e98e528d9f138c7f546c989c63b847f546c586c604942fb82d68d83073c73746bf8a1e3d0235ec345050a0e82354c4df1fb508ee271823a8b7f0e4406f818a8b1b15ac24c83d68aef0aa41e8454d97862f04267454b82963a7207ec739030502460c28f3101f9022622384b70a4900b6048802d0111152606081848a870e2c7b145278a360e5434444298bea3e42213c13f071a0bf21f4c5f30ce90f46139827701263dfa1dec4e502dd0eee2e386170d090ee61fc8457085d0c4e30c864e85bf13a422b852485170414223424d8b561b2a11dc0a302dd04160338df081a3185c75340ab954e2c6c141893c813f0e545f04079863a0dbc03c83a080ff0dbc13f820507420c7c03cc2df04b901de021823f038101460828f52809f0124781404d89de0fe475440378c4a14ea018c2e300fe3a84295400180022e7c0188ca1006e23fc193815f09860cbc25d816112d900de0068039000500ae01b854d1a5900a60b1816510620082000c001009a3284266833909860cbc39180290006019c138809f088e00043918c3f009a316c0008723005200bc001806b00ce3284197833904e2027c1dd802b009e305c3cd8c6c80572f543818bf280530004391802900ce245a014c02907b23284756802b086e1b02015c4cd0986111c650800111fd00a662d8001009a0ce419780290e460fa421c8271086e3d54553402980021c8c014891700021c8c015805500a22f52015c32f00021c8c19c827118b60c4c0b28163005200841de8427009a3284757802b17be30dc12988708057067c0268ca11d5e00043918c5b005601e435f86bd1cca38cc03b80ab080a3ccc1dc86cf1ec102ae0008723009a3284757819f00ee00ac03c86bd1c660cbc19c82710ac2316c037815f02ca02f410b828b0e120f3436788310396071c2c2855b05ba18d4619407782be0594610807701a21c22014c427009a328475780010e46316c19c815f065e0594027806b00ce0c4c138809f1eaa00a411f80bd080a08ec01580790d7e1af47328e3301560ee429381cb049a312211dcc13186e321463385591af1027e00c85610b22173c29d83d10476161a014c3130052027c63a858d00563fea014c15f02ca30bc64280290e1201e410b86bf017a399479a409f82be059404f8217017a101403b87431c4e1c1a03bcc21186e00a403b8f32813f)))) (q (q (q (ReplayFast.packedGroup 6 0x26ca6adcc5f1f5535060c78d3313fa2b046948b7f1a820a9c3c189bb1aa725843708e2d18262dca6a0ca3d199a26ec69dc3530cae0df4065820512c21b841738b0c9a6728f453e46a78d4e01ea694ca3d16fe312653e8a0113fa26ec4b086e11c5a3122666c28114f9332e60582249983180c3294cb7829e0b4a3d7c6eb0f5d32b61c483a694030df41bf8a00995305643744ca78dc20dfc716813c9947028466d4c958a8a2e02648c607191f1184645c50701f9317e2e08c5e97972f2c0cc4c2f868e30ba3c9cdf1001a36ea3c4c7930f113226717813c9797053c5e54c8782863e72642c5271f1a02fa640c0e3199528f65e3835f14760a4c51e8c7d870a0e9a63ac15503ed31a67bc83a6808b0f2c7a380450485319e1c2828f074d31966dc825b1ba5318e28b8e890d12170401b4c5f8b8e3f7262bc0a302d531561aa823a98070d5471b4a3d947a0e0c7238c02987711a430985eb17bd300e6018a3d065630ec51d4c49827a2e0261dc35f036607dc619c15505a5300e1d18a3c97af173413d4bd586be047405947af8f5e19aa5e7c15303ed2f2e06d8efe947b28f45e3c9c1166d28f651e835f074d2f166608cdb01e235025c9ccc1196e039c6664b8580ba023400780e0970716d47d54b5f877a250c07b4a3d947a28ea581c51707763b147444ac785560b5251ec9c105262cda50ac5b51d1127662c281fc85e33e3c178457987b215e24e7c20103f2017c6ef49c187320192492c68d0f4f186c293479d8c421dce0a583008ec3043c3b0468d97262dfa137c51b072a09ba2bbc0bf179e16d40608260820b18b43464065820a315427c879d00c904162bb8b950aee1dcc62a836300ca1e9c49280bb0a8a1e7433c83e914fa238c4dd85f3096e16740508b910dce1c5411482270406069c16c82d5022e048419580dd1a8600840828a3a924b019462a84f50f391e9e3ce84f10a8a0fa453e89bb158216740508c0f17211e761b18f9f0a891dce1a3834512e115de3b9827d18aa01945fc8a3b0f4e238c10485a70b5639042a285f3180e1d446dd832b05561e742bb477398aa0d8c32f806506ea1dcc2f985bd0cee26ec5ad84b3068e08ec37086e31c5a1ec43a483a1124a27f4284813d0db6060c56080c104122f5c58682e514761a043a8828d0b6a0cac13b492591c6301c51d81b30ea20b6419582a901b62f1a3cecd7d04e11dce2a280648ec302740b4471393160d1c581459998c626ea2a2c69716f9122e2fa812505b110d6301826d8b6a1a02135c35f124a0b4a0e8c06f02ad06f62ce8674820b074403e827a80cb01947398b8080f3186c746867680cb019403c8c55015317cc384407980ca31542f9836300f2270456380a9150202841f486770b3a303c3b940a991d217cc51e83e90ea2169c155853b0b02195203ccc5506c601942f9807918920fa433b84b3097613d40548105022e04840cc8395179e392c06d410585ae0cac24585b08153315403283e90b4e066405f85270aca18445ec406580f23124054815f06c2047403282a705a6067c082838b0efe0cfc107826b09f205ec02181bd0d82050c09c802084d70a9c0af836118920e2c19f877f170a2f1417f81cf04da10d2082c065054e02a43b085df023a0d84169815f00f231245bf84f90d8a05ec0c6809d18063e8c2ce823f148e3bec19f838f158e28045b58a811f92032c102870f0e261c4471687190eca1d240c2817f1826098412e86bd094612a42ac82db08ed01965c08e7300c903561088bd480cb2b0462b8baf0152047462a818d06c213e40bd809d1f46167403280d5052e2fe406581051a79019662a80a91f4604740c6836109f205ec11e823f18ae2b045fc89fd019634f46f8806500ba07dc51d40d593b2273c35e85451f9102a603c8c490152035461d8b81054e0d8c0cc838b02c204fc213833f04d6027a06ac0a900f2312462a879d17020a9c1b18199071e058409f80bf067e027c2cc80d48f3b01e462480a918aa2e040cc838f06c60a9c0b0813f084e02fc2938e4b067e027c2b685990f3a3f743a844cd9da213342b68272815330cc5af8079186602a461d8679172a39cc58989c115022dac1b783470742390c35446fb821e04940b6816909be028453a40a9986601e46248c55142a28ec3d38b810df6169c1c980a9179528566198b5f142a26ea5afce7316260c2c5c14a1586be01e46248c3318aa09340548e73068e2d7c50a8c5e98c70d1c5868b5b06de317e770823a98ab01e45bf4c3398aa01e45fc8baf16fe26ec1a38c330dc61d2462b83a0986719e45c8ca7d0d522da23b9c4f509e230ca137c77304de2e4262acc551375316e0518a6e98ab0d7c03c8b7f049a315462bcb0d06162df262ac34717f22ebc1d08749189f1b8c626c23b16b5092e196824a9893198432f8b84988739cc5894c3b9ce62e1261bc12105a530d61d086bd068e25c2619c347136608ec3548a6a98630d1c11d4c2f89be05ba616c14d02ad2fae2c2865480f301e43338bea985711341d884188aef0cac1998576886312d42628430984f08940d382d897e705041664bd787e21dfa03cc66700f21c025d2c0c11dfd2d4e332820d067d0b9e0ad8e2d0e320b9c39e413d8a122e9209bc13d026d01e65f980788d87186c7a8407980f20a5c5fc8349175e2f5c5c98ac1161a27f453e8a1902b6) (ReplayFast.packedGroup 6 0x17c432a47178be219ca23dc205094e3d7a114c47b0ce505e60c789ff00ca0a5c0bc8229130225f44c98717061a0c1c4de87a713151c5e4c98371040a01944c0834b18a2314c35e87470e921c6439e829f131604fc6048f3284530194574822915811ae61d08577861a0c1c56187a71525129e05086e30f6e129c7ed422982f2063c14b89ff04510ae6050835102b23f6c0b484a70dad08a61148371166d08a62938603017e16d410280a106a205641148fdb02d2129c3db871b0e621d2413080c1013e04a409f86d7074238d457b4229840a0e5437086e70e321c542bb822516220af415c8c530e7905e60328ae9031e070c4dd8ac10142056414b89ff040a1c5c57684f50d7208a40bc8bb9158a3402114c717040a02840ac834b1fb605a425387b70e9208a436bc2bd056e1b5c11242298e2e1af459b4179814205641a580650dce1b8c38a8749045208942ce86731b1217c40bc8b1102260af435e8b269623358c5fe8ac482f30104775817895db1c5c10280a102b20d2c05d8bb91a023134562c34b1e511c5e1b8837f16791ae610280a1069627fc27a86cb0cee167411487170d722e442f88d888d9f0a7c37486ce937f13c42fe47b786a2056437187110d5a05a415c82248387070c5bf4435870214241488385039e26fc37a87b7074e0c8c19282ff086a09ca0e1c1c3137529fe2c281fe937f0a441c085090db6060c060836b825209b65628542838729f41b58a3b137e070c7398ac1050234a20e1cc4913fa1c045608291070a0e9c1928b0d03860de44b086e10f6238b45c085090db6060c06082e504da09da0e1c9610dc238b44e68b730a223b3c14f86e50e560d5477d8b81038604a41bc872f1c5a1b6c0608b6904e23c9c74941c386f21cbc71682eb02fe070c0608270937f0dac53f89be958b0ccc3604a7f935a29fc7398ac08d870e3c3614a7f9aa627f24dfc9610dc20dac51d8c4913fa2b04380838b1c5a0a441d38323064a1b042a181290182060436d8507028e2dd21b5c36b14fe063c59d89bf0e021a34142835102b2019457687a716220a7c183836f1dfa1b243a3874916ba1b8c7ed84a70e7a081474e8ac49e6708141b8825d0d5a070c14e84269daf29541838a5a88cf0ab4360436b831e26ec6fa836b1d9d1196233846505610dae799806506d605843808395017e149c3088ed7161a0c1c59b4ed78cc2392c76b85c915813bf61b786bc9daf2e54127829714fa093c0508d011dfa0cfc14e8ed716193cce3d387009e5b1b84372873d0e563eba10cc2190e793ca637086e70e7a1c5415a431d807a070215ac31d056a0892793c60305d938e61018e3885e70bcc1384daf8bd236ba0e8c10f03a13c5e0a381dd09193c1612482030d5913161df84c514a53c0e0a385111d251d2e3a587449df7044c7e14ef98bd217223a5c74b07413ba61a684df022605b24e6c37913993b862af86388097012c0df42c58dca1cac1624edf8266141c1778f8f03053b5e102835312c20ddc32b8ca89da739641634ecf80ca2ba23d7c4e506aa1ebc1de4ec98492091402181be9d8f02340ab4eaf803a004c05b4eab808601041694c819a02320469e45c98b8617225e3c3cd08b901960328bc699f70b5c02382d499d733ec1708cea9d4f392c06f8ea7177d30de0db8c369d4f39747354ea18a120e040c146db87021b6a74fce6304f53a7628d80df059a0fe42e68ed1088e11547384e2f86de0e82032ce2f00ca0a4451d4b95972a2cda37fc6ff145d39d629a852f0c690efe1df8e749d2f083c7db4e958346068413941d981ba0762747c3ff1d513a366e88da504463402736c0dd04e23edc7d04e6b83a609d2732c60b0d0124c615385eb1261183e332860e9cbb17142e5853a9c73037c16681df00d209c2717cbc700ca31f61ab8c7c83b309d47ef81d900412e9e3318ba69c4f010402182d883bf09dc138856903bd385e1b18f9e9beb1a3459b49a189de268254fca9f15892f167258db697272e4c5e280e301d634126dbc4f91f4632142c880be9af313d436585a5190930960948c08953f309454f4d3b88d6133a699c4550e0d309e22383ff1f011e761c6879c89fb0e3c7d441d182520742032c4fd00ca13f459b4c0b8eba1d8c20b84ad08e5291e18f813c93ff291c4ff8a9e89fb064c27e4bcb935a2a4a18fc6f5063d28f60fc820100be3a0250ac5b51f5913f627e89ba93ff0a0c1408a5a89fb28f456084fd06c6285433c86750cee167427a8a7d06a2028414082051af227066058228916b070c17f44fd9376270427e46fb840a089227ec159142a28f427e8b3b153e296c32b835312c2028414082050dc21b9c38a8225034e0b6409081170df60b5419088b517951bee14e82a70e7a0ddc57b44fd831e28f45608ccd184e0e241ab8a151a6608146db86fb054e34a44ff80cb09f934a669d89fc984f2b040c78d288df702841a88a3d0dc21c3c37d8c269b6f02841a88a3d05aa0b5c0d38ccb0df5362664a8b36942b28545e34773854e1dca6bec1fd0b0a2d2a0a5c5150296062a6a0c56b0c6128560c78d411a662b046be8a151042356a50ac389040a0a042fb8357019613f450a87ff1ab5285638786e106a202846bc82290b3a1b2a27ec37d1c5a1c640c2826109fa28526becac10bee28f450089fd13762e0409e86ef0dc62e426bcc3510d52)) (q (ReplayFast.packedGroup 6 0x6341a18ac113fa32241d041779f461c241b484f90cbe057c14b8239046208f40bd8155029e14140bb8e451d4514160a785050ca528be2798ea8944709441754a01889a0ec46f549bb88d6043419b84ce924b15ac69a47cd840a0d2c356474b869e19aa3a2c2ef166d1b361b4899315261ae62c086528d1b2f1c3e640af815e05ea18ec58103ae0c722bbc2ef0e0114160f5830285df064c08440b1836a02c2126c3670d99080e1838b9a82170d9c19f4109821239cc50081991d9e042c0848a0104062cdc1b38bf9124a2ebc190851b1d121a243018341161a08540948445013d0856183874a840726ec50081990e8a2804084810b00ca080c5748347049a141410a86e50dc61d943a48aad09c615dc1a38a2305de13c45618ab50226178c37f8e3f053e2f2c55d450585060dc4126834700ca288c27885050dc61d241d0868d145e129a346c34706e20a0c371874907420c343d38b7c849b0d1c12682150dc61d2454f82ef8f4e2ebc5fc86b8849b249417742039d9e2b040848745049a01941418baf068e2c3451487470e921c6439786e31dd2080c5b4424d8e8a042408587a7049a1a3237fc34d0dfd29560608aec8dff1bfc7744a4f803a00640704a2f872a19840b08e4b0a4e18445814a23872a19840b08e4b1446399a3a2ca01166d119630c8e92840713bc1bb851b072a058433080bf0a4e16d430187450252027c060826104060cfc2328eca94530c1c1d04a238b4e3212500ca3b0212042c4ffc359052632b24dfc3771ee11e763168e92816302c412145db869a3ba472c8efa8b33176c23582b0821328ec3ce81090331129e2538ad90b322b52253c9bf0b32129a4dfcb3906122bda4b8c4b31ddd052e14681cf0716394a084c10b0f3a04241b3870081bf0e4406f8fe4821304243ce8d888213042c0a5879d0722058414682090e02197c19f8e4b12e2090c0da810892e31c04602806512e104261c882cd021239b24b8c1610722082432f833f049a25c415889b38036004405b49718bce1764327479d8296042c2eac3591379070e2ea89be829728ec5c089bb1582070c0a5810b0f3a280409e86ef0dc601942038b5b04760d34574479d829627f2282c34d1dd226ca15bc5051cc9070e5c08ecf0296042c56081c3033226ec1a682b7140227f409e8c4f0ddd0ade1498359074e0cb43ce8ee916d213bc5bf8ee916d228044fe813d0dde1ea41a6865909ca0ef471b82b7013a043c4b882491c6225f62ce85df0cd50ade3d4834d09ca38dc15b82c117fd25c650089fd027a1bc43998b0d16e60a7c7b9479d94021b84716897c8387070c0cc414b9476063c0a58d888e27197c2788463087d052e560879d0296042c3898367049a019457482ef85060bbc586479d831e2cda0a5c14b1701101e1b3824c83cf390c774414b82161c4c1b381af049a25c40c7838d0cbe05847258731166e04fc1c6840702961e7424687b506660ab40f681e701b6055c020824292e3042c13e818f0e260d9c12681af166e04fc0bb840780ca2ba41a189bb16b62da45b9815909c6028c11d81130dc21b9c37286d50eca101a0bbc48d0f6a07540bb4407827e19641c6850508c21d0477f80c101f611342038b4b12c711e42ef8bea8f1304fc77f45a38f12168a3dbc19f034207e215bc159069e1b8c1de8e37013a0adc78247b58c42194a398cbf9166d1c4e0c78700835f13c40d746ff82263b4a0e1c3590526262a0bcc039016d042e0bc8e73021605e40e189ff03322a0452d8065149e301452a8ed7172a0dd40328a4f12e20d3432f83a10e8e1d2439786e304763ba45358a7502c20b34026812914f2182c3a24599860e0c2c57544a7861a2c3a085c9ff0332042c4b189ff145e1bfc0328a2302f20e4414d8b1114520dbc18386bd0e9238e4253410b821626ea15cc3071df9042e4ff81791676042c5ca8b3700ca2ba415c82ef860e166215cc06515aa1c4c371874905de310a085c9ff033227fc0bc82b903862cec0328e731b120b340b0865f09ea0fe428c84cf02160e4406f8fe50e6239741588277064a3a9a398c5e70bae193a15cc9ff03320ae40bc89ff1ce6362215ccb3b05710bbe1ba8730857305e473989ff02f20e440b0827d038613d432f80650a320b3406f83f917e604a4267845f16ea0ae45898aef167a0c1c1b786bd0e8e1d2439786e30e8a1aa43018b5d16d50ae60328ae90cb227fc0bc82b906ea1edc101827b0b6a0bbc398cc35092f0c1c58642ef86ea1d1c3a487b10dc63f6c2518681161a182c5b942b98cb22bdc598829f06f6182c282873105de0ae4101827b0b6a1a043da86b5092d0ae6050815905711cc63988733094e1ed41018b27964e1a025bac3f904d234cc223431d83f20c740ff4b5d8be2193a59dc9ff16220662593c5b504f52c46602817895db04fc04f4a938c3e264a164c1a7059127fe0bc81c306ba26f451d411189e219da081c111020526f61c28e5e83b7076c13d417982f229f223dc35d0ced05e60bc847b03311ede05081590f6d04161c78104932713d436586770b4a3c2a3dbc7b70e921af415ccac50571262e1c183a688f7262c23d89ba93173334560447b80ca2ba423d8ac09303044c2f182c688f705e44c083890a2e3a242da8a1908f60df44fe4981970208140bc8a01094e1bbc4bec13d13f905e60bc8a7c8e37) (ReplayFast.packedGroup 6 0xd646344b6b8eda147a5b4c4e91d3614925a5c35d0ce92cf62738e309677300c3a9818296730a9c797467b8be619ea3a2c3f90a36058432f86ff017e149c2d285c70e892cde26c89008d0f0e4c3434b2d8a3a3b8a589c34d02d91c7e1b48db68b8b138c62b45458d3215121aac34706a9035e06b8e9681ab171406a4339867200042ce8327049101fe38f807e87a33a541e846c986a21b22588c37907022a62587ccd107b6335257bc35102dd2bbe190830086ab0d441aa443f893610fa576c011001a30b2154c117055127ee280850309fe27ea485c5010a06242a076c0cb182903965c980e901ca03b465e4aeb8982132c22340f581ea03cc65a4ad980d60f5a2b7c56f0a75243e4878ddc95ab084c2cd490f921e355233dc3630cf51e261c68788958b0cac19082d49587006c00880b89527067c5494ac189f219ea52fce271b750d561aa8a5e95770f7c6fd4ab589b21dda556c23f1fa52a7e1a3816e9527068c1224a8189aa134c58f446b8b3a0002154c46b055124fe26a84d3127d29e626b84d3165929d66c98df905d237024d3c4d909aa134c4d34a6b905e0a1441b4a3d833e06840fe4a0f833e283a4e5c3c7002614ea459c9cd1165255e4e5863d12ad287e153838f05f90aa61548f1a935f135c26c84d5135d251626b84d512892866007800d01c1284e1af8b9c936f135c26c84d3136d283e0d081f69403018401e808c93fb1aac0c149698cc20a9c77a491199d63402486c0a312d1018e031890c921f03a40768cd2921b287c4878a1280c727f4486405d80c601740ab45598ab20b6a487c28112212436486890e93fb0a141418a0e939f13fc248490d84fe24324acc4b50bb91e5677487318ea62732397c017001a049a084c37d02b6042238bc5e90a751b361ca86cc8dff13c428b86b30ce6399c4ba83210b8e3a2237ec4f10e2d1ae61dd85170d72169435946b9932603441908688894f05640898f2d1dd1110603e8fa285d713c44ba8676858b044c1628ee884b3178c37f41099c5a1cbc39e817f04b20baa07bc045129901a614f87cc808b28ec034827d0212011473989fd0e6101a60328a0100d203dc37e879502121ae43848fa302be011428b84f91ce6129c4ac86850b82171c2208a01143234f2220c44117ea0bba4acc4f906d217442fe811f02f601dc4e7855f0b0e1c3c04581e102ad1e5602285170212057c330838f0d123a2431585c10d720da427c8e4b0d5d03de03286b900d2011437e87951ce60424384829701ee17f4084870909f2057c02285170d0a10f45fa47958dfa042435c870900d201142e885fd171e03de08f80f68dfb1ae402283891ea20114084815f1f461c2433083690712392c2e885170df91ca61c48f508d7301a408481931be9125e70a8d4c85df293c29d4069808a39cc0348065008a042417787091f46179c35c87290ca60114500895905de160451e84970a2e1e5251ec0451a7a352428b86850b82151c29d8d3705c6226a4acca4f0a2e0eec3cacec50d091ae62f384f906d2186c30b864d147a01dc0bd81550f2a07fc2d38d9b1bbd01a61778a01143225643948b0d14d634f46a482e305ca34dc69580690d723a02535c04512b2145c222868492b328041778045021227f430d8619161a0194301895893fb0d6c65642ef808a39cc177495993fa2562489cd5714d6352a177c2ef1402286224bc821019621ba177c91300ca0bbc3948b37092e3532489c445122527f64fe813316e5244e0228913172d29ae1718d3892270bbc14b872902120114308861712261c247d185a701ee366c326823902aa377c0fe4913808a18643948a01161a2dcc489813313f9244e1778729161a180c032891281ef0d9427c80f71f45296e1ca815f0cc20da45e24a01831a04224accb0d12272cdc5bf8349166e2ba410ac36f0429238e00d801701c11d165cc84ce8e531b0c022470f83f207dc04585868daf0afc15e8d6a8d9b05843308e4b1af106de0db808503ed15de2ec82b08a0b0a7c233c3791dbd0c761a684df1ed90bb60ac815b12b10b1e09c8466856f17d4797423182b22b1436b817081670d94059422786f60ada048c0cb012104f61bf813c842314547494045808a28ea0e9c35d1315069e14f86fe82ef0d740d74045808a32543a240f7847a05ea022cb810e8a019407b8497021215dc07b81770e8a069c38485e706d206bc7d18399161a2da41088b95080e08242d3804516b62f642c081d303fe022c5a5845d140108460328ae9053e0d0c47187090bce0dd41d087471c5a1cbc0c689fd0db639740608dd304ea19fc17641a78e12179c2ef828d04fa0da427c837500ca238c5748b0d14fa0d0c14f86bd0e8e1d243a68e2d0e521b54163810f02f602740c689fd0a12273436d81831cba2dcc06081290a22055c4898c2681ef05dc08485770e12179c1c5815f0cbe0da47258fa300ca1b3407b870f0716073c18e8be300fa09ca07bcb5b0b3a0e2c0e7827d051a29f42d880a50b22084413d80c1031a27f436d86ef0de61c4436a822701f603dc0d3844d00de35f20bbc74500ca05dc24b81090e8a2fe41ba806504622ba224bc49715d105de3a28399021215dc0bb87090bce3e8c4718ac10a0a1c3e2d38bd912361ae2282c8e31f4616741b4837500ca0c7453e899316b602947e4870f1c5a04f40c689fc8463))) (q (q (ReplayFast.packedGroup 6 0x2c14094823b0ea605fa38fc89d17ba3f746298b1482eb05d438f89e482eb064c57c8195161a05d444e8c59162e13e41b4817b023e2c2434c86a10e122c6458a85e71ce6311428b8c11152a2c2c60d868498b3064c57c81950d3e2c320bac195161a064c57c817518af1a7c58b4175832a2c3404e871f13ca064c57c89330a061a6458c817514ae39cc54a8c5701d905d60c98af9032a2c343508b150d322c640ba889d07762f7238fc195161a064c57c889d0d321a7c58c871f162d315e0c98af9032a2c3437787111f92167434f8fa3162d314e1868ad698a3032c094817e989f259c3444c4d8c52188c29d4c4b8a1a128421b84b50a49312628180ec988f02844e08316988b18642f38c111879310e230851f1dce11da61ec5130d0930e67398a94986b13e47d18bdd0b6130b62758a1188b23b0a024c4eb0a16149437e85f1167a3dec0248a108eb31d640b64c1f86c619da60ec50f09d61a244b38e888f0b137c3c24c1b8c06141c60d8c1312651e1608987849837118437886b5092130563498b189823171c7624c099462290c3498a4097ff157c2ec853a97fb0b941708dbe97f3363c1718d8097e301143e949a38a2e268a5f6c087010600825f2c677096612ec3448e4b01a128ee51d8a310d3e29025f1c3630be62f6a5eec367049a399c2d3853a92cf15944b38e668c37186c35f4a8f8b222a3a016cc03005a0ef24fec50313fa147a5e8c51707fe170422349698c6a25a43174bcf8a2618643424541807a15021e2c03f07892f2e2aa82da88270a34046440f881e104c68d840d1a29104e20884131bf5103e7078d1f081e38125dbc0c1176d2f262878684978f0e3c7444bc587063caa575c38915d52e8e1c2828f1ca509567128dcd04aa37a2523c15b0cb20e0452344a5894a1d02562c5f315892bae1ae83a6945b1adc0c244cb851e132a500c357074d25b65b58ee8927304cc64749258ebe1df2491c3671ccd1eae1ca82788f232f3c17e46ab8d56147a048c37d01211e3e0038f148f0f137c2f18e3e8f0b3ba43accf8908ed1d0e1c482788e070da40bd457586ae15d2320c4f51c2d168e3af841885af0d8c16b458f853e0c2430384668af717f43844575854e0b5a2b9c38305f915be0d982d8830303040c045538bea25b22a7cd2308e217122a0c1f3037d14fe27587b28a5317fc32a44cb870a34fa260c50b0a4911ee0a98d98867b0a9c1af8f9885f7028c7b541e18ba2078417d8e730c710cee29785b0846f283c41b41c989d611ea0b5cb7116de1a4c594415d94861a4452040f3929e01d62278b60800f2f1c1e7800680ab398428f404b969e1a4c58d40078096001c519404b87b2001c0258a011745012e02a81c90a5231fc260819f09721994265833d124a32c411b8c45000e012c159807518e1015629483d907c203cc02a86410a810156003819f18f61c9c5e38557042e08dc2a78567080a0cec6528bc70a9e15d402a8557080a001c39382170f0e1e143c88e3302ba3ac4003853f19261d640b5453f9272248a19dc78f1896163c2d1833a81e714a41ec866509960cf426084b9033e14f42b98237124a1e3c63d800706620cdc0258f3d01e617d417f8c6f19560b8c51645298a520f7c1ec8ba3000e2802294c1c9193d08de33286630add001e00386650cc6067c2b741ef8cc619846a0416b98b21eac3a18c97088a2f92079c53d0a7e32cc49c8c98804b1bac0b5400798de07bc003802480eb190c39a402583e2327a003c1ef0a8231042bd86450aa603cc02a8d9d0e1638cc5f4878506761cd415980070a52320a003c57b0e0608dc5e48025000e01d41f080e31926248e21c8bf08f1f30f461c8939188d15ee332865f0af503ce0798ba28af708e42d74541978e15ac655452987be3b9219dc53d0ae907be07981ff039315845e340f38cca132c19e84c10972067c49281e5066e0cc40a982fd178a15ec1ec81ef007a0cec26084c7033e01842508edb04e607245758155021a00840498bcb188231746378cab194a2f0c171825501e6248a0e4c3d900c2130426384a11db60f5c2a7833b09960cdc21c8155021a00846a1852918de32ac3228c4118ba31bc6558ca518f60b8c12a85410f1e07225e5c33b066209cc19b82ff1936316461e8c6b192e0b8c12a8a94978b07cc64f4a8f8ace14ea2bdc1f303ca07bc5478c610af638cc6388c45178a054c60d4bc580b60b843a181c7178a32ba547c57b1c6607bc62e8153179615543d58a8f00b63c8c3a18bdd088a31ca547cc1117a22f8c5478c1e97c70b8c0e48255088a30725e5c1e518812a3e33284cb067a130425c819f124915ee0f78c5d0f0a15ec5474bc78cca198c0cf853a951f07cc33284cb067a130425c819f151e24946584a8f83e607940f78c710cca198c1988337033e180c17f8a8f0a752f16129844517d92a3e62282e306760cc42b38273195e09540458a8e8af71994265833d098212e40cf892518de15ec3228caa975f017c01e81e501192e763268e7a82130dcc1a1829f074204243a342f386660bca5ccc55f0b152e561b184eb1f3d21fe1c48688866b0cd419782fc8e430b8443f42878e420a1a5c8c835106e0c1c41941e783ce0e825c7c10f09112e0653b85a116a92dfe25e8524968f2d1c49e844b12812d1e228844f168d2df63488b70958b0d5c56283a696eb) (ReplayFast.packedGroup 6 0x31243f242ed8d22044215dc111043a0e241c386911055044605e8111036208741c2838307120e1c1b6885511d2208444d886f1106239c102829f069e056c32c873d0dc20aec0c987fe857725843e940bd822206c42ef821d070a0e0c1c4838706da0c840bb86770e1213d405e885511d2226c43788830ffe0bb446888c50cb20a7c102834b0dd23dba05ec5df02221c24009801d043a0c8433b84f5017a007c0bb8127070a0e0c1c4838706da1c8415d888f115220ac43d88cf1016236c1a5829f02b608147b780a702261b845d6873c8577007c00981270a020aec40a886311021e943e142bb8cb20d2c15d881b103a205c40987e91ede0a7c1028ca885770d2c32c815b05761ff443688971186081436742bb82b60d2c32c819f0f72219444a87f3040a3dbc05381130dc20aec67047b982b60d2c32c819f053e1e443f7886b1dd2044c05382198dc2338410c8ce28f230a7c0ad834b0cb208143e6873d0dde1b8409e8ee90f711c8610e838507120e1c42f884b1022212442987ed1dd21b84716813d0f7d072642c869510a9044644c821d11d6177c0e483890642044433b84f10d2a223c2f188da8223177c44185e302222342110c6911079087610e8329074d087600981a30032069400e821d06ba31ac19f80010006167436580bc843b087442b41f98342067c0fc421d843a068c00c81a5067e057c3c88002843b0d6c1ab821d034214e40d2819f0f22088441f87b7115a1c842ff864d05fe2274477835b064e168440088c7031e1f64411804d12c21cc446f48ad8cd223ba110c539033e17ec3908221115e087c4568cf4915f16740cf88ad1d1908860cf822304423694456c6690c8e23da390c721044608846d647918026007405a472199f2087c685421d8fb20004725821d141e20fa10ec83f115a0d6c009801d016a0d5c0d081a5033e22bc0a981550f22087467b8cff1a2233c43908ce8843b06840cf8857043a02846d18db31afe0b843f948af8a6e16ba456c5370b5e0d6c009801d016a0d5c6848c59033e06840fb8dd11b7a36a40d2815502a61e446b48d8d0e430af4390446b834606941ac8a9308d60cfa44cc88711d6178447745ab8b560d9c5494891870e0d74725487f9066044c3f548698f9e23ba2edc28510ad06c60cb81b111de221c0c88823116e1f3c32b861b1ce61f6443f8871032a0a7c18381091002176c094813311a6119446f484f8fb2032c43844678c16119a2b9c1a1034a15ca40cc29f0bb5042614181088f9f1a4c47941b1832a06c23e5c7ed014a1fe2243c45b0a4906c627581910362221c29b85330026007c29c88190f720b7c50887cf13961f2c24381270fa2044c1d88d6c903f004c00e80b5080e3aba40cc887032206c4009801f003a0b7c05b8801090e049c46380a319ca044c46944878a6e06bc37e83670b610fde0cb88b68363221c27581a103621fa41fb8321035e19dc40e85df032e20641838817091a207c20fc4610f09104e04589d887ef065c40c8307102e203c0d281a105fe0bf40a981a1033e07f420f864d1f2906c644381b10c36065c24341b1832e0fdc443865f0026007c0cf801d082606c47ca840706ce17c405b8e4b024e22dc18388b10a42213c0518800909f06840d28895119e0bf43e4c1291d4114865d582bd176106c620981970342068c29087c90a120e0444c87f5109e22441a680a103621b8471687b11d421b6c09e82e501822c9c4344899860e22720d8c013115e05a408781b08f9322f418388a88a43004c20981970342069417e82ff029e054c0d8841f0026007405a829b0a422fec41b882f18b220ec142811319c5148627585331422162a20fc4eb0a6e06840cf81fd0c9a19cc16f85b08827065c0d08013034a1f243f2830706e614243e282fd0252053c0c181b111610fde443801f00260c840d7812709d63b0c0cb8321035e14e400f88ad08da13ac733859d065e197c29b8013034600640cf801d0892148426783f7083e02dc22c85b1048622c460686e70dd61d7c610814d02ae104c459830711321f146098864916722cc4484c218c36200446984df18421f9446780a3083530860ad86590a1212c423088de981b22bc30d838b10023ba446d87d1027a21b2458c6ef0dc6234c7748800915b13ac19081af0342142c2928197091a22bc3708e2d115922be45783070fe63ba444b48af8fea3ba445848ad834212340cb836d0026303444e83070fea22f445885090226060c17082df08b21e5c6b088af076222b2246c147091930360cb89ad090f21fc18388b6836313ac37e85f10912195424381b116fd2fee0d0819f03fa1faa232c51308c92fde0d0819f17ee0af460682e118412fde5fd82e117ed31ae0af865f06d2392a634c8150196218a630c6990d26239a62ec32105f9316641780a10fd5201640280a110b11416183850498a712dc2cd4b938c5230f20d3c307034d06d604281b503ed03d62fb8f1c81cb2e4c07280f5198a03bc66f4977814a028c4bb427784ee151c1384ba39cc62e8a0fcc1f9105d30e600a800d016d155e2a985570915306e32b84dd0e7d2c3657c869f0d3a2c3458a887f82ea263457c887f161627944998c1b182630e260dc6ef0dc630c416f8b0490ff143c30c887f15f205d44c6852713ca0d1c13c8393152a0db461e8933019605d44c682df1896)) (q (ReplayFast.packedGroup 6 0x18c27a83f702a20fc408885190cbe0fe426785330032007c29c823708da294c1eb4237802601341e683c882230fdc0a8819901be04740a7815518d60114088842d017a08dc24bc21d071e05d211bc1a105ba0aec10e83930d0608dc5c88a4f09fa20c2216c3f7008a0ae66358297072608720a8c7b902a20a4441f41518f6e1ee41d18c6b0cbe0d74725806304fa109c0098295057205540a981f5011605442b9842d092e05dc1e48d2f089217ec6368bf710961fc46348ab48bf71fcc050884c892f293c40284970a43213c411442d949e067c5dd8ba90a4231a215cc7b9052a1edc527835d09ea19dc5cf842d147a11542998013003e161c31d81770be6193409382b901c62f9a15cc1a1033e2eec5d98bcd0a421cd2031c65f0a6e018c15c835d0746392c25d85b11f7d0ae6338871f03920da42fd8363072a1c0c213806304fa06840d182b90e1e03ec0608bd7052d19c61fb867103311c7e213821d843a22da381c29b00c519c629b85b11f45109e1fb8bf0857317ec1fb86d30dc6109c15c888310960c5c3f84427918a1fe442884d915ed0ae636a874d0da61b8c1fb81f90fda0ae433887fe857306840d281990fea109c15c87f28ce30d743db89bd0fd21fbc2bdc5030f4907e61a6823a80c702f4031815502a201a4535819f105e20e441980a519e6338c15e8d0082a306940cf8ebe80c702f40348a6b07ee004c00f819f00c613e42788199105e20ec0fc83630ce2049c43f815080c702f40348a6b07ee06840d1819f00c61c0c2fd819919c633cc41e8837105e20e43f5844f156a03040fc832106c609c44198831057a08820fcc1c90af5018e03181f88af720f441b8699108d07e605e806914d606840a78835105e20e4052891080c701a41fb81a1034a018c213819880c702f41fb81a118d60e2c1c68a4f01ca047408f814f08920c0c2bd80630c9a1c22031c06900c607e441e880f106220e405286ce8af714e42bd44fd8506319469e43f7832a13f41fb45fb8bf61f2a27ec7bd0f2239cc0c8839909fa101c2ed44fd873213f452787bd10020d1c3c8881f0f7613ac32f85370a66068c0d288eb1046231c4278c3101462ea466d86e3052e1d241b383a10cee0cfc185838f0e3d1efe62d8c308f7b2e540d847bb8346067c13e87b902220d9c12147b98346067c1ae824300d11ede0b0865f11211e46479869711d51c8604e86ce8e1f113c46346cf9892032c35b4667834a067c1af82d28c0b3ef429242ed84320bb40d888690a1606940cf861904f21a141908cb7189517ee05080a310a10bb6176821889fb0dcc1b8819110250bb6434850f100223bc0c88399036213f4176835f1ce6176e14b8559817a20fa176c19f034a0b4c0878c030dc238b444e8823139a237a10dc1590e8e1d2439e86e304362bda161c27f074107260b081c884ab04cc648422186e21b2210ec69911e50866477869d11d5072633083951c9505466af8ce3044635a205ec5330342067c05e870e81bf13e438140bd8f6e283c034815502a6044405e80df0c32351205ec0bd0c9a01a406f8111916e176c3ec40df83420c0c15d889c817b01a429b8533034214e40d2819f05b2193c0d881110e12066421380df0c7202f42e7848f110e05446ea8da50586358a0a8c6d70342067c6d08d7b1b5615646af4111916e31843e788fa817b21c442b827f116d01a60d2819f043a0c8403482d3022202f410e8385043102f610e806902a20c840d2819f05aa0b4c0a785f3017a0e240d082bb0c9a1edc4238843032e08820a8c0bd00d208741c2838307120c842998539034a067c318815110be21ec0e48cb703420aea0e4c2810fc9054629c821d07120e0c2998631017a01a419081a1034a067c16981c904aa283c0a882bb85760bb45fc8d8685db0ba45fe8db88577375c5fe8d8e84ab068442086051bae2ff40a78d8e839308741c281c9043320c441782810f7907265078069033e087419081a5186502f605e821c8223055450740bd87062272034c21d070622740348667017a08741c28383071214dc29985390b9e044431885fb11e621c40d082550c0a23aa088c069043a0e2447981b10a6e14cc29c869117b101a610e838700d20e144098811102a08141a58383102e0db414f8389105619643dd8197032620843f481590dd20c5a034c21d070a0e0c1c48387034200640cf801d00d2223c42f88a910f6211c50780e10fca032c1408d311a6e34f41708d2b057a05446934069843a0e1400c801d070e03840ad838306da0864034819703260bb408881c9027a1f7434a87d283930a7c32c86ef0f9a0722034c15b043208741c28019003a0e1c07083830026064c05a82ed00d221343e282bb0fe50bb6009801d016a212c3e187f105770a040658ca280d319640ad821d06da0a7c03486ef027a1f843df81770f221f42034c21d07060db403487cd02ee1c8210cc21d070a007432c838306da004c00f819f109221dc43188650f820d2c14f82bb02ee064c43681270fde02d435480a10226086215dc38510e61a540cb886e80d3229442d8069111904464508695113502f610e838507060e241c3836d017a044442d88fb111a209c4528877040a19641a5815b053e1ab4377813d0fc10446088821d070a0e0c1c4836d0cae0aec0ad82ed111e217c454887b069e081414f86ad0dde) (ReplayFast.packedGroup 6 0x1f8c34887e68a37146c11b47578a2e0ae217dc3ad05f5038e0cb80e311711d360c7882c8c6f0d8c3a243c187f23aa4231816502c60f540d1802107821212071c0e305be232217dc6371e99038e07188c1032a200c3ed844d05f51cfe19783270a7513861c9853a898b13ac29244938bc61e12071c0e303222092243c2a70f050bee1d483ab1862138c17d40e3985a038a1dfc5090d0103c6274848681c7038c1e688e081c7038c283815b032a065c24986e301e213441df84e509c21d343fd845b0d261ecc40643bf89a21f8c40488bb1862137c1a388cd11b2116c1df852481e31b8c1d483ad07561cfc32b831918f21f8c404816f07c60f9c64680f11741124e0cb8507075a1bbc3b589cd092612440948603098a229c3e3889301da219c76886931155131637784c509a22842262c4c50fc603b443c8fc71089131630d819502b60eb41d5865709621bac3298585098a055c0878c030e9a1a4c40644c5810e3c32071c50702b60eb41d580e311f2195c3ab88a30f0e1bbc3b58493092204a4301876109621bac0ca87df100e03b462a8c03077a21d4465810f013a3c8422d84c511163ba446b47618ec223e23c3c8f90cae056c31b876189ca065440347578a0e1d3e1d6813309261dbc37b89cc81c70eb4071860706f204cc64540e381c6229c0cb869d1125038e071868f0d2e1d82071c50702b60eb41d5874f01c6195c39f876b0922180c0cb869d0d7e22fa071c74f11fa141c1d68195032e1f8c40488bb01c6124430186be81c70dcc0ad83a90ed61dbc37186370dee2a7c63c818501ce038c1f183e719a51d3e3a7875711f91d860cb88ba8eaf143c26881951012138c24388cc8e9f139434e874d832a065c3fb4745871e14ea393c3571b0501e61b185f300f11c7e0d88f2a8317034c0c542d7854e0b5a31bc3ab075a1cfa2a1c28d0a85108e27584231cce19cc19083630c6e3d6a211c42307851c5e280850313ed1c3e2718776846f0e241ae84f5046d1c0e1958e4c8dff094c02c81c680bf164c01440138026017a11bc013046d0ae600982b88793004c1e446b980262fb2357c013151d1a0e0098c108ce3004c62646678026259a2e4c01317b916be0098c348b57004c622453b8026307229cc0130e890bae00982ea8a6f004c35c453380261bfa213c0130e2d04de0098136883b004c4c9440d8026109a1fbc0131cb90fc600985c8874b004c77c435b8026317a177c01307ed0bb60098b028447004c6ad421980260fc206ec01301b9036e00980da81a7004c0694037802600da0e4c0130d5d034600980d08363004c48d41a3802639e20d0c0131fb9067e0098f9a817b004c4ba406980261072014c0130a7500860098020803b3a9433b40199a0634242068d0480270064009819f0445004e0cf8029107e02f4009801d00d20d640c980b70b5632b40e4419f80320864014883f017a06840cf81b118ea199a034c0290346067c75d8068803f0d0c00f41c983922fc2085c0a7181e18f2014c0290032042c0e440298052042e739810a80532fc400c80288217042c177801905da22da177c10b0032088e5f888ef0d3e22da085c10b052620fa014c197005108660cb8219116d072611188ee82170064477810b0fb2072402282238d2223ca0e4c197052d042e4388297074a042c29c85370a6607241778013003a0d6c05a87d90032215c29b819f0ce21fa40658bd31752088c2d78ca08ce302845d480cb10450bb60ca82ec8cdf38b4624435b82be0d6c085401980321f6230ac39100c517ee279819880bf0d744c9403d80be00f43c744bf8202015c3514443855a3f02036c06d088512f630a82af06010efe25f84bd14a61d841df447789be044c23b45db86d22b022b9c10105ca04d22acc55d0ead146628985188aa7188478141d98716076212ac37904a91486089878683c315b40f042f386560bca28cc1470f39110e00384428983139c26044fd89ce28420d2c1a517fd129e1ac8c66892f139c7bd446b82ea2632218c5a914c910b61a884a684630d4411842e786ee0b9a03fc74f00fd076674a81d8884f0e2c49843f78a22309a10ac34304290ad618a82b486a70d4c48b43f1871e318a1e4c513189a1a22166c69514850ae61ae8389046f313c3c54229823e02ca10ec2810d9d062624587270aa5054615681391cdd042e0d181a50cc20e2419f40638cbe042a014c869116d007e1b98203139900661fb865f0026006400f836700c631ac725816107e211ac13e842705260a3c20380290e1e20e440787eb01c3028c367406380c60e8c3dc8193103d018e38f801f06ce0fdc0e4840700c60e241c98bf10e1e038404e88b7104621c4088c2830d9d038600f840706ce07241fb8063071206645f8870f0e120e4c07081a30a72067c12180df0532055408f811d147a17f42c2864d08ba068424b85211225018e00f840706ce07241fb865f002600646358e4b0332207c0178e7f17e21eec41c880f0fd60a3c38780a30d9e00a200fc013003a007c05a8c6b00c60e8c03440e1803200740c480e080c7007c2ac83f7008a004c00e82b90169007e1fb865f00c613d40a883f1022214641fc84cf008a08a4218821d0cde176c00f8539059a2fcc0a7848908d908760e4821c8453018c27a81110a320fdc0a883f10cbe0fe42678013046e108c1148796846f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c2097c1b10c9d014609782df00a104be59980510256252c1db8e7316f62d64097869716ed04be7398b7b06ea13ac5ca8ae7032a26e461886e10dc638b43a4819113f21b6c75080c102521d8413e8a39025e17242e58e6a8ec30d0c1d0830714722c2c3adc38b1f8e1b040e783230666199c13d463786ce06ba1dbcb3300a204ac4a583b716b22af41b8819513720d1c61886e10dc638b43a483a10eb62ddc34b830d06162dec573863716151d6e5ca8ae7060e2c2c0c8861b13f204f45bd401b86d206bc00d468789aa0ec428f8925083101464a5804500a21cca0d5c1a9035614b233dc4f9023a17cc33d8aad01bd0146095894b00a239cc1db8b330d4226e455e8b77068e1a1c53d8317040a1b8c62386c30e9216745858efd07d20c1c5734687880e1bac2b6c39505d90146095894b00a215f459985370ad9014609584f912962ccc3508b770d0e1d6c02846878e1217c45b384d3031a27e42818abd05631aac624405187260da40af865f01521a1c3848fa30bce0cec1f88bbf1d1601441588ac301bd1a1e1b48709083a179c343475b8b920934343c3f10c2e1a1a308c61107e11d362d380288e672ccc34c8b7a8dd72af44dc8b5901c227e2358cb330adb1a845bb412b82562de228dc38b1f49122e2b68638825f122c53d412b8a36065c097894b076e04aa28dcb73129604ac28d87a50d4f2af41408a7a8a372dcc09586a706b209f4656851a8d4f1bac5b9448b850a2cca1dbcabd05062cca095c12b16f10d4e1a6816e81c3113c070412b8d62065c09542e78c9e2e6432a412b825604be739812e840f0304044412b825604be3b08b3282571e0c358894b16661d6c4dc82df0c362c2c3998abd06922d6462a86e70dc61c543a48353074229ec1838ae7147206cc2458b67025606444fc412b9472315437287650dc238b405184e511ba195c06580ed02fe0b9c3a68b5f095204a4095812f040e113403781570d4e2d2408783b712c51e0e0ca86b0858f0b1c7f446b18d6201144a5473386e21cca358c69f0f06252c3d280448a5b1ac429647a59ce6146a38fc35f02c20a9c09f838d16a61c7a3c1c78316e6063c28d894b032601144dc878f13f2140c55e8a7b01da1e763a983168f1f27fc51c47838dd62cc23b7cca718a91a8e35180a5014625ba351ca69014226a225fc6a30df1015602a84be805b015401646a780aa1a9a005c05500151a8e02a86a28a5b015429646b180aa1ac2352c0550d491d863498b7a8eb71a745bb474b81461b4226ec4dd0bca1d2a1a9c281040a0d4a3a7c4e908b61eca3a6ca6f07791d0636d8f3101f11ade35b86da8da3032c07d86d10da638b43ae8f7701d91cce1b78a908def0a0c1b88205120e1af2375c69f166518261478c7c8b2f2e9c4b4457d889e2d6228dc69116f512c607f825701f1105662480cb06fa0814379871d170609821e4c69116f10eb62ce810a87571bbc37886ad0e66288a1d4c3670a750bb628b86890c220bb218dc3911ced0c661dd85c885f711a401441078a260c841938e891fce0f2205cc51308c613c432f8e6706420c9c1e485971d110156083878f082a0eac1d483890172146c29386030b820f2447088c90fb613fc2278054817320941d48389082a02e42e083c8817323841d483890172180c7a840b98f1e140c3a780b909b205641d6805505f6273c18d83190ed61dbc37186f702de061407382190f8d10561d48fab020f23d4083878f0d2a23b21d5c78f07561a6c47843ab820e23b21d4c1070f061e3a15cc4f1017a19ca083c2b9020e0ea425888fd0cae02e43c784d902b20eb41d587e70afa21844b084150dc115f605c878f09b205641d683ab031e129c416857d10f912c61d4878f0572041c05c83ad07561a447f184b10dde1bac3b0831710ba063c2538829189221e220ac4150e810ea615c83a90dd623d4258c0b90f1e13640ac83ad0756196428084b08753041c0bb88d505720ea447a44158a061d321d4c0b91dd21e3c26c815907520eb41d586590a021d043ad888907d2385c2ce84f51192105422787da820f0ae4304878f020e22fa3cbc5ab12b21a0a394c38913460bb202ac0b90f1e13641d68055139d0ae63cb860911721d0c47087290c060ae40c7882485731e3c27f83ad05711ca6304872911711e5e361889e8c131e3c34c88f50c121e5c30c879d0ee222223cec6090f1e1a7c34c87a50f3918263c7869f11e218243c7869911c2235447a84ff0f4a22241f48079113e1d3c4128527017e164406847a58f1e02e477481130dca1d943d246098f1e1a6447a8797035e17c419183210c120bb23cec8f504f20c8447881af11a91e1e30e861300511dc62f9864e8e730fe450b446d88d22f7a22ac5931ccd096614f830904b10f061ff85a70ee1038e27783c08173038c05c879c858f02141638081004110ae22a842a817302e440142b982661ce44e640b98172064c083c699117102e647a87870f6e23c400d84f90a2e0ae43c1401b8a2e13e432f815f0a6e1c247d183bb0b92179c02f85ab099e11b400d8011020e02e406f47b78f0e1edc7ec88f08f6f064c3c147a587520eb426984748f3b01143ea477389f21d5a316c3950c5a1dca3cbc8f101c61a7c472457d8a0615f46244791872a1a2a3c7c0e311c91e1e0c9869f11711e16142801e8f0722e435088ec8ec3) (ReplayFast.packedGroup 6 0x11744118359074e0cb4058843907aa10dc1fe84310f0e1dd202ec04d06b204ec1d38331065a0cac404818f00ba0f4c07182b7016e15dc40886550f3e109c764859105dd02de026835902760e9c198880900ba038c5a3832b056e063c3a180b70f2637740a280ef1a35051605681450d222d8c05189c4816f01341ac813b074e0cc4404851100ba038c5a3832b056e0f4c196818f13161d0c405809d18723a040da80b70802111c71d8b75048610fe2a0890e84872d1c0ff806f028b02b43dc86910e82032c56540ad96ca2bd45038acd138e31243a981f880bb01341ac813b074e0cb421f805d0aee194c32a879f0c3a16a45ba82491d92010c7a780ad05520514010806102ad017621f804d06b204ec1d3832d00ba30ec0d988131c550176026813b06b220240c7880111c60e9c196843f01621d0c294812700ba37c4121854109f6334c68d80ef1bb92006026813b087e1d0c75a8e990d5e2dd40d985290a82243c27dc45109372d3c3488b50887f01341ac813b074e0cc4197832d0a3a20240c7898b0e8613ec0ae849b0f26286447182431c82049c2948541087e055a24dc80b093630ec0d988151c55126e61c85110a52160474081b5016e1004267849b093a2002408c79314323e1a3e2c4711bc90e8e33a87c50c9d04ee410804d05260d641d18f170276200e1e68577904a200a09dc65f1032194c32a86670f0e17cc25d820d0aee0f3400880170276204476348298f0e109c32748278d222d8a412c61d0b15208e3a1815c904301343a1829302b9207e165833e903b2df45b7481b831e013240cc6530f3e18743c3874d0b92083462944c78992131a40bc4451745205671d82ee90270f4c2d4481182c62692158c503056114a63cf8528901f2b2c406c6911599202e1248e3b0b5a14d4177480983260132403c7870ca5200e32983cd07a6162a400c64f045616665fa85fe898f131c2cc833e8ffb113c55745778f0e15dc5a947f7889e28d23f2cc3101460304537479789b225b22d7c37305062002026c04d0b5e1aae49b85fb8d42253a2d7c04d040624dc34c895304f20cac5e786190f2d080e49b869f12a101361018407009a152e3f285318d421a7c5c3411b901a02ce34c869f1715013610184070a62203433087ab04f22f3c19780b3079a01344db87f7101102ce1fc851109ee02cc3f1811b07aa11141fe45318406101c34c869f171626b43d58fcd04f22c5c5028acb06da0a0c62487f51c5a2bcc3a383431451080e29882030b5e1ffc2a587e48b5f080c29884630a3a18dc40685130f56186413c8bcf06560cbc2b38daf005217ec7f342038a621a8434c869f04062e245c3854b86ce13c405c86770b4e02f4236c5c71725080e34f86990a6218dc5c587ab040611b440142038f56080c40145318a961f5454085310ffe39cc3fe86aa8a6314c42a58c3b0b5e201440645af8fea14c62a585af0ffe26b43f2853115b62cfc594899504b22be2298c7e90cc214440af836509f21c242678531039210f461e47e5967e1a6c5a045af900e152c54087d50b5e20244f687e48b5f152c40585af101b2d0c3488b409017201c2a58a810faa202673986ab93d21fe428186aa900f152c40387fd0ffd201e2a587d5031a2a0440385010fcb2b6c4ca8b6b0fc9201e3d58b428fff2d0c34a8b3e8a971a8434c869f0a96202c23688071876200c404446d8d3e1a6435087ff170e2e2423687091f462e4c2d381a08fff1a7c34c87f50ffd202e40587fd1711202e61d87ab10132e2c402c3d30fe11ffe0548b8a8a971a7c34c86a10a961ffc402880796c201d450189c31712028c7398111159120164d3880315ea2dc45038b65138e3ba4281844f16d5200e739861904f22f3c19588030f2f1e5c18c4803938a2b2c5b18a05050603823ffc54b0d321a843ff8af114062e241a18373135a39cc0ba87db15920c1c400cb9b18911ffe2a5869f0d32080c5c585af89f20f4c2e44203935a39cc1dd8279179e05d41b685c10b5e2b2c5798a05050631241a182028a971a640c68bf30ffa2bd45b88b65138e2b341a18ee9089e028c14183710dce1b8c36a874901f60e8406083070a962c623fec0bf0a4e1fee31186828ff32a8462489e881eb13c407a47f788a22c6a3facc3b0fe718643418c3c8fe31d341f447ef8b0a23fa3f6c28312fd115622789aa839311540e447eb89ae13644cc42118f0e0842238cd6708e2376a3f4c367096a11a42fe86768c2b082430a47e79646028c4cb47e583f22c4c0898b1e8fc7058c69d47e1860e20623efc17302ad0ff61fe80ad0041176e6e382e11bdd11b627c836506b6171c2ed874d0cce11b23eec28313b51f6e1418ac88fb31a7c5b147d5889e2c823e9c4b51e3d1f462cd80288b5316a401443fd87fa00822dec5f30b791f3e6a1822b08061e1a3e5c57f0051062e1c8818a8f8f11a425047c58c261d321fec20b07f91f0e0a38f20828b051409d80208f83254434d894e8f7b281434d8a028f77281c3dcc69114091e3e3c78a0b0d3628323c7c6910d2a28223b0c9530d222542375c6eb0ec21e3c02846eb825601441ae8c67129601443d2812b080e1edc4dc89f902ee1bac5b38abd04fa28e462486ef0dc63ba457381b315891ede0c780508f4b064c02847838eae1d865bb869516f5172e700867f1bfd0ede37e8b5d0b4a)) (q (ReplayFast.packedGroup 6 0xfa42f985a7100b0344327466d8d8615022eecc3b1009173e13c8bcf0b560c8403e867486330d9c1dd82ed06320cac2ee86b30b9e19d22eec4b50b4e1d3433680d10bb92116398863c8927118424941b98372008229dc3630a75119e14f84669087182c2824841814e332c31e423189c6029c11886c8907f09fc00f483d8866127241dc43904e91d2e271874a8947128c51648398c32312c41a48378c3220d40948c4a906b18645e447d98fb22c82419c7fd124d20c634c8b20905f2a54416c10b14ad0b0e1a2837105851a56578869515e91c8e39189c6905739cc545482593861a6c4e248239ce608e2410c60b191d1d9e4e3869113890f261e48b7a804b00943b346dd85062542023c0470db9207e5c08b6e90370d7c33085f307d2169c5f247b9841e1ee215ac2b50f990b5e2f982d6870f0e1c590481992823f6c53648178d2a2d8240ac7d1126d204e73985449023265435089c2901729743508a8290130f4c213405388d2014a393c727140d200e54388018d3229723fdc96b150d1fc6543869515051fa63a98fda8fa31a644a942ff93a2168450242f3839e07f20c0c1cf1f8e0bfc094818105e51ee61c58d8286eb0dd4505478f93d21a64503477d86920d1c4af475594061a844f4474195f21a8458a45458a3a1ffc2a286a11711090e121899a8e4f1a5450147238d2a270a0b8c171075e2e3a389c44f12511c3e3b683a68887110c564470194ee096452b46ff8d362d82375c63d014e2702357ca850d362a0a326c1590dd23f6a318c44b0f2d17564d78177134d173e2f380288b53240431e891c8b23113c4a9457792ee241405389208ad3118c3f4454782c626ea242c2850e1d06ee27f8484808f011c0dd454382be28ba0f2c3830e4d00f60f2803c8a83152c6fa453982361c02294c04d0dd513ee104854289971934396406d8e4601b210dc35104350426183810880ff0d1403f448589a6310a044c50d0111100e1a88c46874f136428f43a389e214e21c3c6a116c10d661b8837313b90ce61b8837313b50cc61b181a10ced0a3e08589c6849313542698b54848718f4530422d8d422b22105c67915b507fe0d0867483bf135436986d50eba1df40e0c41b0956147a0ddcaa1050229720c2c40315a9011e0dd82851491010e0e080470086037a05bc51104163df202ec35502dd0136026835900ba0a3c4de898b070a0a3c10483d5102e077a000c00104860ce2058c5bf1c350176058805d122902c6058805d009a063c0c98e7f0712242c1b68b37016e03043e08909080e06147168779079a2d1c28f40b1809a064c0c78e7f07120cb402e80b705260d643b084070f2609242d388070b0213ec058414592a61a544a740b7879a02da09dc6651d1d02de02e80b7080e1f0405b804d00ba101c3a18760816f01341ac82931316017428e813b016e0214040815302aa0e9c195832d07123f040108fb7012e0f4c3468e990c621abc3e98e670f8102de09d804d06b20a4c4c580b682772d1c28e845d009a0d64149898b00ba0e6410b83a706da0e1c0a289091c8e27f46aa8def1bba04ec6e34145927e05dc4a2405d809a0174147835903fe05144c5881683ff0174026828f06b2132c0a2898b1cc5051602685d500b902b60ff822c80bb01740a280ad080e0a1a0ffc6950d362e2a077ccdd01de330a0a2c0ad080e01344ff805d10360f341fc851106b20a4c0c983a7065e0cc44d089b70f1e126c2288145056212120a2c6950d360ac456940ad815a01340a281fe815b01340a2851d1cfe0cac05685410a8d02b60268193031e39fc1b6832d0a5200bc0a28fb900ba1e4c72080c1074602b45018503030a1bbc371871313862bc477481f916a902b634a80ac874702b434a83a28a8f013402e852906b2262c2a34485890a2b422a3c3cd016d15060a98155010202147e0802108021a32242c691159d0ff61588b1113f908e61fe8ac8845b2e1c3488b888387197c1498359047208b42428fbf0cea0cfc0dc81c283ff3eac0ff44858cbe08e41168485037d14a602681451f560a4c0ff44fb8b2215742e74485903e19d20a2c1450aba017421fc3cd0b0d0e8e3488b86828b01341ac83a3131605120ffc05d0599051602e8485059a01340c983a3090a14440c7805d1d32393c21f8c2303fe01bc0458153168e3a4c25087e9028910fe2b485471d0230e421f4485809a0e8c1ac8cac88871a54566420d841a300221fc35904920cb473f443186f227f21fec69b15950e8e02e804d05260b34288804d07121fec34442ef96da1a6c5b742cd859a28fa143ca3f0d362902017c001005e090e2ce87548417197c2788ea8836b13542698b5682930ccc086820a8277094c17082870dfd01d622780750d2a2d9201dc03f00761212082c511086e041205bce47016d03960a48442816f02dc2b081fe816f161c0ff405d809a0d64633805c8163172425b83a30bce19b43e8405d8162200c058804d06b204ec1d3832d0a3a20240c7805d080e1d0c2c2858108ba2d1c2e480b70f2609242d3866d0f0e193a05bc5c912e23a6435787f1087e2dd2058c04d00ba101c09d8359074e0cb428e8809031e262c24786530caa1e7c30e85f30e9a3b2412483cd18721e4c22e8b471d0202c424f81551c1a37bc6e38d99179635da058c0e503fe30e46ef405d879a013409d851d00ba) (ReplayFast.packedGroup 6 0x247453b80a3054a298c5f58a1a83ff0df428184050a3a18f43708bb70d1903860c983890a262bac344827d009a18a415c80e1123a08141a881ff0b3a1baa15cc9010af625ca147c06d034202cc15c828f0f790ae60c982b90e4e0fa42ee89090b3a256c2db89d08573064c1c4851315d61a24484827d009a18a44e8820512b6100c2ce81fe846f0ae403682370341112e4138b6487fb205c5b24345828a1fc4065807505021dda11bc237009a064c1a286e11c5a31244a043459356136440c4237809a140c0c98237068a1d8407687fb0dde1b8c18b8766868b0d5c33d86810c821b2c1028281068a1c8a19fc2811d0d08de289823706631d0c026837d0a061f043578fb901da032c102828114290ae603680b306620ae44f8433193e21c9c28982370f790ae6320828f8e861eea0b7c451056101b60d080b3057201b43998b330d3e2de432083e901522d642ce89b90216211c53d406d9876112c19883fd06fa30ec32f83630be6385c1f485dd00da0c4c38484bb09a2167419d8397100600a41028595067e0a740b78699051e2d920b7c15b16422d0c4ca80a70cb20d44374816e87fb1e3c1fe845d93d21a7c502444b8fe6046a1fec5f306250cc661d87f303bd0ae60d080b305721ac20ffc3630d6607fa15cc51d0332013440587550a8a14742a084f91f460cc415c85fa866314742a08fa309f201344058545126e0ae62bd83870b4a11b4198422d89b2134c4da41d593d209fc4e841a19516068405981d5045a0ae21adc60b12710ae640682b9089613641fe89db0a520e0440783e91252169c1ad89fd025e04cc54a43fd8896136415c89df15a60fa432085dd0b4e2acc55f812f0b2224b454c813307f9112e40780a912fd0eb6389883286b71ff43208aca8573276c15c880f07d2385c2f98641067612cc25b8e85125214741ad80c1088e117448f865486b713645668a490fd21b6a15cc19312fd08b60ea8729034107560ea869f154107560d0822d03aa211c15c8aa0845b0684059822d13b607541f4859d06c617cc33b84f515420ae4524897f155e01e4189863d105e1cc455e42a588961a1a036c5f306c60a9c310848d19f60b54036865084df0d840d7422d834202a40eac59f1549068605980db13b608e4116844315920e241ab82ad15d619e432f8ab7157a095454a82a703aa2f140d0862b0c4a284c14a41d5829e088c2ba41a186ae0e24156865f03ca0a9c5758bc5143e18ac0ea81e31e0e0b5408b8213034108b60c9850301ea08b4221897f0a2608dc0268aaf0e26147c3bd86e30c7a2922116c4d909a625ea06dc22d154102ce06d80b3031e2a82113c76d062d036e06d80b3031e2b6a0e8c44f15c106de57a869115e506d61408a5081b7063c0db80b303a2036c33c851d0ada150206dc93701b60144113863b09fe0d7c1ca81610a3a1b342a081b5017e149c1c387d51652171c1ad80a3074e165c33a877b0b3a3c24371875d0a9e1062113c56d167d06de0c781d10a3a15b42a58363036a02fc1ad86ba805b0a9401640db809a063c14b862d04de1e4415480db036e28c20dac1b50a81077e08d84f50545074605981d1031e1ffa0e8c18f01662d0c37d84d90a02089c026871f00a2046c33c83e90b7a24dc57c8b290b3a20c43ea860b0146147c0ef87790ef61ec43b486e303a1089e37d8047023620041f483ad126d0746113879b0b8a074425845db8bb6366237dc18f0d9b06344ca468189ea385c0a2467b89ea101c70b87f08b6f0a042db453188a2147a1d6c205068b167420142b786be0ada151ce1702350a8613f897281e70d1413f86fa816703cc059822c81e702cc07981bd8d422bc2079c0b301e617ea0dac3630d9903ce150836301660e640de8529054619e40c686a1036a13fc1cc838701e60eb44e141bd854202cc350818d05060d8c1cc85451016270c05f85b706b606f2151c6cd0a890a8629880b381660a8c33d892f05421f4233dc2a3016619ec34c831915e919ee294867b0b7a0a843408699138d1a0634c84d909fe2d9422783ad96d630c2151c2a312520a8c059892f031a24041b1891d0fa21b341f483ad12810a8e05982a3151606344bf839909b21a0402884ff14920c5c371877b1c2e13d43fe851e8d031eac15cc69915990a8e0598681054602cc340869905060dc41cc873d00a2294457a8205062e16dc3d380bf0a4e1b84371859d15ae16d42e385c10c061c643b487490572097c1618ae505c21e6a39ec7ab15e91a060c686991c2e0fa427a86810b72271a340ce1709ea0fa42ce8699050616dc54385b980fa02fa2dbc2050805167e34f8aca856f17d415b8b390caa193c1558ee08a131a7c57942a3831a260a059c56d01650a861ca881a84af030455a40cd8a1219641be8205069618f43708e2d0f621cf475086db053a0a8c15081290602180c34085b90b6e095c066414d82723c62008c011001a0532296cb0f19a5130e2b28028855b12ec261884d004506a61918c5c82330ab408c8f8a819b08141a586eb10821b6c2cf81a9019e0334296475989be0a9c78382d5021e177c3ac42f182660bc44e646bb8b8216c433a45218a421aec424484f9f4e3a1a01bc5a5006d213633386888f9338b43e486c090970eb41f4400b97de002a097c5f3025d21261a68980863b0c747c48520822f045c0908020908f))) (q (q (ReplayFast.packedGroup 6 0x57c39c849a842b243452c41e797e601420eac3070b9d071627f8226835707e418b862c82bf13fc298411f840a26fa081c461094a147a062c1b10ca500de0ad8205019a066c2d04009801215b401b80c50012027e28e801b033100de004856d1ce6031422e809f0a52080c004851d0206195c26b869f069e1fe455086f106fa1ad43038539006e28ec0af811f0c0605bc72b8b1a823f027c1b285290266031410182f10f360944594822909e6047c3ea872102f5057e06282f68207031422e809f0a52080c28e8b4115960a0c00f866d03cd027e739800902061e9c06281e7017e16d429386030bba080c023815f0d3e2a8404f818d0b8d057e5a08acb060e085461286f68207031422e81030a7239cc06285dd0406002402381ab02562f3c2da80db02bd06ae1bc829f02b603144e6801f0dde2d042de8aa082bf167c5504103818a181a06dcc4901960df442740c98b860e9440240c58e52002205bc4ff12d900de0ad831e8013002428e81d50a82296c01b8051135a1aac4088529017e16d44058741013e204c06d40379ce613fc0ea851d0a82002452d881109b21aac01b8407070e113c5b581f8806f075428e85410012296c40880bf0b6a1aac023880b062e1b8438c803715922cfc04f820506e21d0452a8260806f13fc0ea86ab0a3a15040048a5b10221a84249822716520e8c3ea40099ce614740ea8541018a1c2427c815f02ce1d54355800900a214a44d68037167e2b2423583430b5d00de3aa86ab0a3a150415986a110162a842bd80b7070d00260ea87550d5614742a08009080e0e1c22784d5006e0ac456440378d420ac45504009801207540238755167e007c10c8740801314740ea8541018a3e8c3aa86ab0d42163c40587f915422be42bd86f301960df41c3871d006e0cfc2da8008818b075417b409f86ee0a7c1a68159062e028410282810dc21b9c4df87190e2a12bc32d865d067e097c11280c1018a03240ce81c5013e06ac094810283ab063c1c482391cfe272410c8389047239fc294825903aa2c5212cc58f145508e6739825905de08e43b9875712b625fc26884f508aa0ac212cce7305de08e4328875709e213d421589e5140609644fa442b89b2059c281842b08a208441a986e11c5a312455c8ab10c620f3455444518e020c5c22886e10cde0eb2228c503044d10ae21586a708a119464d682ef04720d744c5827d0eae13c427a845113a215f411384ff13f115f622789f088a3059c21586a30afa1b3c55e442b8a06194433a87fd0e1e07e2177c23905de1dcc48042ef84721d5c27882ef129626b44a783a79292096449942ef929e124c4a442398f821ef42818e730472312434086ef0dc61f0426c8ee9074e0d4c0fc82ef08a2027421587390dfe2d8a1d3ce2d0ef20e9a343c6af10461f0462480cb06fa1bcc38e8b83067d1a060c988248ca303b43a986508ceb2ac42498aaa8ca30d3411d854f0c5b3ba453342f1853e0de4178462b8bbe107a2d7c3070b5d185630c86528c0f147433645cf868638ba2c1c81300d90d6e29b835a8a13118c1e68f6686b70c642e7433996862ca457c838106b50b0e7768ada857f271c34c8994837b06f456d42a18a122b6a0f3cc5715f107562c78a3e81e7179420f40a786720a8430381d5014e03cc1f4859d03ce160c3018c8f026620b458241e794ee042c5aa40f395c22b5c4228a50814f079c37086e70dc638b438a8749139a2c1452b8b09014e0b0c20f82bf01e507560ea89f110962742150c33908d626d44ad82a10266007c64789830c06160c1f4460f88d6256c28289828c0f276c54a81a10f2a2ada0f3cee9161220fc53b41d5868e0ce44f289f503aa278418381e68bf70c8c577420b939a1bc435a813309fe2cfc3038e3d0b1e082c59441d786020c0c19181d70839177652e869f150914e628e8539161a2c5a2e3c9950d3e27122dec6570f990eae4e6813302b60d0c00f8307053e0eaa13fc9cd1c5a1d1c379871d0dea04cc1b9827f040a0b0c03f825d095e0b8c645454589a614c20efc1df0a890a8e1518544858b0d3416245a186a22102193c5451b11038624780e0855b0c9c156416182c21852029c61300a501b6159806c87570ddc1d541c9896e072200ec6630039165e06e87028a2b0d7400986cb0b4a15fc40344a99b8a380c75b8d9688ef12a423b44ef96560ec458e44538b422d0205bc3f9016d04e62c28be0823304e408c431f853e0c7c4e643fb8286055a131c1cf14fd07560ea89da8423098c22941418f6e13bc0b0851502823a4c108866507f612722cac577128d148614f83090a410a86150897e881b0a9c307840d17b5160e03e86848a6b02a40cc41e59c2e12ec259864107d217cc32f864f00fa1e2c19d85b10a6a16540f286388a97152c4db454f8f3a304a137c26f0a9d15d659a813315f9153e0bb81988a97064c53c42d786c6197c16b8117854e321c08b84b182ca1ee2121c243164910ae5a6869b169d100e21b8274868b0fe42154227844e0e9a198c28514350ae62c18028851f0d5c4de4237962e1a4458c41ff8b0a0802036c529034202cc07089f900da29ec2bd894a80db01b4070812b16b2190427a878281c301b411b81a1051e013407083310ec215ec3fd40e181c2101407a81930a06135415c83450ee20fa470b85f30c3a167425b8e8503fe) (ReplayFast.packedGroup 6 0x17340594037801201dc1ae8013006e029420381d1032600242ea82b118ce0682052c0a500ee00241ae89bd144902960c980130012068462486ef0dc600244c1831714a100de00486951ce6004c03b8009034200dc2038ae1089e13541584037802600240d08c490dde1b8c34a8077006e0c5c3b9898280ef00240db807713fe289203bc009036e010c00481b7006e004c0da8414808739cc0d0403780122942009c92f0013004c00480431006013439984ff0236101c28e83270c6e00dc12480b708c201dc34c8b65089e1e5c28f82bf0ef21dec27c87091f4638b43b185c90bbe169c23983b1031a2d443c7857f139a031423540778012004c08d80431006013439984ff006e14741938637016e101c3ea8797057e1c242ef84f9049a3e8c5a182490376147c0878779031a037c716878f0ff208f411986db06720e2c06082768087002400980430f1e01dc08180370012004c021878f0696136418b86e50dc61cac3bd80e30cb21a6428080a515f20a7c1bd864d040a2a8408f87d5044d047e009800915f20a7c26c80370a3a0c9c09f80b70226151458d8beb0bbe0b24004851d00260c9c01b84d9027e02dc2a28b1b0b0a194c3cf811b09ea047c2d28413100e122a09fc037001214740098327023617c40a08beb02be2c6a08fc391006e002428e8013064e046c37e8673016e177c2a2841f1636014404584130d16099c0ff40a581c61a6401b81030012004c021878f042e04fc1c680a50faa30143c4804704ad038e01b83170dc61d2408180090026010c3c78b43050a075458c813f071a02945b2844f174a1212052c0090a3a004c193811b09ea0edc0eb80b7036218842d287330c5619ca03bc18d057d017e2b183028087140c10b80090a3a004c193811b056600dc03b83690e123e8c02181af0bce167405b810300be1a640718b21014a0a942bd8b1b1542022c2c284130ca60bcc1e6848a81c7002428e8013064e046c0d785a5083a16040718339023d017e004851d00260c9c081811b00ee0da40d780b71f46167438485e70566085c02180370a062d0c142837302ea110419d8b6500be113c05282a50af628b45a88acd0182022c2c284130d1a194c179848a82eb3e8c1b485a5083a160407181750f0a047e4038050820700240098a430d3228c205bc01300122ca434c8b7080ef05f428e8013033100de00980091029004e0c9801300ee0d7405b89bd12c9004e03b835d016e26f401b811f02ee063c253801303a6274453b811303561b8c3bd86e50eca1b8426c81590012140c2a28a1d0cb2298c5368103079a29ea0e9c037023e129c03b817706ba26f400981ab0dc61dec0c781d31392089451c85030a8a0f3451942258fee07120e9c11f00ee05dc1ae89bd146d004e03b835d09ea19dc2ef801302ee28dc20f83d31471047e03b835d137a002416640b7806e01dc00480b70e4605dc0c789b509a6047c22a897f0562256a08fc077001202dc391818f006e0d7420386cb0b4a047c4bf895b18921bcc38e897301960dfc1a58281040a291c14e829f08d609741c181b11169047e00489c6816f00dc03b800902b2136408f8177031e074c114822502263ba437086e50dc61d943bd82390cb2140405b89d113e2040c29440b79dd21b8471684d918920eb405b8a4884733ba4371877b09b208e42be89d5009a27ec28f42399dd21b8471684d918920eb452580b7816e14a2112c0090e2e2adc5aa81f90dc238b4112422980120c5c371877b045208e42be81c5140e14042a289ef079a27e211cc3170dc61dec3708e2d0a0631242a283ad038a2a9c1e68abc84530c5c3708e2d00121c5c55b822581da27d20e9c077023e05dc1ae840700261b2c27a85a50cee177c0e98a77083e29ec3c385610ca5074e03b835d09ea19dc2ef86cb0b3a047c0bb80370b6e0c5c37286e30eca1dec55b841f03a611dc2a241d3954e145455e411f806e01dc1ae80090886047c1fe81f90dc238b46248139831e1c9a08fc0090d96101c2ce85b70fe100de0c9807706ba00dc4de8914806f002403b8145031e2424480817712923ba4371877b0dca1d943708113166e056c4858037023e250448e8529016e040c32c8590823f04e44804037806e002403b8145031e24240bb89491dd21b841a6815b12a61964494811f126504e603b8009028a05dc4a4835d002613d433b85df083e0f4c4a54037842e002403b8145031e24241c181d304fa0a5409c894112a600dc4944139802614bc071c581018901de0c980090ece1d84056818f0f76140c11284a70ff60c5c3708e2d00ee112c2d980bb01c608dc4e6812b01aa0f4c414881d0c620f3424d40e380121d840c780770896113c11284a70ff61eec28180e3103a18c40e2849b01e70f3409540e3801202b40c782250ec2129c3fd80d7062e1b8c3bd84d90232154c1e4815f09361ae40ae829104c501de0048761044a129c3fd83170dc61dec3708e2d0f76140c03b8237139a04ac1e6849b0a8a20740ae80e3065226f203bc0090ec2089425387fb062e1b8c3bd87bb0a0601dc40e854509360f341e480f3171610d4520407780121d8405684a70ff60c5c371877b09b20acc2a983c902be126c39c834500ee05741488138844b00243dd850309b21d8440780ed0dde38b4371877903f20c5c1a98ee908961fec04e881d0a52)) (q (ReplayFast.packedGroup 6 0x2b6c497814513061bbc3718c3115c20b7c004418d8a0e24bc0b08adb028a260c004850f031a1bbc3718c3115c23bdc0a289830dde1b8c6188ae108ae00220c6c92f01da20aa0c5c2df15c106263498af280130024574417b801229f20bbc00916b505d6004893a82df032c19f41618012065c574415f8d2e2bd20aec00903222ba20a2c009032a2ba2069c9c50d3a270a05fc0d3016702fc0594093812605e20a1cc390e4905066fd8f4b1a3504fe33186650051046e08d85851229046e616856d027e04dc08d81410e52275a0a0c11b028204fc09b874f14220bb42768389079a25e454e8a9b154a1cc462a411b828204fc3a783770286032c50882ed09da0e241e68b2116822ccc4ca811b18a9050e39489e8828304fc30d872915f104fe22c8585026e28843a78a3507321ecc29f84ed1482259462a86e11c5a0f340c880511826272209bc137027104ee27585c882730e4c7ad41378c223f12097c3211e25047e2f88f66823b1a4c4e3411b8ea62932088c13b101101160048195008903761c985cd01ba3f7a058c0b10bbe18fc2df8e1c820709f41368046815b02b459f40f78a5a03dc70683dd1c0503de1f08aba81c708ac5fa40e189b6302a06fcde10c92373a06dc6dd1255034e5c38b3f0d262e2205fc69d0d1e2d0a05bca410d3a28c2059cb8b0d2e2d02056c285150501960048065129902a6004894c80f70f6403d40a78d26281a052c10f08f1027e14183711736304a03cc19500ef002407b407580120112036cc3115c1013638681cc8087050c7eb40378a861e9200dc5cd07261332009c35f0962045c1538f07190e06e2004c51d001200dc00d811b064e004c05482c28027002401b801b0a3a0c9c08d80130d321f4477682bf03be0fa426c834716ca167411d859101461b9c371875f0ef60702009c009002600dc00d878f01660e4408d865f0a3a0c9c56d82a30be60fa425984b70086058410480d9180e0aac0c580d304ee04dc11e8d42808700dc00d89950012010c08d851d064e01d4009878f0166200c0e281e6808700dc49b401b8026002400d804300da296c05489e08037013403680770c820fa442385b9006e01b402680770be6006c1898051108e385c25980790cf2190473980a680ef004c00480a480db004c01b800900ee1172026c013006e00243aa88130165010e00980370a3a150452d87548037004c01b800900ee27a2009c037001214740be801302360c9c00d85351dd9006e0048013006e2b6c28e8327023602a477140139ce601b40218013009a01d40be80370012147428b801b0a6e1b0c18c835b03a209bc053805080eb00dc00487d50c822b6a026c0430026113c224817d006e002428e82a10fb206641b08bd509ee04742ee817b0a2e39cc1fc81a1051616d403a401380da05f401b851d040614d4009404380da05f401b851d013e14d40268043006e1f6426a8e7300120ac40d0409f806e0024150806d02fa027a026c06d006e080c0098e1700f217cc2688313017d010e0368037001202b43208203016e01341b084f7023a05ec04e8111008502de056803700da19041018009016e0d845ea84f7023a17740bd809d01b502de056803700da190410180090fd602da06dc21d008502b60368037001214dc150406d82b600dc004851d0d5615040de80ad089e204c1c381a100da101c065880b04321d0413f820a815b00dc056838709aa002435580b78562010a056c0370d5600240de851d0a82101c40580ad1022047406f809d043a204c0d040ad806e202c00481bd0d5607142c140758502036a026cb2d006f02b401b81030c8201d4071818f07d217cc05480b70cf2038402689fb0b3a256c4fa89f101460a944f78beb1391038605680370206190403a80e3031e0fa470b84b7096617cc054833b01c20a3c1c28a0104fa195403e858b0afa256c4e88ab50182247a070c103015a00dc00480e103c9040e03a80b70271038e03a818f121101d6056803700ea0fa432080e30c120cec14785f303ca19541e6858a81c700dc07180ad00ea385c268864107d2140c05b8679001201b407081a118921bc435a81e50b4e04bc158844f16ca2d5458284610266182c24a40e3806e01d40718385015a02a405b8609051e2f8c199864107d20b5c4a0807d0a06254c2d483810dc238b42a48e9e81c700dc0568075016e0fa433c800900da03840d0837d03ca169c0978953129224cc714882080eb02dc01b80ad0cf200240a2819302061fc433d84a700ea038c0d04103816e00dc0a281930e46002418b86e11c5a31240d0828f059902de056803706ae0e241568aeb016e0e2440d874303c9038e11682b0816f02dc0e18fab04462b1c34140b7806e02b43ab8fab044613d42e085b1169502b605b80ad031e1eea056c037016e02b43b083990012038c0268609056e06842a5816f0936040c14987ee820702dc0ae40e3806e02dc3b08503015a1fec071828f0312064c40e87670d521b8c3bd8545093603cc01b80b70ec202b43fd80e3051e062440e838503261d9c35486e11c5a02841a8835708c207144e68449089e08dc225840d0eb22f04481842e81c700dc05b8761001201b40d0854f03261d9a05bc0b7031e1ca43de40b78e5202dc1c48e7f050d02fe4998e29086102de3948686806f00dc004818f13c102964f08077817e) (ReplayFast.packedGroup 6 0x27c4029800901921e545aa415b826e2c840298009068605dc0818b63032227c45ac802d013e2abc0ca89ab06e613ac30d8b6502b62d5477486e10dc638b43a48ea10d7a04a4062c0c514d9056e0bb861b16ca0dcc0d78637064629b435e87470f9228d2081c177032e014c00481771642040c30d8195160a26ac064810916a904e60ca89aa8207040c590405382ee06544d5813700a62c8209bc19702ed040e3498b6480a705dc1a3819113e20dcc08183a10e8e38b40bb819113e22e545b1869316ca186c3fa8053160904260bb87e11dd2069c5b186e30bbe1d247ca8a6d1dfa00b2081c177172a2d8c0168283155e1a4c09b8b6481932c844d58161027205dc0ad8009020627c4084802d16b20a0c4218aaf16ca03247e24161860e00240adca350aae17d45f5413986de0d1c1d0874702722d64081810913e104e67168177139a02a2084c177005a139c2318429001201245b186570d262d947e68465155e04a40844103832205da067cb21160a2d8406780090d3a2d8c0bb819113e21a5c2c78b6501722d62067cb2116c219e4066c69d16c502a60c889f080a727345ac402d805a24240c880a8805b02a40cb893700a6254c0168697129d00b6067895100f2240402989530cb224dc1b9802d01520334499830708ce252c0248949034e177c0818f951239040e183829f058a137c216821b03a90336067895100f224040298953005a056c3eb8103129206bc31b83b706460c8448e89410b52033437089150f9224a2081c0a9019e254427580791202014c4a9802d1dd21b847168ea10db604a406080c5123a245408181390eb624a209cc0791202014c4a98659126e0dcc01680a9040a08c40cc40c58b9214bc30f805f0189033e02989530d2624da029c937005a02a4330850f019e252c0b6894f0c363f3430c819504f224cc480832f060e04e4029895102c225242738e930f021302029c0a904f20c8419584eb00a60634733416d819e252c49b802d015201e4480869d12a226b405c83a6819f02a42878937005a01e448080cf129e1a74186858f12a224cc0cf86bf178e18941f88139923a24dc1b9818f0151033e03c89010152143c016861b126614143ca860312921a2409c8321125206bc1d5865712a100b60b6802d12a6064c004402d805a253c0548197126e06240548009032e24dc1b981951202033c016894f09d60d8c2708e670bee17bc3a2894912660954185894b031a24740c7c0470d9206620c6c46d0e99062634e8950819f033c0b6c189126d033e054800900fe2544016869d129d01fe2758c1e805b00240ad80a9172a25440c489370692065448084e50d26254c30d8933031e1bbc37183bd031a252c28381a10c9e195430b802d0236162a016c0a9001206240ca8b9512a224040ad89370692139434989530c3624cc0c786ef0dc60ef40c6894b1c52141c0d0864f0c0605b408786f506e6195c3eb8137125215bc48e820500fe323c35680cf005906863d480a9172a25442ef85f50cd625242308c1b0816066616f8940831b02a45ca8951031224dc349818d12a5064e05486930d2e25445ca894e831f062449b89cd129602a434e894f031b30ec0c5c683106906260cb80a882f7065c590416187321f8434e869316322c543d58b0c82bf0a0c55b8acb152a1f844bf415d9b8a381c12d8d50828b335c664825b198d04b60bd812d03222742096c12d14ba0dcc03c8973068e29ec283817b123a057c52b861b02ba2a1c14d8297028a0e2c0e7869300122a1427581610dc238b4526818302df03040948fc705fa0c8c333870282c308ec774816082bf0d1c0bd89cd0dde1b8c11d82df14d9057648e8a5d06e605ec30d8a8702ba2a145ca80091436057c37786e31dd207e40b0ca77076e29b20afc507149a04f40c180c106d629220aec69314b905160bd8b95150a1a4c09b8a86825b065c0bd4107822e3c1a061c37d0196213c60940a58aee02844d8407385fe27c2036c9731eea26aa003c337000e0b4a005c1110a2238c40a78e92801300240ae89e08013058456d800900162b9c0398af1014a2bcc0368ae502be02e623184eb0cbe142c39f80b9099e164c083867105d6159c5e4406d8012029457984eb00e62bc40058ae70a1624bc0a2898302c22b6c1a3837309be030c57a89ad15ae0c2c2928449025a2a2c14180cb07421ddc3a48a510dc6101c036412d82c201cc0618e7315e9030e578869715b502960398af102c21a7456d4073801224bc0a2898302c22b6c03986ef0dc630c40c540738012002c573816115b601cc52880a515ea0f4c09d8188814b058456d892f00162b9c1b980091f9a20e46288a8a80e724bc0b08adb028a260c004800b15ce0b7c5708c310dc21c641b9807315ea3f3441a8a8b0b6a05ba039c92f02c22b6c0a289830012002c57382df15c230c414286e50eca1b9c3af86d50146138c2858ea10d2604a457984eb009213145088ae508922b7c1d88c2b01fe105c2ce806f095a19cc0ab85df0149002e497816115b60dcc0a2898300122214283818d15ea063c09e8a4d139a060c54580c10186031c56b8129025a14341c582df15c230c405186e70dc61b543a4869715e212f40c98a51050a1af43498af309d61314508844915be03fc039800b0621064e545838b001208243498af302760fdc0ed418f82c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec0238d071bc6379c33f80a483430854016411980ee065c28881a10a4900ee03b84c11e06051c03b846307aa154c2738119032e10cc081849d02ca00840d1803b02ad07460e8802c80bf394402f85868393072424e407f80fe078c6f0421988fa3cfa10ac19500a5083e0cb807684170b640c642078f022b620efc325064209cc21d81de840b0c847bc404d85d201320ebc1d7005908061008b6e8407034c4ca420196da1a74594404d8a56156c02687a083ff059401041fd9e8e0f940fe41a1935a07dc0d0807683ef18840a387d283e3012c6f541e5809611d20efc3211d7101d62858e2d040e1b6a00dc1d304fa01d400d81d080eb077c0f8807483bf077c13e81d3087207920f8c50d0a4a13ac60441e7809610620f2ce630805077e0cb807483b7083c10480b483af1f6c59f417182e210620e9ceb3146107461988a30839b0ee403b41c588b201da009c38b002506ae2e884c2834313ac05f416382ca058c35c404587be0112038c07100890656226804483030f6c0224175876a01120b7c3b3008902962bb80a481870a0406140dd801e03720afc4f102e901fe2b18a70800f0ca4003406580fe01920acc53b00c904de5ca806482270e2c0c040ab827e284a034c05100d204aa005c077032a04dc7e68743008e0c6403b82df01561d0c03b813704f20cbc7e688350c361fd428986190226148c005843d0355044e76e81a1029e0024016815f02de06f459481131aed04de03b8279065e3f3441a861b0fea144c3a186190cc218ec41c82df087a0c4c0bd85ab0356148c72383cd008a053c0a986150ae20f0c09b81c51bb904de09b8159038a35da0acc02d02de37bc0ac8db51c26371c15e8734838b05bc01641c38c261f1a0e0c2bd001106f63f689948377149403b41b989d201da0dbc4cf0333143403b417f847e16c2052c0a514e505d62f68b8c81ef0ae410040d981ee0fd402240ab879a0112025c3b10089004e06c8012808b011458d819702e9011603b82df00ee0664016817f1602014c022804b169a1a745a74045808a01dc055819f16a102ae0228b5100962d340db807707320e3c29d800901562a9c531830d044105fe1a3836f00962d34185817f05060e843a486e31862014a0bfc1b7154d012e0da8079133e06dc03b804b0c362c041cc80ab154e24f40298c310dc61d240ea8adf172a05fa0dbce7300972d44022c0450732012a022c077008a06d616f8076808b01140da40bd967a0f4c05e41b58d2e2d320d5c5990c9d06460518052808b19f40c889ef008a00b20d3c4b516fd06862858604808b014c5a88045172a00244cf8c310dc21b8c7168749027a2a9c51984eb0732056c58089cd03aa014472483d3027506660ca899e82ff06440ca82df133e0dc402989ef005a30c406586e11c5a304c0bf8837025505d603a81748037082400d4109836604220c9cee90f5a13720c6c009031a2e1c2f28b6c831f08047cb81f6831b17842f18b6e814b085c05285948207197c081418b933a08540508990831326544e38693138905ee2738ea882ef0a0c34b8acc82df1134029401d8cee00742fe40af86ca02ba0b6c1790fbd05a601f8e9082c3064403b41599bba383466981f5053104e605b8a3e826f0f642ac80f682130d7c15585eb05a9040e33080be819f0c8412540a7814e2812066ca410d3a28fa064ca0301531a745024053826e014c0048b2101922d6406680a902722c12054c177005a03245ac80cd164202a40bb8053001206544d58a3506de2e545b184e5068e273428381330dde2cec37187a9021e3f6c1de8a6d013a06cc2b7897d04d503360bb805300122c845b0869716ca033458280cf16aa1a7412a8b6313e20e5429d40cd82ee014c004838f0a760332064c02d164203245b0816d16c205dc0298009032a26ac5908487019e2d5426f869d16c613ac1b1853f00fe06442708e67089217bc4f88aaf01960a0c3bb818d14d903260bb8053001230ec064818b16c903260bb805302120022029c2b300a605ec0bb4053801205dc0168195135603245ac8169032227c41b9816f16c2014c51a815916aa3ba43708e2d1826293455780c1020613ec0b0415982ee186c5b28189155e0a0c0ac4189820618dc0b041598cb20dcc0ac8693027a2d8c37786370e2229b405082b482df03245ac8177032227c40168343061a1a5c04f8b651ce62aba0b4c0c916b205dc1cc819513562c14183805316c2033c2908b54819305dc054816901922d841868177073206544d5834306e60e843a486e31dd22d54067851902db1a5c5b2416981922d840bb802d050a0a0c5368aaf02d22d941c983a9019905a634b8b608193014c18380c916090586536834702ee059c0508285017606444f88a3502ee13ac30d8b6500a6056c37786e31dd205a45aa82c1057a1c6c2f88d0b03e233e20adc1cf07163a840b786da820705dc30d810316c904e60bb861b16ca04265ca81038d262d8a064c177027205dc30d8b65019200245ca813716c61a4c59040c9828e05dc28586211d262d54246819113e2186c5b28ee90dc238b436d8177032227c451a81cf155e0316065802c80a705dc029800902062d8c275819113e204dc5908373019201240ca8b55135600b477481090dc62c143a481470d7a0312064c0c902b62c12064c177032a26ac5ac81370322) (ReplayFast.packedGroup 6 0x166c3278397013a02ec120859d0bbe085c3a684c70566001c15d8da70056374c6dc8d871bae34f402c867f009900ae18887371caa00ac0d68d64800f048406d80a48007022c7668033000e0724042808102a601e4107822301620f4c010803b0005001e0038155011602141e3825f000201e41078601018e167404a818d1bee2c545b68af104da0c1c0c98996824f07240408085016210cc0ff849c818f00cc0e480850102083c1118437016200840b2818508660f4c08182fb099d02c60e4815302aa088c2198546812b05540458085078e097c0038601006607240008081041e088c05881ef018e008421987e2800f00cc0aa808b010a020403c820f0552001c04a40c782ca10dc200849d172e02fa04ac2611d9a008400181b306be0b4c1958437185202fa003c081010a0aa4010816502aa001c01981c901160f1c12f8079041e088c7668401099e11a400181b305b217e41e9874c8007072405d80d7008e000a02acd1d0c96343a019c02d02aa022c04283c704be014c0458405078a021403a8079032a031c0fa81f303da36d40cd803302ea012c0ce8217040a091c01589b302f2024c04a82630df2023c13881270382352c6b7815300aa36420e0cd551b8e35dc15e8a8904a637720cec08b00f201d420283c50176103a019c4051bd600cc6898247133900ce6fe8db51bb2087c0cd89b302f2024c131808f1a9e049c6b98033035a054c37c80551b29031e0458405078a01d4207808b03e210141e2819503ee058403c8075088a02144d98179018e06740f48baf1bd6098c6da812700120af46b9419d811606542478dc30aaa37ac0aa81531ae60b6c6ca40c7880a02ec10b8179011e26cc0458195010a05d402589f51aaa031c06581c11b8e06742aa81cb0e0a3954352802b1b6a06cc0938d77020211ea0e0c179136607a45d78def04c636d409381c11aed07de04581951c1907c60458405078a01d403c822303e2101403a807902f2103a0f8c4050802111c049840e804b137c012847883cf088c12f822d029e04945ce8e928303055406c4075844609ac0168223049a079c0f8807500f216cc0fb83cd0786085406c815500a637cc0c089c30146346c11f820a83ef3c0421f41f1844214220f3c075044606d4119824d1a8d01d60b0820f0446093400581050016088c12681e71716079c111824d041e2d04111824d005a07c40dd81b900a630c43708e3b00e907c60f38223049a01e44e241e783e2079c0fb82330b3a00b4349820f036a2ca402981930ede31540048aa10dc230ec1fb807483ef01e40f38693041e26520f3c1e7005a002c111824d00f206ec0dc81f700a6271c71d83cd011206843f241f7841e002c5a141f18016088c1268161041e04120f3c1f103ce1a4c01681e7050a002c5438283159a08240f88079138e290c13e859d044608cc0dd8b710372064c0c880090f5e30ec72085df07ee297c04441e783e200b40058223049a0584107859d00f204144ca8233037606e40fb819100361ebc1de85df0dc21b9c5f5875f034238ec03a8b2f03ce2c920f8c223049a07c41078b4083e300b4111824d073e08cc0dd8b6f0372014c1e68195078607c2136c309060e2d1212fc46304bd06067088e1b03023822135c1b90375098e05d80951c5501de594804b00a500ee01d807684c339a403b425f9db201da03ac07500ed09766168076817b02f403b42599daa01da12bcf9300ed03c6078807680d301a403b41a7834e01da0bdc17b00ed094676e80768093012403b40b9817201da08dc11b00ed09362628076827704ec03b424b8e7e01da124c74500ed08f627080768473108c03b42379de601da119c4c100ed08c627e80768113022403b422d892e01da115c53f00ed08a65b48076844f3e5403b419f833e01da112c6d900ed088e28580768443139c03b421d8a1e01da10dc45b00ed078e22b80768393148c03b41bd89da01da0cbc4eb00ed05c66ed8045199d046621b883a820b029c4f440ef942201da074c6c700ed003604c800d078d01061e6804081c7138c371875d02e1017e0378c8101d203ba00ec28d1cd500060a38077032e0f4c08c81050082017c000801d017e065c291845700f21444001803b86ce3e4c733874d0ba21f1a001c10301760a5c1ea84330006127423f82111a0d00760a38077023201040cb81030a460f4c0de801d00760a6c7e381cf066a06a40e4403b823201e403b8457003a02ec291803b037a0e2c020819702060f5421986ed0006127419287c31eb23e4a00ec1bd00ee065c08c80410206148c0a383d30a22004c1b385691cce1284313874c8003051c03b81190082017c0cb81030a46115c082803b04fa038c00e8001017d007613e80790176074406b82c680030e2c000877f04120d9c00e40e384fa01dc08c852308ae051c1e981970a22011c00081bd06ce3e4c733874d0ba2038a0dec077023201040cb8105017d04863d781bc808301dc08c852308ae051c082844907a600ec0cb807902c2144424686210eea070c3da83d5086e10cc21c84a10c9e13242ef80290b163f1c0f681eb02ae01040108127030a084c09b859d1f6e027409040db81b60a0c56541bd837a00b2090c02d0242014c08e8acb138a1d2c502411d8f5e04744ca4121814a0a0c5668693159502964ca87af1681010609080410b32)) (q (ReplayFast.packedGroup 6 0x431d864b0c86004c3118629041e009c0cb822b000e07140f1805b078602043a68922804f192c323863b0c8600140008013079a016c3968e1a802738741e6805a8003004c00286470c9618ec000807f041e02cc57c819700f20c240b0802d132a28c40048007007203d403282610bde01dc5508027006603bc0da8ecd005101de59482230376112409e86ef01de06d402980770146038203fc20f168500a605d8d1c804f169c14681b301ee063a000c005041e02cc0cb80ef0001004e00282230c760e641cf830b0d2e0c3403c80b314862c64004802d138e065c000814702c20a9c13081bb04361b0401c859d0892014c3a58acc800b0014009802706161a5c58c4027841e001400980b30c762be4599830902c2002401c867904aa2ca2009c005041e02cc0cb86430c7601e40b0802d00a200e40138697070226540148013001228c40ad86ef0dc607e403dc1b500a5004e32f82a70d8a0d8c00981071652045c64781290d823c940ab4029954204f406586ef01de06d4371821500a618f42e280a303f2297408786b700120cf40e940278c7601e40028161041e00e402880b30c86271c5a1839f073a0e6c1868a4300120a9c362806506c62dc42308c8f0eb204a416881b30d82055c14b8014800b083c00286470c86192c739821d005208ac01384370d09009e31d807b032e009a014c0290c76387403dce1b0ba215ac31a4029843a18ec02d80f100a600a43428f511c46157471d832b06421624710808b005a33640e280790376384c110841101d618046928d5d186e36ea014c0f100a6014403c863b1cea157c01485890b5a06942e88e1f0462071403d87510c7606ec7088221010d001610e86470c9618ec5e3820f000a39cc03c805100fe10dc0dd8221037218040298e111c76387c043c4110012080418e820280ff3d0c0cb819f052e011c6f0802781de3942002c161041e3d0c312838f0c8e192c31d8159054e00ac03c8051000a009c739807b146217e43a8407b852e011c6f084cb1bc9009e153838f02b208745e385b50c86192c31d839f01a60e741cd869d005a03341008461191e04a450f86c100fe2b2c3ac80c306be2a12002c20f00a2058431d838f02b200ac10e8bc70b6a3d0c2378125010e001434e802d02722b2c19e80c31509001615982dd0c9618ec05b833d061e0a5c02387370e7600546f08d670b762fa46678e51004e01ec0028114810f18941f840838ac2081a031c20f017d00f60998af88073280c4f48697140d00ae06489e8804306641284015816a022c07380150042021c01c80e9034100867888dcf079e058c0aa8021005612240aa87c5146d00ae0038153041e06fc16582cf007a3c9409085d101560cb44b481370056287c604402b82a6031a010c153018e018c0da80211b4e06640a980e7089201e4072815505ba06a40418179012602ec2008447042e08340d586d71bca037c015408382aa054c03181a91e0e0b740da80211b4e039c22483cf0332001c1078ce70106379406b86c3049a302206bc0e708923b0411582310c01018e0da802101ce11240b1815302aa398c0ee82f905ea018c06b86b9034e0432041c0e501be0992031c07902f226cc05d81db01ba018c0504021879e020c0a980790242398c0ee85fb07160c040a68333055e00840ec80d7017609143a68e3a8243054c18182bb1455039e6ee81c5016b001c07287990e0e054c18180b481cb001c6a240c7841e001c0288161145627240998d8a816b194c23f82bb1629005e2c680171f6502c60e28706814b083c0c440a1841e3022046c633071639bc0a8808d0b2d016e728805b172d02761418acc8133012c6f6409786e60dd204ac20f00a101ae0358098811b18cc2b2862f0bb20bf2042c22700fa08da040c297008e013203acb9f193a011463b406187860664219842080b715742c34057833206ea026c1711bc100fe03c8178801f372470c825b1ab1001e0078007002b00fc0308f0e801f054c026801500b6015c007807505c2306460b805880eb054c026801500b6015c0078c6f18da016202dc04d002a37040a98d8505ca372c6208c3f001e01660e4883c802b00540aa825f00b200040da805300962c2202cc3eb001d015e53a82e105c6367a007c075009a001c0a9807904520f34000800f034205e420785db144d0136003804c802b001c00a804d9cc60f34000401582a6001c6f6804d02aa35d46cb810102c2123c6e2805b026a1b7c38584a9002a0fb45c2824f038d01366cb82dd05c2398c6e2401598f605546ba81531b2e37b463b8007091e00540e483eb000210cc731849d1b8a3af4705401580b2054c6cb8d5100ae37b4003815500f201d46fd8015009a345200ace071c0a018463d8d751b2e31dc2478039002a3c340468e030a7a15440408e0b0932052404282db1b8902160ee8e6305f20bd4072822f07a1020632280810ae501666a8800700b200e403083cd0119020636f878d0af1016668a804d086e37ea026c0e70059005605a80bb012e0962007c00f002a0232019ca5d01422652003c00303c6000c0dc82230375000e0198003000e194c30e813f024d001e0a982230006070c005863b00660724045808502aa0f1c000808100f20584107848f03ea07cc0f68581027e00a41ff87a30fc6133c0108213087210dc09381190f9e) (ReplayFast.packedGroup 6 0x1b6c094803d01820e2c04484bd0b6a1f2c66080c8802301040b080108083083c0da83c300f2014c05d8087165200960258d148017083c00583cd165206d41e18079009e02ec04381970cbe009c0038433008206d40298079041e012c5de8d0d0f0212740db815719da193c68c845f021e0b942ef8025130d013e03c80870176014c2d9816b0096051468b4043841e009c689804b02d5006e0da80cd01ad005e0b0820f00360714013801702361614604403d807a014200bc043038a009c107823101b2194c04580168087083c0e28027046206d41f28653027a04e432a81e101a6005e00b8c088037006c0da820f009e194c327804307863a0c7b283c70c6e17d40578053019e04140528157168604a475086ef0dc6041c07d8adc8087006c03c804f0ca602042c0864f00862e5c2e08683084e0282021c01b00f2013c32980810b0204ec0da820f020a037404e805107ae01ac61c8043007a33ba04ec01b0ca6160409d820f036a01e406e8053034202ac0b5804b013a10dc0a0409d836a194c2c0813b00a6083c0b5804b0c9e2d0c0d0809d0872172a04ec0530bbe029406e8b43168204740908aa10b3a0a3473e8275046a0812040c04f0c1a194a027c04f000e1e62027c1b5009e3d94144404f8102013c2b5813b00f206d406e8499041e06d40298e710342016404e822102d6012c0e48dfa813b06d4029820f00ae10cc055816d02d605940258c7b036d016668d8bc317820162040c20f00f215ac09d804f014a04140da80dd00a639c430181a100a20f5c2838c3902ae043c07c86e10ed2346c5e18491178210cc0e4845f036d013e2b5813b0c06083c330800b002e01441108021086e10cc1768023036e0db422f89e90a0e03f4107800b00a21b0c2ba81331619006e0b08079013a0c641dd808100362e5c02786530b161a0c050c10900162b641eb830500cf1cbc0ab404f8236194a00dc09d0632020400bc3bb0016198400b801107ae019c17680d1065e2f441ff81c9036d0046361800b036a071408d801b07ea1954027801102ad006e73986c3041e054c045801b0532031a027c04f0301005e25a80ef002d02060058661036a088411880210142020432986550f3210cc738815700ea02e2040c1b50462083c05085570016014473986c3019e193c05b80d108be1acc2ce82310c9e180c0da85570342014c0a3808112b6138c05180ff01c61b9c3b5875f083612ac2484147827e1bbc37180ff0c1d04fe07b89cd1529033e2f48b9d0d062e5a050c6c30016033c7b283f30141033e361800b0caa120474180a195da0f1a04ec1b5013a18dc11880a700a602940d0837309c6028c07f86e10dce38b43b4875f01420ebc20b84ab030604a40b483c681430dcc31b820f014202ac02889cd01b608c431b80ab019e083c0288507027e193c05b860308be124209fce450e0e0c0a067c2310042088432986550c3e10cc38383d70f3204fc19a83fb017302e40db40ab846206d400380d703ce01d406640a18252053c4c4825f00a1027604e813b0ac215ac329409d814206d40d0820f014e014c052816b06e6138c05180ff00961b8437386e51c5a1b543af87650832105c25584ad01da060c094809d078637b423a8473073e043c2ef8471051a0b9a04ec09d01ce01bc0ab810f004a19a456540a1836a083c0e28027014e014c05280ff0dc238b40a3814d02920714013835f06e603bc25d81b5041e29344e680c101b6022415383cf1d3238ec05580cf1d560894050808b1cb5053607784bb09720714013820f0efe0f3406d89cd00a1051e0da81c5004e014c07f86e11c5a029c1b9820f028e0f340288a4d139a030406d84fb1811051e0e28027014e083c0a38149879a01420a3c1c5004e06d402980ff0dc238b41b9820f149a03040448e99181217fc5f540db982a2c5a04ec09d0d26036a0a2c05308a62972075c0eb025901de0cb822b01de01da074c26704d203a209ec057037200840b483ca8273127c329401180220f2a01dc199007500b63df802c80bf017c01640dd81ba00b209ac331005904be0c8802c80e301c40164127933a00b2092c1770059027e04f802c815b02b401641218ede00b208fc7e7005900be017802c822f28b40164091812200b208ac7dd005904460cc83c0821b1adc016410783f200b2076c0ed005903fe618802c81f7315401640f98b8a00b207bcc13005903d611d802c81e306642a640eb850a00b2051c0a3005903a60cc844681cf03fc01640e581f200b2070c0fb0059037e141802c819700b455180df01960df425140df805a075c3688aa2813b027401640cf825e033c0d9829881bb064405240d784423da2069c3e703f901861f1806081030d1c040400d87ca0032066c2210221005e24c801681930e041df40c3832e248a05cc5d3043102be0de80ae816f088424140b5832e047a043c18b005902061a1877d026e255203bc199032e197c12580b9001639cc236805b000e08e40408781007501961078e73009b0a5c02380790176341a019c449131e2a5c0eb89e70e9624d2007c00f02ba01140a24029853201340e9802c8037006c0164013802600b2006c1b50019009e0cb805680272a1c1428b42800b034c4cb40018002001432580130466088431d8027193a10cc7d84027817208cc0f383ef00b5004e0008e73000a))) (q (q (ReplayFast.packedGroup 6 0x2c002800302ce021c05d8ecd00a9002e00183730016003400080530d922a1a006c6970005002e001869700250026003825d02ce00240da80ba80130f34002812b041e0d5400481cd00a603d43708e2d01ee02fc0058011154100260da85b2800f083c00681b5000e0024007805316822a8407d86e11c5a03dc079400f836a001c005400d800a06d410781a1000e00240b3817d00a6138c0518b4101f61b843738e2d0daa1d7c0058aa1018a03b407284ab082e3b34022801f0f263562005c0051ce602fa003c20f0006097410b8167004e014c05180c30b4e002c003815502a63a0c04a80011a1e35c46f68d9302fe00fc01a816f026204046d8808f1a5a066c25f400b8186169c1b3800b123205fc756802f000a3b3400c80b1023207ec014400b800a095c65f800b1a2a3b3400f400b9782197c0304009801600241b3823d033e00341cc813f00ee01a2005c0091ce600540d0800f01be002a00ac009001a004673983cd025603dc007c0030d3a2b2a006c6ef0dc603fc029400980060e640598003068e0dcc1b38009001a014c34b80c304ae08c427180a301fe16742d385ed03421b8437386e305d638b43af874908360e842558125148629141fb80c10039003600080028013000c0cb80530d2e030c02b80ef014603fc5b8859d08921b9c02585a2800b18ec001c00d012a000c1078b3f002a004400281e3001a083c00481c500060f0c0b080391ce6016c00789dc802b00140f1801500a5003e0e28707086e10e4007401586e6141c00b8011000a071427180ff0dc21b947168765030604a40ab810f002a11840f24011800605845018011002f01e400b4011800a078c029820f00de141c010801b000a078c0e2800900f2054c1e2800300222cac27780251b2e02ec0498143026613ec57d4011800a07142248011002a0e7c04c4021800a112400181d701222b2200dc00503c604ba002c02700090056004800316d9001600680030256083c03c8005017e06d4739805302c200ac00a86e11c5a03dc5644015814600240018b6d185e03ec5a2400d879a000c766800700f200340e481b5001a10dc00a8075003602ec00c8003004210cc24e8b9700c50086107810280330f4c00c401b836a014c00a80090006006c68a804b16d9007e0228d1c8037028c00b4019832e197c3c0803a802f000c4e14015836a00241e1400d836a0684004800300ae06f4029800701b23d2c68d80a3138500261078009046610dc00482330006118c0da8103001a123c110843307aa05ec01b81650046068c05f80bd02220844078400d886605ec0b2842502e6097a004c1b5041e000c028800d1ce602fc33c801504fa02b41b382570bda0fdc18d8039167e2e240048843147e052c58a40158006005403c89c2802b000c006823100a239cc59f805302c2025c01c81a101fe0044370806f1c5a27344c48b150252055c0918a3f039e02347e34011814603fc4a180e6801b014411881a10006075c03c8161001a014c002802b167e00b40628ac8801b000c11881a102c2003403c822100ae075c33c85330b3a004400a89dd13e6278c4ae810b01fe274c371819f0e9207540194015800600441ac800d00f2075c283801515622b8c062801f022e2c1c0cf8210802b000c008800d00f2075c00a82110146067c4c2801f131d0056283800300220d64006807903ae019408b819f018a00cc00f8a8c802301e40eb89eb00a6047c065400d80f2075c01c8b3f13862b24005c0c5005a014a001c0170006002c11881b5041e006c02480d707a600bc2d9842701aa0a5a005c16100f206d410780510016014c0438065001a09f402381d1002216cc052810501aa138c02e85070dc238b400a81b1022500560288105139a00647508afe802308c401081b5035e17c45ae80b5064a077c04285d70a36122a006c1b5004201e4107800b010e019402980bb02c208c40d08011018210dc3838015001a01ac2b0804d19de162c38186c100322d740af8638803300f40824015836a01e4107808700ca058432a86530e3615ac2d98105084e031406a8aa08023021c07086d30dc6255c0868242801706d402980eb041e01440da80790176049c68381b5004201e40938065041e0a5c14d800b0b661c6c0d7807d03d60c84192843904f5002e0b080790dfa035405280a701fe0dcc3708e2d1312273409480db03623f1a001c017036a083c00580790176000c0e280ef004e12dc26881610b66014c1e6812701d6004400a8019052e0a6c07480d28033083c0288127004e16cc05d8d051a122ed45dc812d103e1024039806d15ee11842838ef0802b083c72d829b00310046045829b0029000e00b81b500f202ec00581a1078601ec09380410022000c073804f0096001c65d400380f202ec1cf8135000632e2008c017001606d40d0807900f6049c0088041078602ec02184390062017c1cf8d068063005c107829b086e3454038848f036a06840228d1d1a1e016469081eb1a4a33f433f8030808306d40d0807900f6049c1e180bb00160044021820f01d600940b581970cbe04dc02780e700823452027c6d30dc603fc4da404180f201bc0228d1d1782020c033809a802306d4032400b841e06d402080ef037a021c0e280270b661344005805102c20044052810500ba1b8471687b101ee2a8406a807f1d42) (ReplayFast.packedGroup 2 0xc2c1d08e7302290016000820f000a00e2003c20f00020014013802a8003000c03c8001000e083c00589950d2e271c03b8e73012a25fc062809f062a0d040c38008801700141014009849211aa003c007001206d410781a1001600340018373000239cc02980470d9200b40628a48801b059c04380648017)) (q (ReplayFast.packedGroup 1 0x410789e90002000c03c895a8007000c0f180068007000402980a301fe1b8c3a4800913ca000400180050152067c0324009800600041a3800506de) (ReplayFast.packedGroup 0 0x2c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28174 : (runProg 6 (evenMask 217) (s28174,get4 s28174 0) p28174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h114 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4174 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u92 92),Z5306,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6202,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2998 u114 114),Z7746,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u76 Z175 76),Z4434,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1204,Z5502,Z1204,Z1204⟩,⟨Z2182,Z6550,Z2182,Z2182⟩,Z3237⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1409 u92 92),(R (R Z5668 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2385 45),(R Z6971 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),Z5122,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2663,Z7320,Z2663,Z2663⟩,Z3765⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4234,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1111,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1111,Z1111⟩,⟨Z1961,Z6350,Z1961,Z1961⟩,⟨Z3035,(R (R Z7825 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z261,Z4502,Z261,Z261⟩,⟨(R u29 Z1260 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2238 u108 108),(R (R Z6634 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u76 Z499 76),(R Z4812 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2470 80),(R (R Z7018 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5154,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z6003 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2754,Z7489,Z2754,Z2754⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4302 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1141,Z1141⟩,⟨(R u103 Z2019 103),(R (R Z6424 u44 44) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u64 Z3057 64)⟩,⟨⟨Z300,(R (R Z4575 u56 56) u120 120),Z300,Z300⟩,⟨Z1323,(R (R Z5577 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2320 109),Z6736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3353⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,(R (R Z5748 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2525 49),Z7110,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩,⟨⟨(R Z934 u114 114),Z5186,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1756,(R (R Z6074 u44 44) u108 108),Z1756,Z1756⟩,⟨(R u103 Z2827 103),(R (R (R Z7581 u44 44) u92 92) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4367,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1172,Z5463,Z1172,Z1172⟩,⟨(R u45 Z2084 45),Z6472,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z347 u72 72),(R (R Z4679 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,(R (R Z5621 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2337 45),Z6903,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5073 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5811 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7217,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3691⟩,⟨⟨Z988,(R (R Z5243 u56 56) u120 120),Z988,Z988⟩,⟨Z1837,Z6132,Z1837,Z1837⟩,⟨Z2959,(R (R Z7667 u44 44) u108 108),Z2959,Z2959⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4183,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),Z5310,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1927,Z6222,Z1927,Z1927⟩,⟨Z3012,(R (R Z7751 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z183,(R (R Z4455 u56 56) u120 120),Z183,Z183⟩,⟨(R (R Z1224 u20 20) u56 56),Z5514,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2186 u108 108),Z6562,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1417,(R (R Z5689 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2398 45),Z6977,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3503⟩,⟨⟨(R u80 Z758 80),Z5128,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1583 93),(R (R Z5870 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2676 u114 114) u120 120),Z7335,(R (R Z2676 u114 114) u120 120),(R (R Z2676 u114 114) u120 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4247,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R Z5358 u20 20),Z1119,Z1119⟩,⟨Z1969,(R (R Z6374 u44 44) u108 108),Z1969,Z1969⟩,Z3042⟩,⟨⟨Z270,Z4510,Z270,Z270⟩,⟨(R u93 Z1286 93),Z5548,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2302 45),(R (R Z6646 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3320⟩,⟨⟨Z512,(R (R (R Z4822 u56 56) u72 72) u120 120),Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z7051,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3564⟩,⟨⟨Z900,Z5159,Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6030,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2770,Z7507,Z2770,Z2770⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4314,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,(R (R Z5427 u56 56) u120 120),Z1145,Z1145⟩,⟨Z2030,Z6434,Z2030,Z2030⟩,Z3067⟩,⟨⟨Z306,(R (R Z4607 u56 56) u120 120),Z306,Z306⟩,⟨Z1332,(R (R Z5581 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u109 Z2324 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩,⟨⟨Z554,(R (R (R Z4885 u56 56) u72 72) u120 120),Z554,Z554⟩,⟨(R u29 Z1504 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),Z7116,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5204 u20 20) u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6084,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2831,(R (R Z7612 u44 44) u108 108),Z2831,Z2831⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z5475,Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R Z6502 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z359,Z4706,Z359,Z359⟩,⟨Z1380,(R (R Z5643 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2357 109),Z6912,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3456⟩,⟨⟨(R Z692 u16 16),Z5091,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2614 113),Z7233,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩,⟨⟨Z1021,(R (R Z5264 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u99 Z1850 99),(R (R Z6144 u44 44) u108 108),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2975,Z7685,Z2975,Z2975⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4194,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R Z5314 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z6252 u92 92),Z1940,Z1940⟩,⟨Z3026,(R (R Z7800 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u1 Z195 1),Z4470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1232,Z5526,Z1232,Z1232⟩,⟨(R (R Z2210 u35 35) u44 44),Z6610,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,(R u64 Z3267 64)⟩,⟨⟨Z465,(R (R Z4788 u20 20) u72 72),Z465,Z465⟩,⟨(R (R Z1437 u12 12) u20 20),Z5700,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6987 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5139,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1593 93),Z5962,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2708 113),(R Z7345 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4258 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1125,Z1125⟩,⟨Z1975,Z6390,Z1975,Z1975⟩,Z3047⟩,⟨⟨Z292,Z4526,Z292,Z292⟩,⟨Z1304,Z5556,Z1304,Z1304⟩,⟨(R u45 Z2312 45),Z6668,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3325⟩,⟨⟨Z530,(R Z4840 u72 72),Z530,Z530⟩,⟨(R u93 Z1492 93),Z5738,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z7083,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3574⟩,⟨⟨(R Z907 u20 20),Z5164,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,Z6046,Z1723,Z1723⟩,⟨(R (R Z2783 u114 114) u120 120),(R (R (R Z7515 u44 44) u92 92) u108 108),(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4334,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,(R (R Z5439 u56 56) u120 120),Z1149,Z1149⟩,⟨Z2048,(R Z6449 u92 92),Z2048,Z2048⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z323 u39 39),Z4654,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1353,Z5585,Z1353,Z1353⟩,⟨Z2329,(R (R Z6841 u44 44) u108 108),Z2329,Z2329⟩,Z3392⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1508 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2576 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩,⟨⟨Z968,(R (R Z5218 u56 56) u120 120),Z968,Z968⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6108,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2921 113),(R Z7638 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨Z148,(R (R Z4406 u56 56) u120 120),Z148,Z148⟩,⟨Z1195,Z5479,Z1195,Z1195⟩,⟨Z2156,(R Z6512 u92 92),Z2156,Z2156⟩,Z3204⟩,⟨⟨Z366,(R (R Z4715 u56 56) u120 120),Z366,Z366⟩,⟨Z1386,(R (R Z5647 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u109 Z2361 109),Z6927,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3463⟩,⟨⟨Z696,Z5097,Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2628,(R (R (R Z7241 u44 44) u92 92) u108 108),Z2628,Z2628⟩,Z3733⟩,⟨⟨Z1028,(R (R Z5281 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1857,Z6152,Z1857,Z1857⟩,⟨Z2984,(R Z7706 u92 92),Z2984,Z2984⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R Z5322 u20 20),Z1096,Z1096⟩,⟨Z1947,(R (R Z6268 u44 44) u108 108),Z1947,Z1947⟩,⟨Z3031,(R (R Z7819 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z232 65),Z4490,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5531,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u99 Z2229 99),Z6620,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u76 Z489 76),(R Z4803 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1472 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6999,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3536⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5146,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1606,(R Z5986 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2720 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4278 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1134,Z1134⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6412,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z3051⟩,⟨⟨(R Z296 u72 72),(R (R Z4539 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1315,Z5569,Z1315,Z1315⟩,⟨(R u109 Z2316 109),(R Z6720 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3337⟩,⟨⟨(R u76 Z541 76),(R Z4859 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5744,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z7099,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩,⟨⟨Z926,(R (R Z5179 u56 56) u120 120),Z926,Z926⟩,⟨Z1735,Z6055,Z1735,Z1735⟩,⟨Z2805,(R Z7567 u92 92),Z2805,Z2805⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4358,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z5455,Z1160,Z1160⟩,⟨(R u103 Z2061 103),Z6464,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z343,Z4667,Z343,Z343⟩,⟨(R Z1357 u92 92),Z5603,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z6867 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3413⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5068,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2588 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩,⟨⟨Z979,Z5230,Z979,Z979⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨(R u113 Z2934 113),Z7644,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4415,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1199,Z5494,Z1199,Z1199⟩,⟨Z2161,(R (R Z6543 u44 44) u108 108),Z2161,Z2161⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z375 u16 16),Z4723,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1404,(R (R Z5659 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2365 109),Z6956,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3488⟩,⟨⟨Z714,Z5104,Z714,Z714⟩,⟨(R u29 Z1565 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2652 u20 20),Z7268,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3758⟩,⟨⟨(R Z1037 u92 92),(R (R Z5299 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6178,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2993 u114 114),(R (R (R Z7716 u44 44) u92 92) u108 108),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4175 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,(R (R Z5307 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u109 Z1917 109),(R (R Z6206 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2999,(R (R Z7748 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z176 76),Z4450,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1209,(R (R Z5503 u56 56) u120 120),Z1209,Z1209⟩,⟨(R Z2183 u108 108),Z6552,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3255⟩,⟨⟨Z429,(R Z4765 u72 72),Z429,Z429⟩,⟨(R Z1410 u92 92),Z5675,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2386 45),Z6972,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R (R Z5123 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5867,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2664,Z7324,Z2664,Z2664⟩,Z3773⟩⟩,⟨⟨⟨Z35,(R (R Z4238 u56 56) u120 120),Z35,Z35⟩,⟨Z1114,(R Z5347 u20 20),Z1114,Z1114⟩,⟨Z1962,Z6354,Z1962,Z1962⟩,⟨Z3037,(R (R Z7830 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z262,Z4503,Z262,Z262⟩,⟨(R u29 Z1261 29),Z5539,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2297 45),(R (R Z6638 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3317⟩,⟨⟨(R u76 Z500 76),(R Z4814 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),Z5722,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),(R (R Z7019 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5155,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1640 80),(R (R Z6004 u44 44) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2757 u56 56),Z7496,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4306 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1142,Z1142⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6426,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R u64 Z3059 64)⟩,⟨⟨Z302,Z4594,Z302,Z302⟩,⟨Z1327,Z5578,Z1327,Z1327⟩,⟨(R u109 Z2321 109),(R Z6737 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3357⟩,⟨⟨(R u76 Z546 76),(R Z4873 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R (R Z7111 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩,⟨⟨Z936,(R (R Z5187 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6076 u44 44) u108 108),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2828,Z7589,Z2828,Z2828⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4370,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1175,(R (R Z5469 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u109 Z2110 109),Z6474,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z354,(R (R Z4694 u56 56) u120 120),Z354,Z354⟩,⟨Z1369,Z5622,Z1369,Z1369⟩,⟨(R u45 Z2338 45),Z6905,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5083 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),(R Z7227 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨Z1016,Z5244,Z1016,Z1016⟩,⟨(R u99 Z1845 99),Z6138,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2962,(R (R Z7669 u44 44) u108 108),Z2962,Z2962⟩,(R Z4043 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4186,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z5311,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,Z6226,Z1934,Z1934⟩,⟨Z3018,(R (R Z7752 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z187 76),Z4459,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5517 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2187,(R (R Z6602 u44 44) u108 108),Z2187,Z2187⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4783 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1420,(R (R Z5694 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u109 Z2409 109),Z6979,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3505⟩,⟨⟨Z776,Z5133,Z776,Z776⟩,⟨(R u93 Z1590 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2677 u114 114) u120 120),(R (R Z7336 u44 44) u108 108),(R (R Z2677 u114 114) u120 120),(R (R Z2677 u114 114) u120 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4250,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1121,Z1121⟩,⟨Z1971,Z6378,Z1971,Z1971⟩,Z3043⟩,⟨⟨Z272,Z4511,Z272,Z272⟩,⟨(R u93 Z1287 93),Z5552,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3322⟩,⟨⟨Z524,(R Z4824 u72 72),Z524,Z524⟩,⟨(R u93 Z1489 93),Z5735,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),Z7056,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3566⟩,⟨⟨Z901,(R (R Z5161 u56 56) u120 120),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6034,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2780,Z7508,Z2780,Z2780⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5430,Z1146,Z1146⟩,⟨Z2041,Z6436,Z2041,Z2041⟩,(R u64 Z3070 64)⟩,⟨⟨Z308,Z4611,Z308,Z308⟩,⟨Z1342,(R (R Z5582 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u109 Z2325 109),(R Z6818 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩,⟨⟨Z557,(R (R (R Z4890 u56 56) u72 72) u120 120),Z557,Z557⟩,⟨(R u29 Z1505 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R Z7120 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩,⟨⟨(R Z959 u20 20),Z5211,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6086,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u103 Z2832 103),(R (R Z7616 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4386,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1186,Z5476,Z1186,Z1186⟩,⟨(R u109 Z2122 109),(R Z6504 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3183⟩,⟨⟨Z360,(R (R Z4710 u56 56) u120 120),Z360,Z360⟩,⟨Z1381,Z5644,Z1381,Z1381⟩,⟨(R u109 Z2358 109),Z6920,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3458⟩,⟨⟨(R Z693 u16 16),Z5092,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1552,Z5846,Z1552,Z1552⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7235,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3718⟩,⟨⟨Z1022,Z5265,Z1022,Z1022⟩,⟨(R u99 Z1851 99),Z6146,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2976,(R Z7689 u92 92),Z2976,Z2976⟩,(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4198,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1088 93),(R Z5316 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z6254,Z1943,Z1943⟩,⟨Z3028,(R (R Z7801 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z221 65),Z4471,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,Z5527,Z1238,Z1238⟩,⟨(R (R Z2211 u35 35) u44 44),Z6612,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,(R u64 Z3268 64)⟩,⟨⟨Z478,(R (R Z4789 u20 20) u72 72),Z478,Z478⟩,⟨(R (R Z1438 u12 12) u20 20),Z5701,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2420 109),Z6993,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3530⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5143,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1594 93),Z5974,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2713 113),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4262 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1131,Z1131⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6394,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z3048⟩,⟨⟨Z293,Z4530,Z293,Z293⟩,⟨Z1307,Z5558,Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z6680,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3328⟩,⟨⟨Z531,(R (R (R Z4845 u56 56) u72 72) u120 120),Z531,Z531⟩,⟨(R u93 Z1493 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨Z920,Z5173,Z920,Z920⟩,⟨Z1724,Z6050,Z1724,Z1724⟩,⟨(R (R Z2786 u114 114) u120 120),(R Z7517 u92 92),(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4342,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1154,Z5444,Z1154,Z1154⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6451 u92 92),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z340,(R (R Z4658 u56 56) u120 120),Z340,Z340⟩,⟨(R Z1354 u92 92),Z5586,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3393⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1509 29),Z5797,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2577 49),Z7131,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3633⟩,⟨⟨Z969,Z5219,Z969,Z969⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6114,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2927 113),(R Z7639 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨Z154,Z4410,Z154,Z154⟩,⟨Z1196,Z5480,Z1196,Z1196⟩,⟨(R Z2157 u44 44),(R Z6520 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3205 u128 128)⟩,⟨⟨Z369,(R (R Z4718 u56 56) u120 120),Z369,Z369⟩,⟨Z1400,(R (R Z5648 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2362 109),Z6947,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3464⟩,⟨⟨(R u80 Z708 80),(R (R Z5098 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1556 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2642,Z7249,Z2642,Z2642⟩,Z3735⟩,⟨⟨Z1031,Z5282,Z1031,Z1031⟩,⟨Z1860,Z6154,Z1860,Z1860⟩,⟨Z2985,(R Z7708 u92 92),Z2985,Z2985⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4218,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1101,Z1101⟩,⟨Z1948,Z6272,Z1948,Z1948⟩,⟨Z3032,(R (R Z7820 u44 44) u108 108),Z3032,Z3032⟩⟩,⟨⟨Z244,Z4494,Z244,Z244⟩,⟨(R (R Z1253 u72 72) u120 120),Z5533,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u99 Z2230 99),Z6624,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u76 Z496 76),(R Z4804 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1476 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),(R (R Z7009 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5147,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1613 64),Z5990,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2731,Z7371,Z2731,Z2731⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4286 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1135,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1135,Z1135⟩,⟨(R u103 Z2013 103),Z6418,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3052⟩,⟨⟨(R Z297 u72 72),Z4547,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1316,Z5572,Z1316,Z1316⟩,⟨(R u109 Z2317 109),Z6721,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3339⟩,⟨⟨(R u76 Z542 76),(R Z4863 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),Z5745,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z7100 u44 44) u108 108),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3586⟩,⟨⟨(R Z931 u114 114),(R (R Z5183 u56 56) u120 120),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1736,(R Z6058 u92 92),Z1736,Z1736⟩,⟨(R Z2809 u56 56),Z7570,(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4362,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5459,Z1167,Z1167⟩,⟨Z2067,(R (R Z6466 u44 44) u108 108),Z2067,Z2067⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u103 Z344 103),Z4670,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1359 u92 92),(R (R Z5604 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2334 45),Z6889,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5069 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2590 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3671⟩,⟨⟨Z980,(R (R Z5231 u56 56) u120 120),Z980,Z980⟩,⟨Z1830,(R Z6126 u92 92),Z1830,Z1830⟩,⟨(R u113 Z2939 113),(R (R Z7645 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4418,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1200,(R (R Z5495 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2170,(R (R Z6544 u44 44) u108 108),Z2170,Z2170⟩,Z3209⟩,⟨⟨(R Z377 u16 16),Z4730,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1406,Z5660,Z1406,Z1406⟩,⟨Z2381,Z6959,Z2381,Z2381⟩,Z3489⟩,⟨⟨Z722,Z5108,Z722,Z722⟩,⟨(R u29 Z1566 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2653 u20 20) u56 56),Z7308,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3759⟩,⟨⟨Z1038,Z5302,Z1038,Z1038⟩,⟨(R u109 Z1905 109),Z6182,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2994 u114 114),(R (R Z7741 u44 44) u108 108),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4178,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1044 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,⟨Z3006,(R (R Z7749 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4453 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1215,(R (R Z5504 u56 56) u120 120),Z1215,Z1215⟩,⟨(R Z2184 u108 108),Z6554,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4767 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R (R Z5676 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),Z6974,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),Z5124,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z5868,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2674,(R (R Z7325 u44 44) u108 108),Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4239 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1116,Z1116⟩,⟨Z1963,(R Z6358 u92 92),Z1963,Z1963⟩,⟨Z3038,Z7849,Z3038,Z3038⟩⟩,⟨⟨Z263,Z4506,Z263,Z263⟩,⟨(R u29 Z1266 29),Z5540,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2299 45),(R (R Z6640 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨(R u76 Z501 76),(R Z4816 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),Z5724,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7020 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5156,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1646 80),Z6006,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2768,(R Z7501 u92 92),Z2768,Z2768⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4307 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,Z5422,Z1143,Z1143⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6428,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z3061⟩,⟨⟨Z303,Z4602,Z303,Z303⟩,⟨Z1328,Z5579,Z1328,Z1328⟩,⟨(R u109 Z2322 109),Z6740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359⟩,⟨⟨(R u76 Z547 76),(R Z4874 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5750,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z7113,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩,⟨⟨Z954,(R (R Z5188 u56 56) u120 120),Z954,Z954⟩,⟨(R Z1760 u97 97),Z6078,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u103 Z2829 103),(R (R Z7590 u44 44) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4374,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1179,Z5472,Z1179,Z1179⟩,⟨(R u109 Z2115 109),Z6478,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z356,(R (R Z4695 u56 56) u120 120),Z356,Z356⟩,⟨Z1370,(R (R Z5634 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2339 45),(R Z6906 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2612 113),Z7228,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3710⟩,⟨⟨Z1018,(R (R Z5254 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u99 Z1847 99),Z6140,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2965,(R (R Z7670 u44 44) u108 108),Z2965,Z2965⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4187,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5312,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6238,Z1936,Z1936⟩,⟨Z3022,(R (R Z7797 u44 44) u108 108),Z3022,Z3022⟩⟩,⟨⟨(R Z190 u72 72),Z4462,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1228,Z5518,Z1228,Z1228⟩,⟨(R Z2188 u108 108),(R (R Z6603 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3263⟩,⟨⟨Z455,(R (R Z4784 u20 20) u72 72),Z455,Z455⟩,⟨Z1426,(R (R Z5698 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6982 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3506⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5134 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1591 93),Z5954,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2678 u114 114),Z7338,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4251,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1122,(R Z5360 u20 20),Z1122,Z1122⟩,⟨Z1972,Z6382,Z1972,Z1972⟩,Z3044⟩,⟨⟨Z283,Z4514,Z283,Z283⟩,⟨(R u93 Z1292 93),Z5554,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2306 45),Z6658,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3323⟩,⟨⟨Z525,(R Z4825 u72 72),Z525,Z525⟩,⟨(R u93 Z1490 93),Z5736,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z7060,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3570⟩,⟨⟨(R Z904 u20 20),Z5162,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6035,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2781 u114 114) u120 120),Z7509,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨Z87,Z4322,Z87,Z87⟩,⟨Z1147,Z5434,Z1147,Z1147⟩,⟨Z2043,Z6438,Z2043,Z2043⟩,Z3080⟩,⟨⟨Z314,Z4615,Z314,Z314⟩,⟨Z1343,(R (R Z5583 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2326 109),Z6821,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3385⟩,⟨⟨Z564,(R (R (R Z4894 u56 56) u72 72) u120 120),Z564,Z564⟩,⟨(R u29 Z1506 29),(R (R Z5783 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩,⟨⟨(R Z960 u20 20),Z5213,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6094,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u103 Z2833 103),Z7630,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4013 u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4394,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1187,(R (R Z5477 u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z2133 u97 97),(R (R (R Z6506 u44 44) u92 92) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3201⟩,⟨⟨Z363,(R (R Z4711 u56 56) u120 120),Z363,Z363⟩,⟨Z1382,Z5645,Z1382,Z1382⟩,⟨(R u109 Z2359 109),Z6922,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3460⟩,⟨⟨(R Z694 u16 16),Z5093,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z5847 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2616 113),(R Z7238 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩,⟨⟨Z1025,Z5267,Z1025,Z1025⟩,⟨(R u99 Z1854 99),Z6148,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2978,(R (R (R Z7690 u44 44) u92 92) u108 108),Z2978,Z2978⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4202,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R Z5318 u20 20),Z1091,Z1091⟩,⟨Z1945,Z6262,Z1945,Z1945⟩,⟨Z3029,Z7804,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z226 65),Z4478,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5528 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2212 u44 44),Z6614,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z5702 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z5144 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1595 93),Z5978,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2714 113),Z7354,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4266 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1132,Z1132⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6402,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,Z3049⟩,⟨⟨(R Z294 u72 72),Z4534,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1309,Z5567,Z1309,Z1309⟩,⟨(R u109 Z2314 109),Z6713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3333⟩,⟨⟨(R Z536 u12 12),(R Z4846 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1494 93),Z5741,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z7093,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨Z921,(R (R Z5174 u56 56) u120 120),Z921,Z921⟩,⟨Z1725,Z6053,Z1725,Z1725⟩,⟨Z2787,(R (R Z7539 u44 44) u108 108),Z2787,Z2787⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,Z5449,Z1155,Z1155⟩,⟨(R u103 Z2057 103),Z6454,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R u103 Z341 103),(R (R Z4659 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1355 u92 92),Z5593,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3395⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5060,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2579 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨Z970,Z5221,Z970,Z970⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6118,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2928 113),(R Z7640 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4031 u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4411,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1197,Z5489,Z1197,Z1197⟩,⟨(R Z2158 u44 44),Z6538,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3206 u128 128)⟩,⟨⟨Z372,(R (R Z4719 u56 56) u120 120),Z372,Z372⟩,⟨Z1401,(R (R Z5649 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2363 109),(R Z6948 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3465⟩,⟨⟨(R u80 Z712 80),Z5099,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5856,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R Z7250 u44 44) u108 108),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3741⟩,⟨⟨Z1034,(R (R Z5294 u56 56) u120 120),Z1034,Z1034⟩,⟨(R Z1870 u108 108),Z6156,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2988,(R (R (R Z7712 u44 44) u92 92) u108 108),Z2988,Z2988⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4226,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5326 u20 20),Z1107,Z1107⟩,⟨Z1950,Z6280,Z1950,Z1950⟩,⟨Z3033,(R (R Z7821 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨Z247,(R (R Z4498 u56 56) u120 120),Z247,Z247⟩,⟨Z1254,Z5536,Z1254,Z1254⟩,⟨(R u99 Z2232 99),(R (R Z6630 u44 44) u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1477 29),Z5714,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R (R Z7016 u44 44) u108 108),Z2435,Z2435⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5152,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1619 64),Z5998,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2734,Z7373,Z2734,Z2734⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4294 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z5411 u20 20),Z1137,Z1137⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6420,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z3054⟩,⟨⟨Z298,Z4550,Z298,Z298⟩,⟨Z1321,(R (R Z5573 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 Z2318 109),Z6723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3351⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),Z5746,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R Z7107 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩,⟨⟨(R Z932 u114 114),Z5184,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1737,Z6062,Z1737,Z1737⟩,⟨(R (R Z2810 u39 39) u56 56),Z7573,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R (R Z3986 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4363,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1169,(R (R Z5460 u56 56) u120 120),Z1169,Z1169⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6468 u44 44) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u103 Z345 103),(R (R Z4677 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,Z5606,Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R Z6890 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3427⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5070,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1530 93),Z5809,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2602 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨Z985,Z5232,Z985,Z985⟩,⟨Z1831,(R Z6128 u92 92),Z1831,Z1831⟩,⟨Z2942,(R (R Z7660 u44 44) u108 108),Z2942,Z2942⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4419,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1201,(R (R Z5499 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2172,Z6546,Z2172,Z2172⟩,Z3211⟩,⟨⟨(R Z378 u16 16),Z4731,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1407 u92 92),Z5661,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2382,(R (R Z6964 u44 44) u108 108),Z2382,Z2382⟩,Z3491⟩,⟨⟨Z724,Z5110,Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z5863 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2654 u20 20) u56 56),Z7312,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3761⟩,⟨⟨(R Z1039 u92 92),(R (R Z5303 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1906 109),Z6187,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2996 u114 114),Z7743,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4179,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1056 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1925,Z6218,Z1925,Z1925⟩,⟨Z3009,(R (R Z7750 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4454 u56 56) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5505 u56 56) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z2185 u108 108),Z6558,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4775 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z5677,Z1414,Z1414⟩,⟨(R u45 Z2395 45),(R (R Z6975 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3501⟩,⟨⟨Z750,Z5127,Z750,Z750⟩,⟨(R u93 Z1582 93),(R (R Z5869 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2675 u114 114) u120 120),(R Z7332 u92 92),(R (R Z2675 u114 114) u120 120),(R (R Z2675 u114 114) u120 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4246,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,(R Z5354 u20 20),Z1118,Z1118⟩,⟨Z1966,Z6362,Z1966,Z1966⟩,Z3041⟩,⟨⟨Z267,Z4507,Z267,Z267⟩,⟨(R u93 Z1281 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2300 45),(R (R Z6642 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3319⟩,⟨⟨Z510,(R Z4817 u72 72),Z510,Z510⟩,⟨(R u93 Z1487 93),Z5733,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z7041,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3550⟩,⟨⟨Z883,Z5158,Z883,Z883⟩,⟨(R (R Z1654 u92 92) u128 128),Z6014,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2769,(R (R Z7505 u44 44) u108 108),Z2769,Z2769⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,Z5426,Z1144,Z1144⟩,⟨(R u103 Z2027 103),Z6432,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u64 Z3065 64)⟩,⟨⟨Z305,(R (R Z4606 u56 56) u120 120),Z305,Z305⟩,⟨Z1330,Z5580,Z1330,Z1330⟩,⟨(R u109 Z2323 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372⟩,⟨⟨(R u76 Z548 76),(R Z4875 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1503 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),Z7114,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩,⟨⟨(R Z957 u20 20),(R (R Z5189 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6082,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u103 Z2830 103),(R (R Z7605 u44 44) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4375,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1180,Z5474,Z1180,Z1180⟩,⟨(R u109 Z2116 109),(R Z6494 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3158⟩,⟨⟨Z357,Z4702,Z357,Z357⟩,⟨Z1374,(R (R Z5639 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u109 Z2356 109),Z6907,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3455⟩,⟨⟨Z671,(R Z5087 u20 20),Z671,Z671⟩,⟨(R u93 Z1535 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7231 u44 44) u108 108),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3715⟩,⟨⟨Z1019,Z5255,Z1019,Z1019⟩,⟨(R u99 Z1848 99),(R (R Z6142 u44 44) u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2973,(R (R Z7671 u44 44) u108 108),Z2973,Z2973⟩,(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4190 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z5313 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6242,Z1937,Z1937⟩,⟨Z3024,(R (R Z7798 u44 44) u108 108),Z3024,Z3024⟩⟩,⟨⟨Z194,Z4466,Z194,Z194⟩,⟨Z1229,Z5522,Z1229,Z1229⟩,⟨Z2189,Z6606,Z2189,Z2189⟩,(R u64 Z3265 64)⟩,⟨⟨Z459,(R (R Z4785 u20 20) u72 72),Z459,Z459⟩,⟨(R (R Z1434 u12 12) u20 20),Z5699,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2411 109),(R (R (R Z6985 u44 44) u92 92) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3527⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5135,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1592 93),Z5958,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2682 49),Z7341,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4254 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R Z5368 u20 20),Z1124,Z1124⟩,⟨Z1974,Z6386,Z1974,Z1974⟩,Z3046⟩,⟨⟨Z290,Z4518,Z290,Z290⟩,⟨(R u93 Z1293 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2307 45),Z6660,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3324⟩,⟨⟨Z529,(R (R (R Z4834 u56 56) u72 72) u120 120),Z529,Z529⟩,⟨(R u93 Z1491 93),Z5737,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨(R Z906 u20 20),Z5163,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨(R (R Z2782 u114 114) u120 120),(R Z7514 u92 92),(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨Z1148,Z5438,Z1148,Z1148⟩,⟨Z2045,Z6442,Z2045,Z2045⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z317,Z4618,Z317,Z317⟩,⟨Z1351,Z5584,Z1351,Z1351⟩,⟨(R u109 Z2328 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3388⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,Z7129,Z2575,Z2575⟩,Z3618⟩,⟨⟨Z967,Z5217,Z967,Z967⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6106,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R Z2835 u120 120),(R (R (R Z7636 u44 44) u92 92) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨Z141,Z4402,Z141,Z141⟩,⟨Z1193,Z5478,Z1193,Z1193⟩,⟨Z2136,(R (R (R Z6508 u44 44) u92 92) u108 108),Z2136,Z2136⟩,Z3202⟩,⟨⟨Z365,(R (R Z4714 u56 56) u120 120),Z365,Z365⟩,⟨Z1383,Z5646,Z1383,Z1383⟩,⟨(R u109 Z2360 109),(R (R Z6925 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3462⟩,⟨⟨(R Z695 u16 16),Z5096,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7240 u92 92),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3724⟩,⟨⟨Z1027,(R (R Z5273 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1856,Z6150,Z1856,Z1856⟩,⟨Z2979,(R (R (R Z7705 u44 44) u92 92) u108 108),Z2979,Z2979⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5320 u20 20),Z1095,Z1095⟩,⟨Z1946,(R (R Z6266 u44 44) u108 108),Z1946,Z1946⟩,⟨Z3030,Z7813,Z3030,Z3030⟩⟩,⟨⟨(R u65 Z227 65),Z4486,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5529,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2215 u35 35),Z6616,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u76 Z488 76),(R Z4799 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6996,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5145,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1604,Z5982,Z1604,Z1604⟩,⟨(R u113 Z2719 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4270 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1133,Z1133⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6410,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z3050⟩,⟨⟨(R Z295 u72 72),(R (R Z4538 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1310,(R (R Z5568 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u109 Z2315 109),Z6719,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3335⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z7095,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3582⟩,⟨⟨Z923,Z5176,Z923,Z923⟩,⟨Z1730,Z6054,Z1730,Z1730⟩,⟨Z2802,Z7542,Z2802,Z2802⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4354 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R (R Z5450 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u103 Z2058 103),Z6462,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u103 Z342 103),Z4663,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1356 u92 92),(R (R Z5594 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3401⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5062,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1527 93),Z5799,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2586 49),Z7150,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩,⟨⟨Z971,Z5224,Z971,Z971⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6122,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2933 113),(R Z7641 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R (R Z4033 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4414,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1198,(R (R Z5490 u56 56) u120 120),Z1198,Z1198⟩,⟨(R Z2159 u44 44),(R (R Z6542 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z374 u16 16),Z4722,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1403,Z5658,Z1403,Z1403⟩,⟨(R u109 Z2364 109),Z6954,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3467⟩,⟨⟨(R u80 Z713 80),Z5101,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1564 29),(R (R Z5857 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7265 u44 44) u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3756⟩,⟨⟨(R Z1036 u92 92),Z5297,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1871,Z6170,Z1871,Z1871⟩,⟨Z2991,(R (R (R Z7715 u44 44) u92 92) u108 108),Z2991,Z2991⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5329 u20 20),Z1108,Z1108⟩,⟨Z1953,Z6288,Z1953,Z1953⟩,⟨Z3034,(R (R Z7824 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨Z255,(R (R Z4499 u56 56) u120 120),Z255,Z255⟩,⟨(R u29 Z1255 29),Z5537,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2235 99),(R (R Z6632 u44 44) u108 108),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u76 Z498 76),(R Z4810 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1483 29),Z5718,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7017 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5153 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1624 64),(R (R Z6002 u44 44) u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2753,(R (R Z7381 u44 44) u108 108),Z2753,Z2753⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z6422 u44 44) u108 108),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z3056⟩,⟨⟨(R Z299 u72 72),Z4551,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1322,Z5576,Z1322,Z1322⟩,⟨(R u109 Z2319 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3352⟩,⟨⟨(R u76 Z544 76),(R Z4869 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z7108,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨(R Z933 u114 114),Z5185,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1749,Z6070,Z1749,Z1749⟩,⟨(R Z2813 u39 39),Z7576,(R Z2813 u39 39),(R Z2813 u39 39)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1170,Z5462,Z1170,Z1170⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u103 Z346 103),(R (R Z4678 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1362,(R (R Z5613 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u45 Z2336 45),Z6893,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3428⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5071,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5810,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),Z7203,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩,⟨⟨Z986,Z5234,Z986,Z986⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨Z2946,Z7662,Z2946,Z2946⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4422,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1203,Z5501,Z1203,Z1203⟩,⟨Z2179,Z6548,Z2179,Z2179⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z379 u16 16),(R Z4758 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1408 u92 92),Z5662,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2383 45),Z6966,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3495⟩,⟨⟨(R Z745 u16 16),(R (R Z5111 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2662,Z7315,Z2662,Z2662⟩,Z3763⟩,⟨⟨(R Z1040 u92 92),Z5305,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6194,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2997 u114 114),Z7744,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28174 ok28174)
