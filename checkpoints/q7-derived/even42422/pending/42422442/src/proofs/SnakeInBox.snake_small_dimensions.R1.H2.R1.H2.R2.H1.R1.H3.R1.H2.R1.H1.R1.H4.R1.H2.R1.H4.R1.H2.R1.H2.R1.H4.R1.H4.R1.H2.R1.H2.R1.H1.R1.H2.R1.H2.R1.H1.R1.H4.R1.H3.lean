import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s40772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577847519) (lf 9076861010750892507148) (lf 57349)) (node (lf 990895282651873428) (lf 900815593925050414) (lf 9002902928456405270596) (lf 990895282651873428)) (node (lf 499739) (lf 8264925058224903012382) (lf 499739) (lf 499739)) (node (lf 47834326425623) (lf 85221278220296) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1122313) (lf 3391797) (lf 936831191234117654) (lf 1122313)) (node (lf 7046897701) (lf 1597518) (lf 7046897701) (lf 7046897701)) (node (lf 106115691389105) (lf 7822239236948668891180) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 107762541953056) (lf 1826911) (lf 1826911))) (node (node (lf 96216999387275) (lf 3318163) (lf 140750776483872) (lf 96216999387275)) (node (lf 97318524510351) (lf 810727102998806544) (lf 97318524510351) (lf 97318524510351)) (node (lf 110514274869385) (lf 9298167915131978907694) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1062963871671484496) (lf 7047274567) (lf 7047274567))) (node (node (lf 1243039678052057092) (lf 1135014318145765392) (lf 9076861023945032040484) (lf 1243039678052057092)) (node (lf 101716973740181) (lf 1008901984512376878) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028331806735) (lf 918839882334961728) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880275) (lf 9002839845076273135624) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1204363) (lf 3260675) (lf 6493992582353198022670) (lf 1204363)) (node (lf 35736342749201) (lf 954870335466537012) (lf 1153035867104346182) (lf 35736342749201)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 14430150857) (lf 85221546655756) (lf 14430150857) (lf 14430150857))) (node (node (lf 9597722763) (lf 3375425) (lf 8560172038198548529174) (lf 9597722763)) (node (lf 26941055131685) (lf 1135030259721961539) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 112161729380396) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600452128) (lf 828752501791981604) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 44531361898509) (lf 3244399) (lf 140753863868448) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 105562780467216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012041) (lf 7527172400960118521908) (lf 15638012041) (lf 15638012041)) (node (lf 860263) (lf 6789032397843495747592) (lf 860263) (lf 860263))) (node (node (lf 117110136348821) (lf 13087506510) (lf 8560181054193896308774) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 1008906382558887990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535388905489) (lf 117660629778496) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664330421) (lf 8707800026287440527368) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 7305793436785970806798) (lf 9463472261)) (node (lf 125906229502117) (lf 918839882200670272) (lf 1153052362329145452) (lf 125906229502117)) (node (lf 12685058205) (lf 963857187447881758) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 738675560569667598) (lf 778315) (lf 778315))) (node (node (lf 95118293049483) (lf 3260743) (lf 792724797103849504) (lf 95118293049483)) (node (lf 130303739125925) (lf 6346391609265000529936) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670172896167502018) (lf 98967723868206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885))) (node (node (lf 44533509529617) (lf 3416479) (lf 1153018272636338212) (lf 44533509529617)) (node (lf 97318524526737) (lf 123154966773776) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 8265105214304626065460) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1044909887320227848) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 878307491057238046) (lf 7674737344151785357360) (lf 12282224791)) (node (lf 101717107859607) (lf 112160655654988) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151123) (lf 13690847308) (lf 5839151123) (lf 5839151123)) (node (lf 1112522164304265398) (lf 738667307118886924) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 1062930883167911956) (lf 1543626759)) (node (lf 1035927981061849222) (lf 13423370312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581247) (lf 7527055302971760164908) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 1044920335634071572) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 1062950674377408544) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 7527046280379342618640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 918829986730311726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 936849887965347896) (lf 7315693637) (lf 7315693637))) (node (node (lf 7674638247921714299016) (lf 864770297789153296) (lf 8560181053094384680996) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 783720903631814700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 112162400469046) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 7674593206973476683784) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1515671) (lf 878297596391964716) (lf 8707755016679445807160) (lf 1515671)) (node (lf 3825655861) (lf 16912711804) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509764628) (lf 15033172046) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 14020088513050138345532) (lf 9002803818478277361676) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 155659) (lf 140753998954686) (lf 6051207674188580175886) (lf 155659)) (node (lf 18144022421519) (lf 954870335063883822) (lf 8707800059272789360708) (lf 18144022421519)) (node (lf 516123) (lf 7084360459103108497438) (lf 516123) (lf 516123)) (node (lf 12617996332616565440534) (lf 828747552714588168) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 9731907719) (lf 3359031) (lf 6493992586751244533782) (lf 9731907719)) (node (lf 7046832137) (lf 14227767363) (lf 7046832137) (lf 7046832137)) (node (lf 141300197728441) (lf 864785691690139692) (lf 141300197728441) (lf 141300197728441)) (node (lf 6376054863) (lf 108859906113568) (lf 6376054863) (lf 6376054863))) (node (node (lf 96217938911371) (lf 3473761) (lf 1098992666072973344) (lf 96217938911371)) (node (lf 131403519221927) (lf 9297969740255699828752) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012103) (lf 819754093462863924) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 1062977065811017832) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408787) (lf 95668451639342) (lf 6789194543922755797030) (lf 14295408787)) (node (lf 134702322573461) (lf 864790094971142196) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028197523471) (lf 112163071557696) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 8560172030501967134728) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7674584203072756809742) (lf 1597587)) (node (lf 1297071879269629968) (lf 12080144436) (lf 9076861042636729712710) (lf 1297071879269629968)) (node (lf 1548349) (lf 7896071241543333707806) (lf 1548349) (lf 1548349)) (node (lf 1761481) (lf 792718755963994124) (lf 1761481) (lf 1761481))) (node (node (lf 13624270987) (lf 3506497) (lf 747687700647411744) (lf 13624270987)) (node (lf 59926672416781) (lf 711654512695427088) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 11543363628) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 1044925283906158628) (lf 17248821471) (lf 17248821471))) (node (node (lf 26940249612303) (lf 3277175) (lf 7305658340891777351716) (lf 26940249612303)) (node (lf 1450033) (lf 7822320286348798918672) (lf 1450033) (lf 1450033)) (node (lf 7181279307) (lf 7822338320538517733428) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 8559928836122088685576) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 30238650327059) (lf 123158389817440) (lf 8707908129171172032550) (lf 30238650327059)) (node (lf 65424767508519) (lf 918839887569453120) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 138551351017536) (lf 114912724066449) (lf 114912724066449)) (node (lf 1103514964915290292) (lf 9003056017858387312648) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 9002947934765865107470) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1008911880586788928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16980091037) (lf 7896161313535881281566) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 828747553117241358) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 3375437) (lf 1107976775717404704) (lf 95117487743109)) (node (lf 130304007577765) (lf 7084261372214724771856) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 100067235512366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 828759098861748272) (lf 1990887) (lf 1990887))) (node (node (lf 79724190736521) (lf 3539325) (lf 8560118002699601379364) (lf 79724190736521)) (node (lf 105564995961004) (lf 783713207050420254) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344237589254090412032012) (lf 9298167918430513791028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590604) (lf 6125057697579801018376) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429905047) (lf 107212987547678) (lf 1153035865627951152) (lf 14429905047)) (node (lf 135801968418967) (lf 1135019266753396812) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 116561923440716) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 936825693675978764) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4765048839) (lf 3244321) (lf 7674584206371291693076) (lf 4765048839)) (node (lf 2617548809) (lf 954875276826345539) (lf 2617548809) (lf 2617548809)) (node (lf 12819226783) (lf 95669054717996) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 747682760361295894) (lf 8389369941) (lf 8389369941))) (node (node (lf 17043571204107) (lf 3539285) (lf 891820483057057824) (lf 17043571204107)) (node (lf 26941189316623) (lf 94567664025616) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 9298077843139431333934) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 918823943845543952) (lf 8560226089090658467876) (lf 1204243)) (node (lf 64325255864371) (lf 918828892453175340) (lf 64325255864371) (lf 64325255864371)) (node (lf 121509793800333) (lf 12214452278) (lf 121509793800333) (lf 121509793800333)) (node (lf 61029808201775) (lf 1153012773199069192) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1515657) (lf 864785690951942188) (lf 9002947957855609290808) (lf 1515657)) (node (lf 4362543157) (lf 7084324430306089467934) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319301) (lf 117661971955796) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224653533) (lf 7305793435686459179020) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1138821) (lf 17249050817) (lf 792711602964267022) (lf 1138821)) (node (lf 86441664369572614550798358) (lf 819754099167117364) (lf 9003056050843736145988) (lf 86441664369572614550798358)) (node (lf 94905178124558540946620442) (lf 7896017198347805163550) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16577650899) (lf 1044920334828765192) (lf 16577650899) (lf 16577650899))) (node (node (lf 110510650499205) (lf 3506487) (lf 7674584207470803320854) (lf 110510650499205)) (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151800) (lf 105564659515436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 129750627352608) (lf 15101321375) (lf 15101321375))) (node (node (lf 783705509597364358) (lf 3162467) (lf 1099005860212703264) (lf 783705509597364358)) (node (lf 96218744414351) (lf 7822239221555506102288) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 7379562419573154644020) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 140753058881640) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537312389) (lf 105564056289344) (lf 9002803832771928522790) (lf 10537312389)) (node (lf 134702591025301) (lf 963869286773473332) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 1008911876090347584) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1153029265873731592) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 9076536752677232869390) (lf 1409359877)) (node (lf 319523) (lf 918834384642531382) (lf 8781713142954398154832) (lf 319523)) (node (lf 4094074925) (lf 900806792127774750) (lf 4094074925) (lf 4094074925)) (node (lf 1843401) (lf 936833944040112140) (lf 1843401) (lf 1843401))) (node (node (lf 42334217707533) (lf 3195205) (lf 891802890870751264) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 819740903752515600) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115943860034904130) (lf 8265105209906579554348) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942032) (lf 140748495478820) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 26939175837705) (lf 3424633) (lf 9002758795676143108132) (lf 26939175837705)) (node (lf 4362477615) (lf 112159850332176) (lf 4362477615) (lf 4362477615)) (node (lf 1053954476615417994) (lf 9298077846437966217268) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 8707538817509052563464) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256632915856606773254) (lf 774708756708950046) (lf 9076897053841562697766) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 1008911880117026880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229187940496) (lf 13422411848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 1153051256106614792) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 9003074035555431710734) (lf 13221666949)) (node (lf 3691372583) (lf 13087801408) (lf 3691372583) (lf 3691372583)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027))) (node (node (lf 112711552868493) (lf 3490125) (lf 936845484885409824) (lf 112711552868493)) (node (lf 103915460010125) (lf 7822131135164449013776) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834057990151) (lf 7896071250339426730030) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 1044931880975925296) (lf 1925315) (lf 1925315))) (node (node (lf 114908697059465) (lf 734173610343907344) (lf 9076626836764408348708) (lf 114908697059465)) (node (lf 105564995944592) (lf 900806797362266142) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344827939109294114897932) (lf 864791189248278582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 7674584199774221926408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 1008895937332641822) (lf 1153051258790969392) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 138548935098446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 9298122895628379537484) (lf 46734814781461) (lf 46734814781461)) (node (lf 206715971502136) (lf 7231862344203410636812) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 13355786375) (lf 3375405) (lf 7305793440084505690132) (lf 13355786375)) (node (lf 7046832167) (lf 13690830915) (lf 7046832167) (lf 7046832167)) (node (lf 35738356228129) (lf 7527082324569524437036) (lf 35738356228129) (lf 35738356228129)) (node (lf 16980386013) (lf 1044920335768289302) (lf 16980386013) (lf 16980386013))) (node (node (lf 43432789794827) (lf 3473751) (lf 1107993268392067104) (lf 43432789794827)) (node (lf 61026049810471) (lf 783705505234534416) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 1135002771931119662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1062957274601717828) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 107212048023568) (lf 9076734923155465437220) (lf 14161191059)) (node (lf 64325255864341) (lf 11544002604) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 8265105215404137693238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 8560081958509419560968) (lf 16040943791) (lf 16040943791))) (node (node (lf 221195) (lf 918841537910636588) (lf 9003074058645175894072) (lf 221195)) (node (lf 106115288719541) (lf 8264916051025648255006) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443416773) (lf 123159664394326) (lf 16443416773) (lf 16443416773)) (node (lf 1153060609204125884) (lf 8707754992490189996044) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1098956382188863502) (lf 1138823)) (node (lf 999886538786652302) (lf 98966985883700) (lf 1153051260133146692) (lf 999886538786652302)) (node (lf 1548443) (lf 7084369466302363254814) (lf 1548443) (lf 1548443)) (node (lf 16577650839) (lf 1107970729612066824) (lf 16577650839) (lf 16577650839))) (node (node (lf 1138699) (lf 3440955) (lf 9076536757075279380502) (lf 1138699)) (node (lf 11745452171) (lf 15033172003) (lf 11745452171) (lf 11745452171)) (node (lf 565315) (lf 9298059827641410191404) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 135250333057056) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3195245) (lf 1108015258624950304) (lf 1187857)) (node (lf 131404458746023) (lf 7527136352371890192400) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 7896071253637961613364) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1108015261108060268) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295408773) (lf 112160655638595) (lf 8560118003799113007142) (lf 14295408773)) (node (lf 6936804533563976614036) (lf 918834390011314230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412361) (lf 8265096213702441074752) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 9002902895471056437256) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 8707655914397899292686) (lf 2483134469)) (node (lf 1466531) (lf 12215148598) (lf 1153055658985029712) (lf 1466531)) (node (lf 12953559213) (lf 8265060166213724373022) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 1098963530625744908) (lf 761931) (lf 761931))) (node (node (lf 9887797121270329483268) (lf 3342661) (lf 1071946878649925664) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 954848892573876240) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747322053) (lf 9298167914032467279916) (lf 117111747322053) (lf 117111747322053)) (node (lf 843811) (lf 882796796832153638) (lf 843811) (lf 843811))) (node (node (lf 44533509398541) (lf 3187075) (lf 7674638258362913259556) (lf 44533509398541)) (node (lf 3288702993) (lf 8265096187314162008080) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710789) (lf 7896161325630509187124) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 828737101985218568) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546515) (lf 810734798842003486) (lf 1153022671488221232) (lf 10671546515)) (node (lf 101717107957927) (lf 109961632399432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 117661166649416) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880247) (lf 7674485122781442850828) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3162391) (lf 8559964871516177481748) (lf 1006706695)) (node (lf 127005338427527) (lf 109956397858851) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228243487) (lf 9298167906335885885470) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 1098956382659313678) (lf 1728667) (lf 1728667))) (node (node (lf 112711552966797) (lf 3178833) (lf 140749299908640) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 6420241635954756255760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118210990497927) (lf 7527172397661583638574) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 1107982275759226928) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114910844559501) (lf 783715955024183312) (lf 8560172045895129923620) (lf 114910844559501)) (node (lf 12148170899) (lf 963857192145567774) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 9298023804341949300790) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1153011673687425032) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416376981) (lf 13087522846) (lf 8560172056890246201400) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 1008923974744932438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 14227767374) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 8707601870102859120652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 9076861015148939018260) (lf 11208417415)) (node (lf 3825606693) (lf 117660831105102) (lf 3825606693) (lf 3825606693)) (node (lf 11806208975238779568160) (lf 8264952087519248678956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 14832803997) (lf 91269867290656) (lf 14832803997) (lf 14832803997))) (node (node (lf 81605370651179753903570950) (lf 3391835) (lf 1062958370958917664) (lf 81605370651179753903570950)) (node (lf 91277957880799342247591950) (lf 6715425569931664982032) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874249) (lf 9298113871936450363438) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 9003056033251550101540) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 918829991964803118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 138550679928886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 7305739390291907379208) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 11544059948) (lf 1153056756886061112) (lf 1269899)) (node (lf 105565532897460) (lf 7527055295275178770462) (lf 105565532897460) (lf 105565532897460)) (node (lf 134705007206549) (lf 129752774959212) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249001695) (lf 1153035863212032012) (lf 17249001695) (lf 17249001695)))))) (node (node (node (node (node (lf 90117) (lf 16577847487) (lf 1153052355886694412) (lf 90117)) (node (lf 990895282651873420) (lf 918841538044854318) (lf 9076689904751377694788) (lf 990895282651873420)) (node (lf 1007677) (lf 95668115193886) (lf 1007677) (lf 1007677)) (node (lf 52232641372183) (lf 738675560167014408) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1140924423) (lf 3424565) (lf 1044917583901622294) (lf 1140924423)) (node (lf 7046733833) (lf 138546787237955) (lf 7046733833) (lf 7046733833)) (node (lf 141300197744825) (lf 7896026213243641315372) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338135) (lf 107760394469408) (lf 6510338135) (lf 6510338135))) (node (node (lf 87420906365063) (lf 3375457) (lf 1044949469739221024) (lf 87420906365063)) (node (lf 131403519221931) (lf 7822230214356251344912) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399367) (lf 138550143057966) (lf 14027399367) (lf 14027399367)) (node (lf 7449927751) (lf 1071971070926241872) (lf 7449927751) (lf 7449927751))) (node (node (lf 10182981059645083369476) (lf 89620802142238) (lf 1153051257985663012) (lf 10182981059645083369476)) (node (lf 134702591025331) (lf 11678220334) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028197556295) (lf 7822338327135587500096) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1153022668803866632) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 3293443) (lf 6789140487533087719438) (lf 1335435)) (node (lf 53328528793617) (lf 1008905283517022260) (lf 8707908146763358076998) (lf 53328528793617)) (node (lf 1466523) (lf 7527136360068471586846) (lf 1466523) (lf 1466523)) (node (lf 1761493) (lf 76974068596748) (lf 1761493) (lf 1761493))) (node (node (lf 11476770955) (lf 3408193) (lf 8560181045397803286550) (lf 11476770955)) (node (lf 59926403964965) (lf 16912769148) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 1585320401457250336) (lf 882795697320525860) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 18143082831881) (lf 3285391) (lf 140753998102560) (lf 18143082831881)) (node (lf 8781505959783715651726) (lf 9298023783451228373008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 900818886755680308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860233) (lf 7674476113383164837896) (lf 860233) (lf 860233))) (node (node (lf 117110136283269) (lf 116561320050772) (lf 8560226090190170095654) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 12215091254) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 9298122889031309770816) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041812513980628) (lf 9002947931467330224136) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 8560172033800502018062) (lf 10000343173)) (node (lf 125906229436549) (lf 918841539252813888) (lf 9076897092324469669996) (lf 125906229436549)) (node (lf 16980091061) (lf 1008893184392675358) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 738668412469018638) (lf 680011) (lf 680011))) (node (node (lf 112710479093899) (lf 3293511) (lf 828753594659684384) (lf 112710479093899)) (node (lf 130303739125901) (lf 6420178585559972954128) (lf 130303739125901) (lf 130303739125901)) (node (lf 7822338331541218279556) (lf 819750794927980590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1071947981182058534) (lf 1876163) (lf 1876163))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 7231952429390097743908) (lf 82209907429036952849072140)) (node (lf 106114751783057) (lf 9298167898639304491024) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132458639373) (lf 117659824472116) (lf 51132458639373) (lf 51132458639373)) (node (lf 59930564993069) (lf 1062924286098145288) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14429708439) (lf 918821190502998046) (lf 8560181059691454447664) (lf 14429708439)) (node (lf 135802102669479) (lf 954875281658249292) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 1135019264605536332) (lf 14430150867) (lf 14430150867)) (node (lf 7986913385) (lf 747674506507845644) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 1107966880112705556) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 112161125417036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 783720898397323308) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1062934734143586324) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 1098979471933243424) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 774698305979777040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 7896125293534955274286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1044936279022436408) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256140) (lf 878307490117713936) (lf 8707755005684329529380) (lf 936845489248256140)) (node (lf 1482805) (lf 810742501396086828) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 9298077847537477845046) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 8560036922513145774088) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12416360585) (lf 810742501865848876) (lf 9002902921859335503928) (lf 12416360585)) (node (lf 4362543159) (lf 6420241643651337650206) (lf 4362543159) (lf 4362543159)) (node (lf 14295916741) (lf 1135030259721961550) (lf 14295916741) (lf 14295916741)) (node (lf 114852565098911132447113276) (lf 1153018271025725452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 286739) (lf 140753462083774) (lf 8559964868217642598414) (lf 286739)) (node (lf 34636831121431) (lf 1008901984982138926) (lf 9002947964452679057476) (lf 34636831121431)) (node (lf 1007679) (lf 7527082316872943042590) (lf 1007679) (lf 1007679)) (node (lf 12618104422856248672278) (lf 882790748243132424) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 110510650499207) (lf 3408183) (lf 6789140491931134230550) (lf 110510650499207)) (node (lf 7046897673) (lf 1135023662652096547) (lf 7046897673) (lf 7046897673)) (node (lf 141300197728433) (lf 7822284272944942678060) (lf 141300197728433) (lf 141300197728433)) (node (lf 6376054815) (lf 114359611818016) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911367) (lf 3490145) (lf 1107999865461932064) (lf 96217938911367)) (node (lf 105015240155279) (lf 7084369458605781860368) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512009) (lf 8264961099116549947444) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 1071984265065775208) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 98966986522676) (lf 7231916401692590342182) (lf 99516339626131)) (node (lf 103916265447589) (lf 900818891990171700) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929465414) (lf 9298077853035035983936) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566579) (lf 8707745983091911983112) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 8560027918612425900046) (lf 7158066364012550996100)) (node (lf 1297089471455674384) (lf 1135006073083625524) (lf 8707908152260916215888) (lf 1297089471455674384)) (node (lf 4362575925) (lf 8265006123018195828766) (lf 4362575925) (lf 4362575925)) (node (lf 15101239497) (lf 828747552983023628) (lf 15101239497) (lf 15101239497))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 792723697592205344) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 774704907478728720) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412161093) (lf 7896161321232462676012) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1062939682415673380) (lf 15101305041) (lf 15101305041))) (node (node (lf 44532435656719) (lf 3309943) (lf 7674593222366639472676) (lf 44532435656719)) (node (lf 3288719405) (lf 109960827043856) (lf 3288719405) (lf 3288719405)) (node (lf 5167996939) (lf 7896125296833490157620) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 1152999579059339272) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830836371475) (lf 1335452) (lf 9003056034351061729318) (lf 47830836371475)) (node (lf 65424767508503) (lf 105563585888320) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556881) (lf 918844280381472840) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135041811574325428) (lf 1153049057083326472) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 1153035863346249742) (lf 11074117765)) (node (lf 1026919682161262724) (lf 1008911876090257472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9298023808193998979228) (lf 8265096195010743402526) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787525) (lf 3391821) (lf 140748628738080) (lf 112709673787525)) (node (lf 103915728511117) (lf 7379409277394614468624) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 7527136368864564609070) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 882802294390292528) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015053) (lf 3383707) (lf 8707691955289546227748) (lf 97316511015053)) (node (lf 97318457409680) (lf 810734804814692382) (lf 97318457409680) (lf 97318457409680)) (node (lf 100344827885064449117683724) (lf 138550545711156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 6493992579054663139336) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488019) (lf 954849988058832926) (lf 1153049059767681072) (lf 100615985488019)) (node (lf 135802505322663) (lf 116558702215246) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 9298113888429124780108) (lf 14430134419) (lf 14430134419)) (node (lf 206716105818216) (lf 1107962482066194444) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 8560027921910960783380) (lf 9597689991)) (node (lf 7046750245) (lf 954875284275494988) (lf 7046750245) (lf 7046750245)) (node (lf 1564847) (lf 6715425585324827770924) (lf 1564847) (lf 1564847)) (node (lf 8389369933) (lf 792718756635082774) (lf 8389369933) (lf 8389369933))) (node (node (lf 25840603766799) (lf 3359063) (lf 936856480001851424) (lf 25840603766799)) (node (lf 61026184060967) (lf 9297933711458680799248) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 963865983540903982) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 891820486613844036) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 918813493921603600) (lf 8707800041680603316260) (lf 1543675923)) (node (lf 29140480991253) (lf 94568469610540) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 8265096208204882935862) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318350) (lf 6789194527430081380360) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 101165137297544) (lf 878307491996762156) (lf 1153035866164822072) (lf 101165137297544)) (node (lf 4362543157) (lf 7527046288075924013086) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 123159530176596) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224653501) (lf 7674728317161321299980) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 828740400520101902) (lf 1204357)) (node (lf 86441664369572614550798350) (lf 864790088998453300) (lf 1153049061109858372) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 8264952079822667284510) (lf 1564861) (lf 1564861)) (node (lf 14430134423) (lf 1062934733338279944) (lf 14430134423) (lf 14430134423))) (node (node (lf 13490004101) (lf 3522871) (lf 8560027923010472411158) (lf 13490004101)) (node (lf 11745468587) (lf 14362001475) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151792) (lf 9298023798844391161900) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827031) (lf 130852286480416) (lf 1827031) (lf 1827031))) (node (node (lf 783713206245908618) (lf 3195235) (lf 1108013059601661984) (lf 783713206245908618)) (node (lf 131403384971431) (lf 8264961079325340647440) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455598217) (lf 7527136372163099492404) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 1071986464089030764) (lf 16040911047) (lf 16040911047))) (node (node (lf 12147990677) (lf 105563585798208) (lf 1153018272770555942) (lf 12147990677)) (node (lf 103915996881045) (lf 12080873524) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 12885540928) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852433461) (lf 7674737322161552801800) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 1153011674090078222) (lf 2483101701)) (node (lf 1351843) (lf 954863182198366262) (lf 9003074071839315427408) (lf 1351843)) (node (lf 8389107765) (lf 109961766567966) (lf 8389107765) (lf 8389107765)) (node (lf 123159665344712) (lf 1044920335097200652) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 9887652990688889487364) (lf 3227973) (lf 936838887815544864) (lf 9887652990688889487364)) (node (lf 90673421238059478307651596) (lf 864776900026302480) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 117659287601196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 792724804284579878) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3449251) (lf 1153012775078117412) (lf 44531361882121)) (node (lf 3288719377) (lf 9298077826646756917264) (lf 3288719377) (lf 3288719377)) (node (lf 1679437) (lf 954862082686828596) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 738665108095631368) (lf 7449960491) (lf 7449960491))) (node (node (lf 10256777031044682629126) (lf 774706001822973982) (lf 7231952435987167510576) (lf 10256777031044682629126)) (node (lf 93696104730989123407855638) (lf 12886179904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912656949392) (lf 1135017065582280776) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986667575) (lf 1153055654153191432) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 9076861011850404134926) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 1044920335231418382) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049477) (lf 3359055) (lf 1044931877552914464) (lf 95118293049477)) (node (lf 130304812884133) (lf 8264852992934283558928) (lf 130304812884133) (lf 130304812884133)) (node (lf 98530627489893313900199942) (lf 8265006131814288850990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925283) (lf 1062946279485440048) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559503) (lf 711647910458277904) (lf 1153022670682914852) (lf 114910844559503)) (node (lf 1466419) (lf 918821195871780894) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 7822284278442500816950) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 8560027915313891016712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 1008893184392585246) (lf 1153056756349190192) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 963886878959517780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 123158993305676) (lf 64327672045637) (lf 64327672045637)) (node (lf 1024123) (lf 7305649320498383061004) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 3825524745) (lf 13691805772) (lf 3825524745) (lf 3825524745)) (node (lf 35737953509409) (lf 810742496161595436) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101304989) (lf 1062934734277804054) (lf 15101304989) (lf 15101304989))) (node (node (lf 43432789794823) (lf 3490135) (lf 140750642249760) (lf 43432789794823)) (node (lf 61026049777679) (lf 8264925050528321617936) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 7896161322331974303790) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1071964473856475204) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 954842291477438480) (lf 1153035864822644772) (lf 12013723795)) (node (lf 64324987297813) (lf 1135001674567352364) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 117659958689846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 9002803816279254106120) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286299) (lf 107213927071788) (lf 9076861034940148318264) (lf 1286299)) (node (lf 12416639157) (lf 94568603549726) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 138552827412566) (lf 14295802005) (lf 14295802005)) (node (lf 1153060608667254972) (lf 1153030365653811212) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1107963581577822222) (lf 1204359)) (node (lf 999903581552459926) (lf 98961281540148) (lf 8560226107782356140102) (lf 999903581552459926)) (node (lf 1564851) (lf 7527091324072197799966) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 140747891343368) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1006739467) (lf 3473723) (lf 8707691947592964833302) (lf 1006739467)) (node (lf 15772016811) (lf 15033720928) (lf 15772016811) (lf 15772016811)) (node (lf 581699) (lf 918828887218683948) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 17181138976) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9346855575561) (lf 3244397) (lf 140753326932000) (lf 9346855575561)) (node (lf 131403384938639) (lf 864770298527350800) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638077641) (lf 8265006135112823734324) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 140753327317100) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295670933) (lf 112163273539660) (lf 8707691956389057855526) (lf 14295670933)) (node (lf 9002857885867424759972) (lf 100066027749430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535523123217) (lf 116561118134336) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706483601589) (lf 9076689871766028861448) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 3358987) (lf 9002803819577788989454) (lf 4630618117)) (node (lf 1351717) (lf 13087719478) (lf 9076861061328427384936) (lf 1351717)) (node (lf 12953559197) (lf 112160789856286) (lf 12953559197) (lf 12953559197)) (node (lf 1007709) (lf 85221680873486) (lf 1007709) (lf 1007709))) (node (node (lf 86321394720907) (lf 3162439) (lf 1098968476816801824) (lf 86321394720907)) (node (lf 97318390292621) (lf 1008892088102420496) (lf 97318390292621) (lf 97318390292621)) (node (lf 125907840344261) (lf 138550008840236) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 891803996086911014) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26940249612297) (lf 3219847) (lf 8560081973902582349860) (lf 26940249612297)) (node (lf 35737416605713) (lf 116557896908816) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 8265096207105371308084) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 882780298318970888) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 878300893987373086) (lf 7305793455477668479024) (lf 12282159251)) (node (lf 135802102669491) (lf 1008916278163537992) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1152999579327774732) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3211543) (lf 738671705165398036) (lf 1543577607)) (node (lf 819750800901554310) (lf 109962102161480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575607) (lf 138549069316126) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 738675560972320788) (lf 1663131) (lf 1663131))) (node (node (lf 6346382602072256233604) (lf 3211601) (lf 891813885987192864) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 6641602564839673528336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575462789314) (lf 900815588220796974) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 140749300785200) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559497) (lf 810727102260609040) (lf 8707745998485074772004) (lf 114910844559497)) (node (lf 16308936883) (lf 1008893188419354654) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 109963377180726) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 6494001586253917896712) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237141) (lf 1134993975838007326) (lf 1153029269094957112) (lf 1237141)) (node (lf 1515577) (lf 14362574934) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 1135023662652096590) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050675347548) (lf 9076536751577721241612) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 1153051256911921172) (lf 13355901063)) (node (lf 3288637449) (lf 123151745400899) (lf 3288637449) (lf 3288637449)) (node (lf 11806208975238779502624) (lf 98967589650476) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16980353229) (lf 96767425511456) (lf 16980353229) (lf 16980353229))) (node (node (lf 81605370723237347941498886) (lf 3440987) (lf 1071965570347876384) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 7084360451406527102992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12101532530700077006856) (lf 8265105211006091182126) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9003074085041038983332) (lf 1062958374113345606) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 9664225296) (lf 9076843009546522525732) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 95667981238318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523139655) (lf 8265042170506912530496) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 7674674271766769500168) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506572181645) (lf 13087637548) (lf 7674737355146901635140) (lf 121506572181645)) (node (lf 516157) (lf 783713201815928862) (lf 516157) (lf 516157)) (node (lf 134704470204565) (lf 698134917183275016) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001663) (lf 8707908114877520871436) (lf 17249001663) (lf 17249001663)))))) (node (node (node (node (node (lf 286725) (lf 140753999085790) (lf 1153055654421626892) (lf 286725)) (node (lf 8117414155484147122316) (lf 95668451000366) (lf 1153030369411907652) (lf 8117414155484147122316)) (node (lf 516147) (lf 9297942726354516951070) (lf 516147) (lf 516147)) (node (lf 65426780905495) (lf 747682759421771784) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 4899086345) (lf 3506485) (lf 1107967979624333334) (lf 4899086345)) (node (lf 3825606665) (lf 1008922871206674499) (lf 3825606665) (lf 3825606665)) (node (lf 141300197744817) (lf 100067101294636) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338127) (lf 108856349032475) (lf 6510338127) (lf 6510338127))) (node (node (lf 96216999387271) (lf 3408225) (lf 1062963868517138464) (lf 96216999387271)) (node (lf 105015240155303) (lf 8264952072126085890064) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 7379517383576880857140) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1098992668690514000) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537312403) (lf 107212988186654) (lf 1153052357497307172) (lf 10537312403)) (node (lf 99517816152213) (lf 1135002774078980142) (lf 99517816152213) (lf 99517816152213)) (node (lf 43435743043599) (lf 7896125303430559924288) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 7305793433487435923464) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597579) (lf 3326211) (lf 7231862345302922264590) (lf 1597579)) (node (lf 53330676293663) (lf 1008905279020490804) (lf 9003056051943247773766) (lf 53330676293663)) (node (lf 1400987) (lf 864777995108745246) (lf 1400987) (lf 1400987)) (node (lf 15101255881) (lf 738675560435449868) (lf 15101255881) (lf 15101255881))) (node (node (lf 13624254603) (lf 3440961) (lf 9076861016248450646038) (lf 13624254603)) (node (lf 26941055082509) (lf 16912449603) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 954857684640317484) (lf 1663171) (lf 1663171)) (node (lf 1585320401323032608) (lf 891802896575283236) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 26939175854089) (lf 3482023) (lf 6494001601647080685604) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 7527172381168909221904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 109963242962996) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 1152998479547695112) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957683957892) (lf 117658213859395) (lf 8707800042780114944038) (lf 7822230220957683957892)) (node (lf 1499191) (lf 1135007172125491254) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 123158187999296) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135041812513980596) (lf 1153035862943596552) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 8560226076996030562318) (lf 11074084997)) (node (lf 810742502000967812) (lf 954868679756505152) (lf 1153055660864077932) (lf 810742502000967812)) (node (lf 12684992669) (lf 10603839518) (lf 12684992669) (lf 12684992669)) (node (lf 1007699) (lf 747682759824424974) (lf 1007699) (lf 1007699))) (node (node (lf 112711552835723) (lf 3342663) (lf 936839987327189024) (lf 112711552835723)) (node (lf 103915728511141) (lf 6641539514444890226704) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 7896026214343152943150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 140748629696550) (lf 1876131) (lf 1876131))) (node (node (lf 82209907429036952849072136) (lf 3473789) (lf 7305739405685070168100) (lf 82209907429036952849072136)) (node (lf 106114751766673) (lf 138548129792016) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928551661581) (lf 9298122882434240004148) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930162339885) (lf 1107960283042938888) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12282159239) (lf 918841536971112478) (lf 8560226095687728234544) (lf 12282159239)) (node (lf 135802102669463) (lf 1008918477186793548) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 7896161338824648720460) (lf 16309199059) (lf 16309199059)) (node (lf 7986913337) (lf 792710503452639244) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617434119) (lf 3473695) (lf 7231862348601457147924) (lf 2617434119)) (node (lf 3288653861) (lf 112155421147203) (lf 3288653861) (lf 3288653861)) (node (lf 12819292319) (lf 7895990184446622285868) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 85222217744406) (lf 8389402717) (lf 8389402717))) (node (node (lf 7527046286980976582788) (lf 3473749) (lf 1107986671322202144) (lf 7527046286980976582788)) (node (lf 1433647) (lf 7822194185559232315408) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1062950677531951160) (lf 6778560549) (lf 6778560549))) (node (node (lf 936845489248256136) (lf 900809545336029200) (lf 8781541981979301953572) (lf 936845489248256136)) (node (lf 31339638579237) (lf 819749700650844204) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 954863182198456374) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 8707610875103090622472) (lf 1957999) (lf 1957999))) (node (node (lf 1220745) (lf 810742495423397932) (lf 8560226100085774745656) (lf 1220745)) (node (lf 4362543159) (lf 6641602572536254922782) (lf 4362543159) (lf 4362543159)) (node (lf 16443416787) (lf 16912449614) (lf 16443416787) (lf 16443416787)) (node (lf 141304224719085) (lf 7674674273965792755724) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135255903944894) (lf 738668406630514702) (lf 77978150488493595035746308)) (node (lf 86440483642843358226989070) (lf 1008901980485607470) (lf 1153035866970128452) (lf 86440483642843358226989070)) (node (lf 417835) (lf 810734799580200990) (lf 417835) (lf 417835)) (node (lf 12618104422856248573974) (lf 891797947497889800) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 13490004103) (lf 3424567) (lf 7231862349700968775702) (lf 13490004103)) (node (lf 10920940896786848186376) (lf 1135023665269669972) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 141300197695665) (lf 7896071249239915102252) (lf 141300197695665) (lf 141300197695665)) (node (lf 6375989279) (lf 127553751547936) (lf 6375989279) (lf 6375989279))) (node (node (lf 6420178585566483398790) (lf 3514795) (lf 140751447654432) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 7527091316375616405520) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147913) (lf 100067638165556) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1099005862830047336) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 100066498150454) (lf 7674638259462424887334) (lf 117108525670547)) (node (lf 101716973625493) (lf 98966516121652) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 954868679756595264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329415253) (lf 9002893888271801679880) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8781388847497343172622) (lf 1089541)) (node (lf 1297089473536073744) (lf 1135006070465912884) (lf 9003056057440805912656) (lf 1297089473536073744)) (node (lf 4362575917) (lf 105563719991326) (lf 4362575917) (lf 4362575917)) (node (lf 1843413) (lf 882790748511567884) (lf 1843413) (lf 1843413))) (node (node (lf 1155085) (lf 3547567) (lf 828752495148040224) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 783712106733486096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 55531042086981) (lf 116559775957036) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821469) (lf 1071946881670430756) (lf 17248821469) (lf 17248821469))) (node (node (lf 44533509398543) (lf 3375481) (lf 8560036937906308562980) (lf 44533509398543)) (node (lf 35737416622125) (lf 918813494055895056) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 8265060178308352278580) (lf 15772262603) (lf 15772262603)) (node (lf 15638249672) (lf 7305577260705321746440) (lf 15638249672) (lf 15638249672))) (node (node (lf 47830836371463) (lf 1278019) (lf 1153049059096592422) (lf 47830836371463)) (node (lf 65424633159703) (lf 954868684588482624) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085524113) (lf 112163608428616) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 9003074032256896827400) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3260687) (lf 9003056021156922195982) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 882783600545136654) (lf 1810635) (lf 1810635))) (node (node (lf 95118293082253) (lf 3440973) (lf 828759092217905184) (lf 95118293082253)) (node (lf 130304812916909) (lf 7526983229984559317008) (lf 130304812916909) (lf 130304812916909)) (node (lf 47834058006599) (lf 864786791201767470) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 891809493645049904) (lf 1892515) (lf 1892515))) (node (node (lf 114908697059469) (lf 89620667826192) (lf 8781478931584518651940) (lf 114908697059469)) (node (lf 864788446912544912) (lf 819742004069449758) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114947084) (lf 7379562420672666271798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 6789140484234552836104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532435) (lf 954870333990141982) (lf 9003074054247129382960) (lf 118208171532435)) (node (lf 135801968320663) (lf 123155772080206) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 8265105227498765598796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 206716105818168) (lf 140746883858444) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 9002803822876323872788) (lf 10134560903)) (node (lf 3825606695) (lf 1008918473160097859) (lf 3825606695) (lf 3825606695)) (node (lf 1564831) (lf 7084360466799689891884) (lf 1564831) (lf 1564831)) (node (lf 15101305045) (lf 828747553654112278) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789811215) (lf 3408215) (lf 1044942872669356064) (lf 43432789811215)) (node (lf 61026184060943) (lf 7084333429808762830864) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874311) (lf 1008901980485697582) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 936856485035114564) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 8781587017975575740452) (lf 10134659219)) (node (lf 31339638464533) (lf 954857689472204844) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 116560447045686) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503516619794991923246) (lf 7231916385199915925512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 918828887084204067) (lf 8707908139066776682552) (lf 1269787)) (node (lf 466997) (lf 7822194193255813709854) (lf 466997) (lf 466997)) (node (lf 16443482325) (lf 9298167936022699835476) (lf 16443482325) (lf 16443482325)) (node (lf 1153060609204256988) (lf 8560172032700990390284) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 936826793187606542) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 878307492533633076) (lf 9003074065242245660740) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 98966650126366) (lf 1548467) (lf 1548467)) (node (lf 16577650887) (lf 1071941932593037320) (lf 16577650887) (lf 16577650887))) (node (node (lf 13490069641) (lf 3359035) (lf 8707601875600417259542) (lf 13490069641)) (node (lf 11611234443) (lf 14362894422) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231119024) (lf 7527172396562072010796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967038111) (lf 134148203479067) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206245908614) (lf 3309923) (lf 140753058463776) (lf 783713206245908614)) (node (lf 131403384971407) (lf 100065222246416) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012101) (lf 864790089736650804) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1099008059235991579) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295474325) (lf 107215269888064) (lf 7231952430489609371686) (lf 14295474325)) (node (lf 134702859460773) (lf 1135006072613863476) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750412365) (lf 1135012667535769664) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 8560181037701221892104) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 6789149494732342476814) (lf 4630585349)) (node (lf 1368227) (lf 1008906383028650038) (lf 9076861048134287851600) (lf 1368227)) (node (lf 8389107757) (lf 7822338308443889827870) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 1062934733606715404) (lf 778333) (lf 778333))) (node (node (lf 9887797105876965343236) (lf 3260741) (lf 1044925280483049504) (lf 9887797105876965343236)) (node (lf 90673421238057828838834188) (lf 900805697045331984) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926681115941660810297348) (lf 9298122878036193493036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 828753594659684379) (lf 876645) (lf 876645))) (node (node (lf 26940249612301) (lf 3506553) (lf 6789194542823244169252) (lf 26940249612301)) (node (lf 35737416622097) (lf 9664315408) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388921925) (lf 1008905279020580916) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 747672307484590088) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777044238822162438) (lf 878296495940796446) (lf 7674674293757002055728) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 1135012669683630144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329734800) (lf 8265096218100487585864) (lf 123159329734800) (lf 123159329734800)) (node (lf 13798700558169410289718) (lf 639588115048153100) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 1153051256509267982) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 1135014321366990912) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 9298122870339612098590) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 1062934733740933134) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093893) (lf 3408207) (lf 1098975073886666784) (lf 112710479093893)) (node (lf 130303739076749) (lf 86871082516496) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 105564793733166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 1071953478740197424) (lf 1990851) (lf 1990851))) (node (node (lf 97316510998665) (lf 878288798419763216) (lf 7305793448880598712356) (lf 97316510998665)) (node (lf 3691421747) (lf 86871888216094) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 8265006136212335362102) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 8707601867903835865096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 7305793459875714990136) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 14228357204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 9298167931624653324364) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007731) (lf 7674584201973245181964) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208351879) (lf 3440941) (lf 8560181044298291658772) (lf 11208351879)) (node (lf 7046897703) (lf 1135019264605519939) (lf 7046897703) (lf 7046897703)) (node (lf 96716463925156082222497824) (lf 7822230229749414133804) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 14832804045) (lf 90170355646496) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863667727) (lf 3539287) (lf 936857579513495584) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 95667175669776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1098986069473263684) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 8707908128071660404772) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 819750800162471982) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 123157516910646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1153018270757289992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1302683) (lf 954857684640227372) (lf 1153051259327840312) (lf 1302683)) (node (lf 12953526455) (lf 9297933719155262193694) (lf 12953526455) (lf 12953526455)) (node (lf 16443416725) (lf 138553498501216) (lf 16443416725) (lf 16443416725)) (node (lf 1139544861982818492) (lf 8560226075896518934540) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 140747018076174) (lf 1335431)) (node (lf 999903581552459918) (lf 954862087988478004) (lf 8707800060372300988486) (lf 999903581552459918)) (node (lf 1564843) (lf 819741998834958366) (lf 1564843) (lf 1564843)) (node (lf 9076798001593970114710) (lf 698136016963354636) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 2885787659) (lf 3522875) (lf 1153022669743390742) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 15033172035) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 614467) (lf 7822338316140471222316) (lf 614467) (lf 614467)) (node (lf 12986944728738600452128) (lf 747687708499165220) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 18143082831885) (lf 3309933) (lf 1108016358136594464) (lf 18143082831885)) (node (lf 7010555477762724118670) (lf 7822284257551779889168) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399305) (lf 105565196386356) (lf 14027399305) (lf 14027399305)) (node (lf 9076870068535266164902) (lf 630578716770140168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626117) (lf 10940022862) (lf 9076626837863919976486) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 954863187030343734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412305) (lf 9298113881832055013440) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461525) (lf 1153030365385375752) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 1153018271159943182) (lf 4630683653)) (node (lf 3557138469) (lf 1135007169977540662) (lf 1153051262549065832) (lf 3557138469)) (node (lf 16980123837) (lf 9298077834343338311710) (lf 16980123837) (lf 16980123837)) (node (lf 761883) (lf 78073580224526) (lf 761883) (lf 761883))) (node (node (lf 95117487743115) (lf 3211591) (lf 1107975676205760544) (lf 95117487743115)) (node (lf 130304007577771) (lf 10470162448) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713432342661) (lf 7896017207143898185774) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 936839992360697894) (lf 1892581) (lf 1892581))) (node (node (lf 44532435656713) (lf 3375485) (lf 9002803831672416895012) (lf 44532435656713)) (node (lf 4362477585) (lf 9298113855443775946768) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 891787497707929608) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429642899) (lf 864780749256523806) (lf 7674728336952530599984) (lf 14429642899)) (node (lf 105015777091751) (lf 13423050824) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 138551887888456) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 6051207673089068548108) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 792714901499150356) (lf 2617319431)) (node (lf 1035927981531652258) (lf 109964249645128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 999920077649821850) (lf 792718756500865044) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7526974222789667537028) (lf 3244369) (lf 936849882931986464) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 6715389541134645952528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 963880284776317062) (lf 109962840309806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 882806692436803640) (lf 7315726437) (lf 7315726437))) (node (node (lf 792713258540826760) (lf 819734301515366416) (lf 9076680879959936892964) (lf 792713258540826760)) (node (lf 12282388627) (lf 10604478494) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 918834384776822838) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 6789149491433807593480) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416376969) (lf 1135014319085289502) (lf 7674737348549831868472) (lf 12416376969)) (node (lf 35737953558581) (lf 1135024764311535702) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 1008923970718318670) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675347516) (lf 7674593209172499939340) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 792716001010778134) (lf 13356032135)) (node (lf 7046832165) (lf 1335374) (lf 7046832165) (lf 7046832165)) (node (lf 11806208975238511067168) (lf 9297969755648862617644) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14832738461) (lf 101165472088096) (lf 14832738461) (lf 14832738461))) (node (node (lf 81605370723245044590043142) (lf 3490139) (lf 1098987168514752544) (lf 81605370723245044590043142)) (node (lf 91277957943850287122137102) (lf 7379508356586416799760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512069) (lf 117659421818926) (lf 13490512069) (lf 13490512069)) (node (lf 7449944167) (lf 1071965573368102982) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801122323) (lf 13087408144) (lf 1153049058962374692) (lf 46732801122323)) (node (lf 93091568025198314593222676) (lf 954858788983832622) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806791) (lf 109964048269376) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 8560117987306438590472) (lf 16443662547) (lf 16443662547))) (node (node (lf 846763051944411276) (lf 1135001675037114412) (lf 8560181070686570725444) (lf 846763051944411276)) (node (lf 499763) (lf 7822203200455068467230) (lf 499763) (lf 499763)) (node (lf 9003002017000365523092) (lf 698136016694919176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248936159) (lf 9003056020057410568204) (lf 17248936159) (lf 17248936159)))))) (node (node (node (node (node (lf 90119) (lf 140753999085758) (lf 6051198666989325418510) (lf 90119)) (node (lf 1302559) (lf 107214061289518) (lf 8560226106682844512324) (lf 1302559)) (node (lf 516139) (lf 6715425577628246376478) (lf 516139) (lf 516139)) (node (lf 12618104422856248672326) (lf 792718755695558664) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 9740205138888510980100) (lf 3522869) (lf 6125057705276382412822) (lf 9740205138888510980100)) (node (lf 7046897713) (lf 14228414548) (lf 7046897713) (lf 7046897713)) (node (lf 106115557171377) (lf 9297978762848117375020) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338079) (lf 108862053597216) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938927759) (lf 3440993) (lf 1071971067906097184) (lf 96217938927759)) (node (lf 97318524477583) (lf 98965710602256) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 7527091336166825705524) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1107999867945271376) (lf 6912794663) (lf 6912794663))) (node (node (lf 12147925139) (lf 107213927710764) (lf 9076897052742051069988) (lf 12147925139)) (node (lf 134702322573477) (lf 819754098697355316) (lf 134702322573477) (lf 134702322573477)) (node (lf 61029271330887) (lf 8265060184905422045248) (lf 61029271330887) (lf 61029271330887)) (node (lf 1108019665060905138) (lf 7674728314962298044424) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7305649321597894688782) (lf 1335443)) (node (lf 53330676293649) (lf 12080930868) (lf 1153049061244076102) (lf 53330676293649)) (node (lf 855787295240175770) (lf 7822284265248361283614) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843415) (lf 747682759690207244) (lf 1843415) (lf 1843415))) (node (node (lf 11476787339) (lf 3473729) (lf 1153055655092715542) (lf 11476787339)) (node (lf 59926672416805) (lf 16913031292) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 963864884029276204) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 936838892849070116) (lf 15101321425) (lf 15101321425))) (node (node (lf 44531361898505) (lf 3252619) (lf 6789149506826970382372) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 900799095546380304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 9298059832039456702516) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 639585916024897544) (lf 15638249700) (lf 15638249700))) (node (node (lf 1237015) (lf 117660831678550) (lf 1153035864956862502) (lf 1237015)) (node (lf 31339772698647) (lf 900825489059938368) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396576851988690042896) (lf 9298167925027583557696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1135041812513849524) (lf 8707908112678497615880) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 8707800029585975410702) (lf 13221568645)) (node (lf 1026919682631049378) (lf 954870336271843392) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16980091053) (lf 1134993975838097438) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608356753915930) (lf 792718756098211854) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 86321394720901) (lf 3457353) (lf 1044926379994693664) (lf 86321394720901)) (node (lf 97318390243469) (lf 6715326490739862650896) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 140748629434406) (lf 1925351) (lf 1925351))) (node (node (lf 82209907429036952849055752) (lf 3506557) (lf 7674674287159932289060) (lf 82209907429036952849055752)) (node (lf 864788446912544912) (lf 774706007795662878) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114947140) (lf 123157382692916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 140746615422984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429642887) (lf 86866653634590) (lf 8707800048277673082928) (lf 14429642887)) (node (lf 135801968418983) (lf 13691486284) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 7986815033) (lf 828739301008474124) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 7305649324896429572116) (lf 4764917767)) (node (lf 3825524773) (lf 112163272900684) (lf 3825524773) (lf 3825524773)) (node (lf 1564855) (lf 8264925065921484406828) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 738675561106538518) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3490133) (lf 140749836845088) (lf 1171471)) (node (lf 26941189349391) (lf 8264916043329066860560) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453701) (lf 112161863598126) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1071957876786708536) (lf 15906709733) (lf 15906709733))) (node (node (lf 936845489248239752) (lf 900827137522073616) (lf 9002902910864219226148) (lf 936845489248239752)) (node (lf 31339638579221) (lf 864785696924631084) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 1008906378532208694) (lf 130306960629957) (lf 130306960629957)) (node (lf 61030076637231) (lf 9002758780282980319240) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1515669) (lf 819749694678155308) (lf 8707800052675719594040) (lf 1515669)) (node (lf 466999) (lf 6715389548831227346974) (lf 466999) (lf 466999)) (node (lf 14295916693) (lf 8265105231896812109908) (lf 14295916693) (lf 14295916693)) (node (lf 141304224719069) (lf 1153022669072302092) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 747675606019473422) (lf 1106053)) (node (lf 86441664234464075638292494) (lf 11678277678) (lf 8707908145663846449220) (lf 86441664234464075638292494)) (node (lf 1007667) (lf 7822230222052832739358) (lf 1007667) (lf 1007667)) (node (lf 14430134471) (lf 936833943771676680) (lf 14430134471) (lf 14430134471))) (node (node (lf 9731907717) (lf 3473719) (lf 7305649325995941199894) (lf 9731907717)) (node (lf 1400875) (lf 1135023662652096579) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 8265006130714777223212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843423) (lf 129752774836256) (lf 1843423) (lf 1843423))) (node (node (lf 711647915559436422) (lf 3539297) (lf 1062977062656868384) (lf 711647915559436422)) (node (lf 131403519221903) (lf 819734302253563920) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399365) (lf 9297978767246163886132) (lf 14027399365) (lf 14027399365)) (node (lf 15638257831) (lf 1108013062084804712) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 107214598799414) (lf 8560081975002093977638) (lf 117110136283283)) (node (lf 134702591025317) (lf 954862087518715956) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465358) (lf 963875879145553984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 9076680864566774104072) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 872488965) (lf 3178761) (lf 9002749776382260445198) (lf 872488965)) (node (lf 303139) (lf 1135014320561684532) (lf 1153049061915164752) (lf 303139)) (node (lf 8389140541) (lf 9298023791147809767454) (lf 8389140541) (lf 8389140541)) (node (lf 1745097) (lf 891797947766325260) (lf 1745097) (lf 1745097))) (node (node (lf 42332338626571) (lf 3178821) (lf 882795691481792544) (lf 42332338626571)) (node (lf 90673421238059478307651620) (lf 810733704497758224) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734412128261) (lf 9298113870836938735660) (lf 46734412128261) (lf 46734412128261)) (node (lf 17248821457) (lf 1107975678689460260) (lf 17248821457) (lf 17248821457))) (node (node (lf 18143082815497) (lf 3408249) (lf 8707610890496253411364) (lf 18143082815497)) (node (lf 26941189365777) (lf 7822338300747308433424) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 112162266251316) (lf 13758980235) (lf 13758980235)) (node (lf 15638233288) (lf 7305586267904576503816) (lf 15638233288) (lf 15638233288))) (node (node (lf 47832447049751) (lf 1597596) (lf 9076861025044543668262) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 963875883843240000) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159329734856) (lf 963880277192065096) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896983) (lf 9076861008551869251592) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 1153049057485979662) (lf 11074183301)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 9298113863140357341214) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 891797947900542990) (lf 1810587) (lf 1810587))) (node (node (lf 112710479126669) (lf 3457357) (lf 882802288551657504) (lf 112710479126669)) (node (lf 130304007577741) (lf 711647911196475408) (lf 130304007577741) (lf 130304007577741)) (node (lf 56630687948871) (lf 7822284274044454305838) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 936845489918836784) (lf 1990891) (lf 1990891))) (node (node (lf 97316511015049) (lf 107212853870608) (lf 9002839860469435924516) (lf 97316511015049)) (node (lf 105564995960976) (lf 864778000343236638) (lf 105564995960976) (lf 105564995960976)) (node (lf 100344827939107644646129676) (lf 7527136373262611120182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 7305649318299359805448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488007) (lf 963877533244899358) (lf 9076861030542101807152) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 1278030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 117661435084876) (lf 1744981) (lf 1744981)) (node (lf 206716105719864) (lf 6789140486433576091660) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 11208302727) (lf 3522857) (lf 1153022669609173012) (lf 11208302727)) (node (lf 3288653833) (lf 13691543628) (lf 3288653833) (lf 3288653833)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 882787998591647766) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863553039) (lf 3424599) (lf 1062957271447273504) (lf 43433863553039)) (node (lf 25841409253391) (lf 7527055287578597376016) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 11677581358) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 79170072240144) (lf 9002947946860493013028) (lf 12013707411)) (node (lf 64325255864357) (lf 963864888726962220) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 9298113876334496874550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493358686254) (lf 7674638242969750470664) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 253979) (lf 918828892922937388) (lf 1153049060304551992) (lf 253979)) (node (lf 532537) (lf 7895981169550786134046) (lf 532537) (lf 532537)) (node (lf 14832803989) (lf 138552693194836) (lf 14832803989) (lf 14832803989)) (node (lf 1153060609204256956) (lf 7674737324360576057356) (lf 1153060609204256956) (lf 1153060609204256956))))) (node (node (node (node (lf 1597573) (lf 141304157438144) (lf 1044913185855111182) (lf 1597573)) (node (lf 855771350710796430) (lf 918833285130903604) (lf 9076861041537218084932) (lf 855771350710796430)) (node (lf 1548459) (lf 9297969747952281223198) (lf 1548459) (lf 1548459)) (node (lf 14430036119) (lf 1098963530357309448) (lf 14430036119) (lf 14430036119))) (node (node (lf 900799099506311300) (lf 3391803) (lf 9002749780780306956310) (lf 900799099506311300)) (node (lf 15772000427) (lf 1135024766928781398) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620096901296) (lf 109962706092076) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826975) (lf 134150821412896) (lf 1826975) (lf 1826975))) (node (node (lf 783713206178758790) (lf 3178861) (lf 1099008059235991584) (lf 783713206178758790)) (node (lf 105015105872015) (lf 9297978747454954586128) (lf 105015105872015) (lf 105015105872015)) (node (lf 13490495625) (lf 7822284277342989189172) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1099008061853302892) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147925125) (lf 109961632350275) (lf 7674674288259443916838) (lf 12147925125)) (node (lf 134702322458773) (lf 864791194482769974) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523155985) (lf 7896161332227578953792) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576213) (lf 8707754990291166740488) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 9002758783581515202574) (lf 1409392645)) (node (lf 1400995) (lf 1008913531129298998) (lf 1153051260938453072) (lf 1400995)) (node (lf 12953559221) (lf 7896125284738862252062) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 1071941932861472780) (lf 761939) (lf 761939))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 1062939679260966944) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 85771571281936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115943859833552900) (lf 123156845821996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 828753601303609382) (lf 827427) (lf 827427))) (node (node (lf 44532435656717) (lf 3539321) (lf 7305703376888051138596) (lf 44532435656717)) (node (lf 4362477613) (lf 1134986279256702992) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162635) (lf 12080234548) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726091) (lf 792708304429383688) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777044239291965446) (lf 783715955963707422) (lf 8560118009296671146032) (lf 10256777044239291965446)) (node (lf 93696104730989123407757334) (lf 918844285615964232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159329702032) (lf 116561655005256) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880279) (lf 6051171644292049518604) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 3277077) (lf 6051207677487115059220) (lf 1105927)) (node (lf 127005875364007) (lf 918844288233209928) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 1071941932995690510) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835717) (lf 3457359) (lf 1107982273275625504) (lf 112711552835717)) (node (lf 130304812884109) (lf 9297870661063897497616) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217821732469624815622) (lf 9298023799943902789678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 1098975076504469552) (lf 1990819) (lf 1990819))) (node (node (lf 114908697043081) (lf 774698305241579536) (lf 7674728330355460833316) (lf 114908697043081)) (node (lf 12282405043) (lf 954849992890810398) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 105565330604086) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 9002749773083725561864) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659209) (lf 10603749406) (lf 7674728341350577111096) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 1135023664799907924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 138552156323916) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007723) (lf 8560027917512914272268) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 9003056024455457079316) (lf 13355835527)) (node (lf 7046750217) (lf 117653516173347) (lf 7046750217) (lf 7046750217)) (node (lf 11806208975238779568176) (lf 7896017206044386557996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353237) (lf 90168208162848) (lf 16980353237) (lf 16980353237))) (node (node (lf 81604190059559036492267526) (lf 3359067) (lf 1044943972181000224) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 9297942718657935556624) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161436819) (lf 1008885487811190800) (lf 8781695104366632828964) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 864786796436258862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 9298167919530025418806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 7231952413996934955016) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 1008900880973979692) (lf 1153055657374416952) (lf 1269907)) (node (lf 12953526453) (lf 7084333437505344225310) (lf 12953526453) (lf 12953526453)) (node (lf 121510330671253) (lf 85221278965768) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001711) (lf 8781587004781436207116) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 6125057700878335901710) (lf 1597575)) (node (lf 8191210140077751713934) (lf 954862082686738484) (lf 9002947965552190685254) (lf 8191210140077751713934)) (node (lf 1564827) (lf 8264961087021922041886) (lf 1564827) (lf 1564827)) (node (lf 15101255893) (lf 698139315498287116) (lf 15101255893) (lf 15101255893))) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 7305793441184017317910) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 15033983072) (lf 1417261) (lf 1417261)) (node (lf 680003) (lf 7896125292435443646508) (lf 680003) (lf 680003)) (node (lf 1585320401457348640) (lf 792723704772952100) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 26939175854093) (lf 3162479) (lf 1108019656671526944) (lf 26939175854093)) (node (lf 8781505959783715651750) (lf 8265006115321614434320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035209) (lf 9298023803242437673012) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 6493884492663606050824) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 10469621827) (lf 1153022670817132582) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 963870386285101110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461493) (lf 8560226073697495678984) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 1153022669206519822) (lf 4630814725)) (node (lf 99517413499013) (lf 1135014320695902262) (lf 9076870070726705397868) (lf 99517413499013)) (node (lf 12685058221) (lf 954849988058923038) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 738668406630473742) (lf 778323) (lf 778323))) (node (node (lf 112709673787531) (lf 3227975) (lf 140748494503968) (lf 112709673787531)) (node (lf 95119232770189) (lf 1134992877669023760) (lf 95119232770189) (lf 95119232770189)) (node (lf 117111747289221) (lf 8264952088618760306734) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3391869) (lf 9076590807967389319204) (lf 44533509398537)) (node (lf 106114751783085) (lf 117657408552976) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 9298113875234985246772) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 936823494652723208) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10671546503) (lf 864777994370547742) (lf 8560172052492199690288) (lf 10671546503)) (node (lf 135802505339063) (lf 1135017067730141256) (lf 135802505339063) (lf 135802505339063)) (node (lf 7718232147) (lf 954875276826361932) (lf 7718232147) (lf 7718232147)) (node (lf 16577650871) (lf 8559964867118130970636) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 936830091722489876) (lf 4764803079)) (node (lf 1035923583015338118) (lf 13422362691) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575583) (lf 7379481350381815316524) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 936833944576983060) (lf 1810525) (lf 1810525))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 1044936275599491104) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 7084324422609508073488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035937878814244998) (lf 9298059828740921819182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 891813891691561016) (lf 7047258181) (lf 7047258181))) (node (node (lf 936828446616682632) (lf 864780748316999696) (lf 7674737337554715590692) (lf 936828446616682632)) (node (lf 16308953267) (lf 1134993977985957918) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301381) (lf 7822338321638029361206) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 7231871349203642138632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237129) (lf 783720904101576748) (lf 8560181064089500958776) (lf 1237129)) (node (lf 3825655861) (lf 15033663584) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 14362001486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675216444) (lf 7674638245168773726220) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 891795194289324054) (lf 7305658333200028598407)) (node (lf 3825508361) (lf 639043) (lf 3825508361) (lf 3825508361)) (node (lf 11806208974138999439392) (lf 7084369473998944649260) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16980353181) (lf 107756703186971) (lf 16980353181) (lf 16980353181))) (node (node (lf 87420906365067) (lf 3539291) (lf 1107994367903711264) (lf 87420906365067)) (node (lf 97318524510375) (lf 7527082309176361648144) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147973) (lf 123156980039726) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1044949473161969744) (lf 7986815079) (lf 7986815079))) (node (node (lf 1243022085866012676) (lf 1134986279256612880) (lf 9003074047650059616292) (lf 1243022085866012676)) (node (lf 101716973740197) (lf 963865988238589998) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523106831) (lf 9298059838636526469184) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 990878240020267148) (lf 1135001672419401772) (lf 8707755023276515573828) (lf 990878240020267148)) (node (lf 499755) (lf 7895990176750040891422) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 698140414741495816) (lf 1761367) (lf 1761367)) (node (lf 17248936127) (lf 9003074034455920082956) (lf 17248936127) (lf 17248936127)))))))
set_option maxRecDepth 524288 in
private def p40772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a2c3ba53538a2a1c92945c1f509420d041878e650c4e18c426d84c7008e4d4c77c8e111ca63bfc277928aa6b717c4212841909420b640298631098d0b5e2b592510fee0b5c2f44e658e121c9a16bc42508461f9440b843908c21bbc2f887ab0f461b2416b848f05920e6439381e503b60f4c73283e7174539967718ea10506382216bc439071e123416c42cd8dde1f943ad875d24a21ff43ff82d71fbe399416682bd2522109c3bf87a30f4a17b41c1835712ce1b6438487130c5e4d6a9aec59d1bbd4d6e5d183e7177a1c8c8ef91e509ce47629acc41111424d364a588949ccb1bbc3f2875b05ae3f7c3ae8e65082e108414982c10eea1b249a6462b8c56205a49fc45108ed209e49f8827120a1a7a9aac7231af924c64a187cd105320a449853538e462ef29a8c6650fb512ce24c84b2a69724e445d5349a6924d2c863826521694d2e13e827121514d2685590d304d643027efc64f0cb615c2732c2d70ffe1bbc3f2875d1cca1bbc16984270efe0e1c3d24e6585b210fc21c87ab0c5a205a3eec7d30fb915b6097813d02763f7a16bc7fd0dde1f943ad875d01a20b3c06b82d50aba03142b682c305ae399432e93430bca1e8a732c7ff0fee1ff40fb93510d921b5436b802b0e4e3994037806b26a5399632c934b00f201f430e85230eea095473293491da23aa413d8e10a6974d549a5935900e64d4a9acc65908460f6430e93591cc94d2e03b831d26964d669a48ed126af3aa41328ebea6ab148c03b9353863a1dd23edc7d30fb54d46211934d8f461e942fa934d07314d3e38487249ccb07d47458e811d1a39942798db9186606bc6ad534d8c5a0fdc40b5349a6923b3c13e8ea6a6973a2c73d8e791c7604b41748af4a6934d2474f82831c0d4d260a0872316554d1e24c86df09e612ca9a2c7750526109a3bec2bd084d17a63f286ef0ab2159c3fe865d0efa17a43d153438efa19729a0d3410272047c80a53419f6a04b47e4533f8f421fc299ec5270cc6152299dc1c30d2a087a072c69708da202a070c0e100220392930c46524c14cae995869ea6731a4c3df8808a66f07bc22c80f504254cd622892fea6671e743cb86d8a66310d43a387e0a65f10bc3328683044e4cb6350932b88f64ca6485890d11514c9e0fa821aa6471184347881310121c4421e86710fe61cd498c46398d1e4c8a2a8c293067e0c8a2a5c54b0c721542992c6610d354c8e409932188c2202a98fc60b263b4abc431531b8cf61fca98cc7f10fe61dec37786d8892f08cc02286f7071e092a24ac4970826125298bc0510985207e006881f10394c5639d8530a62301ec9885313867e4a5a988c4a30c361c5c271530f88d62032986c6eb09814c2611a9308a5d7128c975530b8e364bf2984c3c104c14bce40f92f2a60f08d4387825ea60b1ba4393530386be109a980c35707a14bfe217847aa5fb140c97152fb894208cc029802aa5f315842d952f79276215248fc939123d395e72b865ca5eb1be402984c4a5e721540bf48b7920222da978c77b0f814bbe28292ed8e1a4b8a975c6170a061382974c16f084d4b9e01580ab83f202aa958c30505fe109a42fd2b110bd4b9625184dca5c7128c26f52db8e360c7a433c4a325b520b643386a1105a243a0cfc19f10bd4b862c6882b10c94b7e131871525bb1c6440652db8e36137a96cc71904c14b5e11a8262a49f19cc92752d5888a08020cfc94b120506360cf818d00554b4e0c481990055080633c8200a5a305cc21352cf8946138a966d2b50d414b2e251871b09c54aa60f992a8a59310ec24952c78c6236b2962c8b31083249c42052c39ba6204c6c452a783e64a9a469c94b11a54b0645a88579246215a48dc92712354afe3bd87a2a57b19bc2b84887905a221a95dc93b11614ae638d8260a56f246c49388b291d7240c46bc94b11d520ae41588d690e7250443952b5a4b62412959c8eb2563252c49e48f3921a23ca950c1f525414abe41488eea55b23cc4868890a55707cc95052a98cfa4a9e21d8202a54b10e494752518cfa4942950c67f25414a8e0fa81f9021d4a862248202a53f1e4421987dea53b220c49989428aab155432e529b85260c7a397c70b0e491cb639686bd0e5d4a661f6823d21594a5e21c848ea4a70fdc929529588420c9a949c0d504054a4611b8239084d4a3e14982dea51b2cac19d8c96a5172cac6d880ed18654a2622387590fe94a1e13590bca50b01ac04b8011021d4a0e2279262a50349ac23c527f9056213c0a1527da4d611da64cc42f085a326210ec10b043949ee0ba821a910325044404967894a129c32e496592ce259401552798b7a177293bc5bd0c1549d606b823f05c149ce1bf926ea4e30d5c937c293087e109a936c7d307d61e4423b87dd24d7496c45152698882499e0c9847ea4cb2cac1108c32a4c70d541d9526183ea070410d49118dd21c9208ac6f5098d044e0898019022922ae41688aa9037206c48886ba90fb249443e487b929621ea92fc16d005549760fa821ca4b7250449f525980d6043a92bc8a124ab252c42f5253886e123a928c1f301b2493e2228202a49b1a14350524b8d9e1afc224867f08fe08043fa81930f5108060f981950401492636786c703ea086c0e181c10f8111fe0f9820088fb11fc1fd847c8d4b07bc343845304211a8e35286350d45491e39f84250cb9) (ReplayFast.packedGroup 6 0x1cb29f7d15f1ea2451c9f7807904e644aaa13c7750d9e1f029f7d14704e644ac84893f30936015c03a90292166048c0438839113e23149e481b327de45c2a12c6e7281121661b885d7030503a6074800c83671c0c2c4937a81e320bc49c88591072227c46288311276207424d84d70366134c35c80f100194f463678774875718141d593d089bf128c386850d09bd508e11a92b8810745a404193051ea150863748e64898f1284263541fa6f6506607d93c1117d502e33c81fea7fb1c9c9dbc6bf0ee94c16290872c91874ff43e0486d8e164c1236dc45b079e1054247462b83be42422b4c70f09ab14649db43bf92722162041d169010613521ddc4a1009a15a2041c0832831094e398874a8107506c04141b787760efc15d40838db644ac1399147010604648598123205218ac8af917128161c1c24d8231075a18149e488c311822404491886d10ba094c0db82e5040e4e62a0ec783084d18ae385826f227209cc8a38ea7283a507c243848d09024e6c18783010c55507e137913904e6451c75383f9069e0c2ca0f83508c57109c3c1862b0f81507e385926f0e5a1e0c31487c0a83b028475383bb077e0aec1a88487084e0c04088541b8a121cb2a0ccfd5025e42ca9dfc70d094614249df5415860e4c1aa07c6cb0d9a00aa36dc6db260e0c1c8149173824642ca2b4c56b0989156e2b4855b0cb945ae2eb916e8db744e409d90b28c571a4c40544d5a2d21354a07912b22d6505c364826f227209cc8a3916b0e5a1b6c28a91570dc645bc3159172857b0c0415e80a7053918ae246862aa2d745ac370941122ad503e36d93fa8ecf1dfc21343cb878e0f2c21344d5a2d21354373876712571c34393476789aa50548af94170e1e1c248958273228e45c43b383ad2815244e49d89130d7520de382849b2792181446187b5120224aa3b3d3f3046245b48b8870500be503c0438839106e227c48088c510da4dfc3b382528c571f9431587a2a82f1b9c39354158dce504e3858726a7ef08d4130484b8e1a13fc9db47e78fce021a26ad40122be45ac26a9147109644ac9fb87090e1645b4398940ea8231454396540fa2e21c1c118805f09364fcc0438831107224ec44f8913118a503a9fbd3f722d5503e35d87af09ad5036050814b02214fde9f9884b22561c1c02f849b010e20c441c8837105e24ec44f89011272244c40e88c510da21649bf84d70bfe4fdc9fe87c122e24f24a05c1e121214ff63608726a7ef08c41d2825305ca4fdc84883c522e21c9c35f86e90eea45bc8b687790e621aea9fbd3f702d64fb60f390689097017c24d82350e1e4c241309091078645c49e488bb127220bc02f93f3010d13568af805f093609cc142912b227208d4387825f27da4ff418382e522da40a438184d5117622fc49c8927105e212c07d8003010d502639a875ea80f11ac213540587860982a01c499006a12d29f8c7350ee94f6625093f0a6d74f643ad48b18536109a3f3d36b116117e62fc87e70f45500638693ff8946142426f53fda7da0c1c8b6858920514fc602893f0a7f71c3c39353f98e1e4c229fbc1b1001a081c04c80f1022e40a29f9c02d006a00c49f953f588da1a5c40453f3a0d2455c2f984a10dd64fc628a84c6a7df45b43fb9172a7db0c2498353eb82264fa623693e78d2e4c9a9f2c00f003e1bd42f884c6a7c34f847a890b3024640a403a827722550aee16582bb084d4f8e95d88bca7c301bc895827503d2451a9efc7c10e2218e29eec6530add4f6e3ae93d98d9e1e8a9ebc7eb084d4f5603e8866a7a7126403384e90c0a4f469e493cba79606d29e7c6f50be217a208ac4a102294f3624d84d703664f2e9de88c0a7931c1430284d687af1c5c03884e087ab0f5420d83d6a78f018410481b2a78b1e8c1ad8762a787118492953c1924e212a9dfc61709c1136e25184daa77b248c42e43a380ee137a1cfc3a3082a0e7a95cc07d25714eee30a84daa77314449dbc6eb0e4931b69da8d1f086a31b29dac42f085610b463e53b38c92119c40453b1a7624ecc85a827f21bd4ece141828b21594ec67a08f3905023cca3d5c233009609123d3c4530d0e4caa3b1c7ab0d821e9a3b0c7630d7e1d829d7c51d0d614eb63e9866b01624cc43a382b32757251443bc92510ed4ea63c887931b394e9e14882faa74b1be412645eb8bd619729d1c77b0f494e861df83bb084d098e232846904c54e7e23183cea73b1b5c015539b814204429ccc0a102194e5e05080dea72b4a44213878306c14d36208934d127949ee0fa927b0cb9154622e8550a727044414a80a105c14e4621c92d188c2124a10dd2d10435227620888ad11392236499888c840707cc101538f814203729c6c1f903e603729c5c5c50f0d4e26050810ea70f08dc14a802aa70b1f0c782538388ba123a9c0c01d0db14dfe383937aa6fb1c543ba537b893613529bcc49b00d2135a9bbc357084d3ca60958f288c2708d438a86d882eb05d430985cca6eb146439253738e2a01bc12f537185d22bc29b7d36f16121e3c581536f8f221e4c59e536d8bc617a29b5c93b10614da62f1865ca6cf4d2c46c536591764d8e49c882ea6c3006c010810ea6bf0a4c18e535b8bb24a2e4a188e39266238a2f4c4a10a2e011c26342d78db21e0432e42cd8dde1f943ad82cd0ad61d7492882d70bd217c43d186c926b6)) (q (ReplayFast.packedGroup 6 0x214244cc90d1131239e486890a91a32434473489f921a2342412c89f104920e644f883890472404411484592022112467c925119d231e49288c6909f249442748839266220a44bc941112d20864a0882091972504465489b9296226a04fc94b013d22264a5888891f3248c494486b924621aa46ec92711b921a64938868907f24ec41f48199272206235dc9150d75191e47f864691ef23ec323489b91ee191a44cc8fd0c8d225e47c864688232264208483b91361042410c8970821027e41d809e801b2084006481990320032411c82300192096412800ca6131f9437793da80d31c1c034857f26f54bd60f9940aa5d71c4c26d41b380c606ca1d1c4a307454b6611993a482eb129c0ba52b980d24dfa944c1f5267549c62529314a49f1a3499b517189424c5a8b7c45d262545b6250930ca2bf01e4984515780f64baa8a3c1f3249d05e60fb8178853b08dc14e425f846a097a12ec23504b914c625285308d4b089435241fd83e607f20ffc1f303fd08160f98204849b08cc126424b8466092a123c233048d0926119824884b708d412d44c38942130a264c4a10991138625184e086c308e41b045cd894e1732122c233048908660fa8218843f07d410f421783ea085a262c4a10989130625084c0879b01e41e6461b8e2e186a89cc07927f10af611b82bca25701d4a0a50b388ce4ce2848c4a125e922ee33d928889bb018c034901e8757158c26241dd884210741e840e980561b2c12f406589ba457c1d580692256019407481dd1176451a41ac1b900551db60a7809689bb03a4032806d0946142c30b84dc8d6b1ad43b642e380de08d4183825e85bb0b7420b82e280cb20d4074806500de4244033808322bd20d6074806500de0eac041c71b0a164b8a032c835212244ac8a3808300ca0eac07483d726c541a603890298e264b8a7a8c50b00e2219a1ebc50b094618541eb48bb9176020a753d3e326f50eee37883ba8633118c938426180de08d49b9871506260c6413043ab875607940744a7780de501245dc7c722e21c6430c916e84c3098442ec3b9084d20d60f480e88c57053c08743ab81d207a48a3808322be03a41d584e922ae4f3ca1b43ab81d20eac315481d802204421e6c235079a4b621d5d14720d2457c074816b075645c442e912b00de20d440e485d84ea020a41ad15f0e3220d485943ab89360eaa41ac23504c2097c1d28307287240a44608209124621740d8481da28e020c143913884c708d4131821681d3020c7a8828b228e03a402f943322bd03a60418f510516451c0f380831ea209dc89580e900fa1c6c83494291ea2020c145914704ee44ac0749431212250b489c823500fa1c6c12f830720524ae41d290b302d600c41048123036220d404340e981d241a40418f51051650d2074cf510062020c13b912b046a0a2c8a3942d227222ec84883c100f2096c183902922be020c380849b1ea213c407485ff103a135a45dcf510062020c8af8701093613c407485ff09ae22ec49c882f02d6021c9f0808322be1c0424d8f5109e203a42ff84d71182248c42e81b5074a09dc8958235285a44e412d830720524f1c85940e981063d448af84f104ee44ac11a828b228e50b489c80e9078201e40ec825b20d20c1ca1c8031103a40a21e1c23507861c6412e40e981d24242078c23504c2097c1dc92b081d33d44041828b228e4fb40418f5122be09dc895803101d201d481480f114ee45c2078c0831ea209dc8958075205213c430293e101e129de0418f5109e209dc89582350516451ca16913907861c6412e9439103b22ec49c882f1d4d03a67a8816b0062020c8af84f10e02126c13b912b046a0a2c8a3942d227250148b893c90c0a22f445d88c1279a24ec49c8923103a20bc42e8087036a0e94130825b0e2a0c1c8b690290b1229dc0745405846a50129ddc7172775238648285f7928223822f5c5f70bd550ee2eb84b5893212d215ec739057945be1e6916ea8730c1c1849029036645b29f0d3e1010545be04187c90f821dec8b75431846a50c2a1bc7c922dd50ce02e9433046a44aa477c64711de24cc47d543583ce451aa19c05d00b644ac848943187824ae2a17c077259d501638c9404a85b3d441448082a6c71f1c8b844e389461c6c30b84e2908f4d8c423542989ca4b8a9dfc07b277d179e2f3865c8c37128c03d861b09c1246649d8918a83724e44234921924e24829f9c2a90dc2151412953cb8dd64f2a9f7c4e50e4945a634786b0801300240d84083a2d2020c9ecc4e50e594f2e2f993d8a2e71c3c392489592962254208483590ba248c41a48558dd64d4a041d169283645a4982916910aa020a8b5c6c70e4d3f5615d815e9d4f45cc0434855a7de07848af942922563d449f7805710a936d6246834e90ab424424d93f303ce42cc834816b10aa021c137812f22723f546da91710c0a4f241d693ca9b6b04640f3906902d642cc383870b1d4e230c2ff86230c4e18a49e6872b044645ac6da48c38e16230a753cea707ea06dc1a8485583ce41a4848849b106220e449d889f10aa23149e491710e1605ac9f981810e4e45ae37586e922d6455aa14d3ef00ae01e403a9428a8571624a0c81b2a85340a48488f512852457a078c03102d603c404354298e1e4fcc0f390b320d2048c0b5808701e217fc30291710786230a9f7d3ef011a) (q (ReplayFast.packedGroup 6 0x191e22f821684c72b2c131871521f5180e845909309ab0a1c8444471850e42aa118d3c727b609d4843420b801a077c032820b03ca07a4a14933126e650dc030847104121adc26a806f0e1e08c49fb8911074a0e7c301857f22aa419c8b3816b007a0dc42eb81b103064bdc42d460387da303226ac1e903ca50a435b943726e611c410493310082135404481550c8e180c2bf937e8c070e7c35b943726e611c410493310c061c2c39586c10f82119c36d8217184a0fa460646038d6e50dc9b9847104120f5430182192506194432485fd0c65191e48886cb0d9a1c24385916507aa180c10c92830ca2191a35bd14509ce450a323c603042e106c209845f02f20e6401580bf0c8e167c69a83df1acd191e1f78d808c070f9c60e44d5a86e4dcc238820902564cc40f481e509aa0e7c2ea85990afe4554833914522ce0dc42eb8b030c5a2c122eacacf042e0864209864908fe2ada26ac6e909aa4d3c8b244d5a6462b3a238d0af09ce42c2105c1df00ca082c80484d5267a409c0f281e9279e15a48039023205e0e7c80f8371074e15ec81684708af71bac9a744d580e2249ca05436780de025a105c1e5041508c6037870f04c5082ea14800d0082077c03281e9279e0e7c10586eb098e4db4316856904620d9c858905b215a42a485d857f074e0dc4238cd0907aa1c2c26a43678dd608c402084c5094208241b38089017e033c39586cd0e1200ac8b281790836085c5aa4367841204ac99193ec8463422c84b87c50e561c2c84c420ba79e077c032942903d20e7c9b18231262a0824991820a84572c041f58b1a84174fe427693c8813b0d740bc4037929645248938271226900360ef8065001a07940f49293045650a401b8e431c7e3edc8129009200e40348119027013a0606396902a82ff19f40ff409d80ce05ac29f803b286a1c0499b86010c0622bc45988b526962104434885726f602d405c818102fe15ec04e84310baa0d9c323889d08e2082c114403783be00340f28065252608aca148fbd006e3f4c7e0857f0412296c5938a5d1862023c04492e6806f01940ef800d03ca08ac9499429006e12647de8061013600ec29f88250afe419c0b580b5107a210440c88b30d6e12ca412c49900c236bc52c8a5b164e2974047808925ce30c410481ab2162206441288af118a4e9201bd2931f7a01847e89065215e455404d816b006e082424d857f01f2212452c881e9f7b3ef4847908d013600ec29f857f00c602d441e8841269622cc9d246b38d6612ca115d29304564ceca0a9372845750a4a1b80612872139c2bf8fd120ca42bc04d8037041203e4424884d107e21ac05a859f045550e603091551fa642c401d853f0136082405a883d1086506c43580f90b3208aaa1bd08f09ce4232a1ac03b0e024cdc9f184d6a867195c2b853238d2e0862753c03b266e1c04753505780de2502690cfbd2126423c84687010afe018c01d8ea7266d2e2e46e88b292731f1c84c400d808e003449c81e503d24f3c8039023205e0e7c1b88b8b25ea07fc33e84c29273003402384a103be0194a1481e503d24f3c949839f127215fc5938a5b1a46022482b92e718624f1c1048d20a5cf086432892e6a0af415c8458371212d348682d8371217524e61cf8fd3228a419c8b3932312720dc40ff867d1a414a0e3488218a2cb16042bf9164a1f72c9c2c0857f250643eaa16c5fb022950a603892e4a82b01c449352e7842e086420d841d0ca605e497353ed959e1664569400d8e5a077c03293ed00e201bc99e800d26294fb6023809702c64fb4a05d02b03d24f3c81187c9205d4fb60ef806525ca4c540f281e9279e4d8c1cf800d128208c410493ed27f213b4833916722ca0dc42c08c0ca7f345848bc906b0afe0dc460653ed842e0c14232825aa7c308d402384a10bd2130c35e825f27ee0c1417f83d306ba00ac9e6c52f01553f5e752865c8463424c276908e801b07a49b181e5279a126c276806321263f5c896906b074e05ac104809b006e08c40d893bd0019301e1f383ed180d4f6e849820921694f368b09363279e4f263e49166a10f421c10490a8a78f422c10490aca75b14fc25953a589661acc9bd537fa25245141369136a6e7409c2739024a6274c4c8a25293a52640340908fc0a6634cc48b084f322a94d8e8a484ed22894cf681584ed204d4cee81584f320494ce63738724a66f14fc9a3533189da139c8ac53238a6614fc2a0915522c64c5e37884c4a62b42d427690b0a62744dc143916092730f6c1cf90671272459a986c0bb00554b7e348925c845b026c01b80b5045a21ac421529f8ce607fa941d02d25054a4e09581371f6d40b62bf857d20594a0e813916502561604593494b929644ec136912c929709d4143912492830c2449dc71504bd24e61b88b8a926705fc42b800c92531c6c27049278e1a1382492c06b25c51e9e11287a684c707d4131483780ce20da491c43527590b3639a82cc922b08d496f43ab89420eaa3b6c0750ed9243624d93c892171f4c9984901a64618e247fc595267908360f7820c842707bc10948fd8cfa4a4a3f1c7d30fc512c624c84b0896f126425b48fb87ba4a0a10ac1ef042908460f78210841f07bc10744d78936135a10ec469043922b63e9929e8fbf1f4c3ef44d38936134a3f0c7d30fc1224e456889290df22b44374851915a) (ReplayFast.packedGroup 6 0x409691f912b20a601f49148589045e3ebc89c90a50e1e0b948339235024e13bc0d988bf27824092833c51b0e51416e1178faf20d647cc82d91af04ee09bc833506b845e3ebc142828b20cf473c91d82c70451416e1178faf1e32416c8e782892476419637693faa0b70b4416382490f561af435f837f01e24ac400c825d053a0ef4213502b836624869b2808685a30e2c168422f845e2482813c045012d08be982923b045e0a1c8e7502588e24462811c6af0b6d402647188f6a00f1bdc1254fdb8d7a0922435c43f251d210e0de8178907b0114037893284531bb412440f78412026c152803900c202cc41e8843283621ac07b833104510026030941b077e002407b4c1da5de48d2168c2d1048924ee91a92170dd60eaa49cc53f166124ce38786ed10334fdc12f824b063209222b4c439091e107416f422f9272414c60e84e5127646bc037856902b6025c0209001013601148c0822f1f9e485c24c802d03ca41e40f481df23e642941b6806102d624ca2b4cc1d09ca24ec8d7806f1272414c91a8569012e011c02081df242e15cc8009119214a206429f812104122b322b4c93b235e415c91f893920a6160460e806f03ca41e408c8155223240042b4921709e6139c71f923b245220f498393bf28360b9423890a48ad33074272893b235e01bc49c856903be48ec0f484ed27c248a431189289f9f011c28980969ea31be41244c1d9f9e30740ef90a4983b24e4829893b235e415c91f8f51245206cc46093bd03ca41e40b58c1c9f9f07a41f391f2983b018c60e81b09ea324ec7a891ae9a430b1c1244c1d8412446249dc93b0a4248ec0f4827523e524ee49d892094b30114122493b8e5a09d491d49399242053c0358f19127646040228939247609d48d782e3060e1af412d824904960d5c16282b9084e119408949398a4224e249dc28104ce48ec89591ae927301ac0a78097008a460449c923b225646bc133892092730a04490c1e923e521a60c984410cfa11fa2f7c30f2819179e44583b28af3205c241880c8ae715cc3268578874f0c6c38a92d680cf0c6c49d400d8bde179a001c00d000621a481384e503be402403385210a2e07a40f2902b204a408c803870102d600f41d38065205a4dec1f692f3117921361fa848e8e730b0c39c901e904b14cc3ad44d5807614fc26a476f8d3e1c1644b890489ab169c46d88d925764d2c9d243c780c606cc1769418859b0d5c1cc40fd85361b62001c1e9000501a610486051881000e60e806300ca15fc034800d00061484856806f09ca42d438087c726f642f485f88bf0e321fdc49090b90ede0b9412f4003801a148400140998dd24fea001c06502563074031857f00d201bc0018099229244ec166917b0e320f3412f93f721264f6c17283a501fa21349de81b102d6079483542cd801a145c8ac806502563074031857f09ca1c143e2937b22f245f445f88dd078e0b348ba853d0b4d0f1e0328c1d0afe018c00684e50e0a4dec45f8921078e45da04cc003001a01a40378c1d0a2e019409580630afe1394380937b117e237426a8099050e169c8a8914322a614f43e1914b229e0b3441244d58afe018c380937b117e4f040958719079a097c17280fd08e213549e348258afe018c380937b117e248404c8287229a0f1e176876e813344d43e3913e800700340348c1d0a2e0194095857f09ca000c04a81df03ca4f6c2ea40038256018c2bf84cb00de1c049bd88bd117e4aec9e088250e320f3412f93f705ca118c1e380fb01fa11c404c80031f9e348473393470082055415d8a58904b04ac031857f104a05540ef81e50baa082449c93c6904b1c049bd88bd257620943e3915d0db63f6a818d3e3036517ee2fd84c8a01b1b1c3ad4c1d801a3074806886903d21c7c1949312a0431cf480fc0a3053911c60308470983b00340328c1d0256142c858500d8a1614848b04c1d801a01a40378065012a21a489b90b11282077c0f29165183a423a7e9c53511353f4622f84929f9f42bc104908c9f7b1c249f84b8b97161b6a721c6e1013600ec15480b7258a12ca565c6e71cc911c610480fc80d301a480f800d0a4211c48154a5b8cfa1ada1d3c7c7074d11c60f48470874f296c8184069801a1484006806503be01a472142318a7a4d1a034c57f012a01a4854908703ca04ac2ea4069812a018c2bf84e500d223049de81e503d208c484993db20d645240b583a7036108c6118812b159508c611885d49c870034721800d0a1607a48b0827522893ede9a38ea79716169a721c50b225138fe01e812b013636be29f80b49a6b119c2134d09891a0d42618c4170405307610485d4964f1c4c9674acb84ea42b20d5c1ab103d296e3fb903294b314cc06f494b88da249e34b925c90d3142c006485ba6ce169a412d1491f9e3a9c8a146db80764cda301c6e3096911c613a902284c7104c1ec420b808e1bac262418188d2085a006c00d03d2082c13181550302408c143902084c7082c006804106ce407c0f4902304ea0602105d429041600340ef872d03d2010403282630afe1b6c037836702aa180c40c8471278e30c2238c81918624f6c10484709033085c232846904b51b6e03281e904c61b6c0aa80368db701942bf8b27025642b485a827521511ade21d847e84c7423c8b090b1228a04ac1048275225201bc13181552625)))) (q (q (ReplayFast.packedGroup 6 0x10e4408849328174aac33f82cf0fe54fe60c9839ca67710e419f933aa7db033495553e38f261f329f0c25107614f7e06681fca7b7066c1ce53d980ea00aa1c0c1f3246a19cc23f843908c21a3c40982bb101212443c1816f070206dc1b053d188724d9a447c87d111d4f264a393c791ce1a6a9dfc0d105bd4ef633488aca7731a4493053ada7560aba9d2c43d267948a62349228a6ff1c5c26d4901920210e41a29366a6e71a340d784cd25c208529b6d25b11594d9e2308813092524064098900a6cb19a43c787dea6c74f7c38893d0a6a71d1c5f04901920210dc1fb8f2b88c21242480c5ab1e5619c440a843d0fe21fcc377875f0da21b4c480534791c6176299ec3432677117424953378bca1972306c4cd0c194c5633986b69e574cdc2d58f2b178d48a608392de9e574cdc7958b9317464cdc914931517c14cde40984610ce610ec101815909254c563a3866b08620d541f087910fc6250c441823d06ed48a62d6872d0b5a3cac230922910264c52998c82912854c5663d8cbb0f2232a464b89fb0c721a3c40487110c4e4eec65992f1099a4892989c72318654bde44f8946a5e71bdc12352ef928620a43e852e78a62197296bc945119e1532962c0cd0405497e37787a50d9e1d6a795cf2b1026490e1fa8494a47f013c1224f2b88b6054c0ac92df1e5648d45ae4f2b90263caa914c723192d3cae1a1815b02a648fc914904f1e560a2c1fa903ea47f16b4396523b8dda091a91ac673254d48a68e7843b179e03d45c152178ce6080a8f9c07b25c9473e22d83f5092146be0228248a30301240d281f303f619728bdc07324bd45e60b78360874f01d41d3517785f621f441d51678d1e20228b2c0772051458631492cea2bb1bb49a946038bae180a033c07500cd21c644a88710565455636493d0845f012c1244009801208bc91d50b18df242c27d7d2ad0c1508be26991af045e09dc7d7400989a646bc1178faf001209a48c04009a2b2002284bc04f212d134e8aa923b045e3ebc26991cf0012456413d9180a2b31bb4732477f8efe0d828aac22f1f5e134c14491cea2a31be40298818a29b097c18c93f6872f013c37b839704954516967862925c5450e4768606a27f013426151378df2014c2645129814a49c288cc2b920d71cf414e44d380120c2438a93b700120c2438a825f001e09741178faf1e32134c91d828b050647cc8c083bd077241aa269ce65001106ae9bd84d301f21ae40d550fb8d9e1afc3d4430b860e0c2a85cc38f049542c602984c6a15f13f484850a58be645c284cc05128590eae02683aa836b06d42ff92cea12f1bb4847c38d0495422637284b28a0b1c3428250798dca4eb2829c6ed0e4d40ae2888728a00314b439f44ff86ae0f4a185c15306950b2e38684ff1221002691f822f1f5e3c64004800f005a0c2c91d93d920564004026804b0092485c8c0907904d209ec13f86e5235e473c8f9870f225603c48298487059601648449235024e021c238883124524aec25a85d724861424488508982b20d42815c30b2476003c1178faf280248a449d8847246924ee28d872c8a0b14141d1430b805a003c008822f1f5e09dc1448283235e473c8c08053009e012c90b9079200213dc1859229045e3ebc423893b246a414c183815302210c2e36f822f1f5e13dc14191810512473c14591f304ee46bc78c90890e36414c078805902360b141c58087048e20c437b92bb2876490a004d23f045e3ebc78c800920020c2c815918127b248ec13b828b051213c48d791f3239e423c91450938e1a1ca2815c22f1f5e13941418269247646bc387902b245201f4976502b845e3ebc27784eb246a4ee490b4c1da11a03c435e824b04920dfc15c92b1084e0ef412d430b845e3ebc0178f19061648a4815905300b2046c0438831105e20fca0d8c1d247609dc1458289050646bc8f991cf2302423e03e871b01e24236162838b048930761178faf0236026c02c908d230209a48d7807d260e0b9407d858118394236386822f1f5e00bc3768249053e02dc299908d242e14fc91a85050e51423627f84c4a05708bc7d79089247640ac8e7912b235e09a48c0908b8dda24aa844c077045e3ebc13b8289235e473c18390878e36097a185c22f1f5e3c6442392351276414c185923b04ee0a2c1448283235e47cc8e7918100ea0c1c12d825f07720ef435e906b849609241c5905b8572109a185c22f1f5e3c6481591cf02a644ac8d7826904e646048f986ed0496092416282b906fe109c1858481069d40ae1178faf1e3209bc13d91af230201d4499493b805e046c23848478e06017c017857d026624849bd4009a47e08bc7d78f1920b64604141826904f609fc019923b235e473c8f9912b0e1e414c00482cb01e201f4914884708e2048c88c4847845e3ebc27284ef09d624ea238c059205500261178faf20b6460413491af04f6473c141923b2256414c02c827f23e644e48528033247e002437592172232048c104906b05ca0c1410b908702b248d42c084f508e2211c0435087845e3ebc13f91f304f6473c560823d158a40961fb8350801308bc7d7912b20a6016489c90a50e1e48fc88c8123041241ac172902527ee0e94004882f27de021a835c22f1f5e44ac82981230e1e4c1c12e807d2452414c1178faf00b241ac0ac923509de40aa835c3f5068d) (q (ReplayFast.packedGroup 6 0x27ec015550588a611e24f7c1f703f227bc4f8802aaa07540c2a0853d1c59540e71885451dd927ce0fa89f313e226d407a8e4b0a8a3872a80d3570a3253fea7f826504f63812a7fce9d04de380a9abd35704fa09c474e54fd82a24a8a394c1f703f238d4394802b04663aac1528419084a0b7c4fc47298832109416f87291d8253f41328eaaa9fb1b0c12454fb82a20432394c65b03ee193c0fc823500561284361857729f638d439482491d551ca62508ef10d861c5415289f10a7e3c0413e8f0904f61ca428f8e12a9f753ec15389faa9f71b0ca7d82a913f553ee1248e2493c307dc0fc89e113be00aaa7cc2a71c494cfe33b8443267d454638d807d22a14f2611393c8a9ef0e3c12354f5911a2292a79c73b0cb90746955804923e907360e681d1005553c6331947ca9df1e643cf86d8a9db119434a81d3264d53ae36486bd0f5153a623281c1042d539e34a81c3043153962c688f1905623c2a71c69503864c9aa6cc22301da167410994d7833e1a8aa5cc6a302862146428890ea9530ce40428146a9131bd484c84c701aa08121ffc213056f067c34f42b1856e0ffc158544195664f261118b4ea40f481c7cf84eb24354b1e27a84f31f554a369068f9109f2484a84ec4490fe121d633592d7291503ce43a8c3301e64272932c67f291147d633f94d6a3b74f141cc509da88235f2837c193073d2ca6216832d16513f9e7aa917504ee44ba192c67f29b10c86192841d064132660ca92f4992f1104a54490b8cc64f244854b2985220aca079c87501e635f21c0c5bd113503ce5de80f31fce536c64b40f3965230cc6d8926507021abc0794c9787023264a6f8c969fcf537c7f3503f8f7e52e2682c3eb07ca3412079d4df01e63f9e1f58d2481e719cca6f85ab0c5a08840798fe7258d03ce0638157029a130c7c1903f23b608240798035213a021c0ed883129ae41bc95d87630c0647da7f3d2ab253e3f9c3b0917123ea15148ed4b2998660884a6f8afd0d1e10ac619822107d6114c932887507024a34357847723722294316834d10522ca423593e30f5a20229f1c3eb27c5538623387c0a8f711ac4055331a66251ea932d265177a537e3399268a9b3064ca6b5265a9b24992a6ec0cf2555536e338868f101e1ac2a6cc67103ce2ef4a6bc44908fd535622492ab0aca4c6a932c8751afa0f6c1c093b5177a325e6de8381192e30cc2299265066e11da932cd251146496c9b286730f22522c9328db71b5a0654a69c0cf03fd53463c88747291649b449e8943112a220c15054cf88c2204ca5f544986aa5122a4cc88910fd21d65de83811866530443a4cdd90f60bd243acc9729322ef46dd8223087608041948b2b1b6e52441a18dad19ba0a44a678dbd0cfe4aac23f80ad02f6064c6928431047a1e4ca5788750559533e1008db7086a1d1c9b2894510ee0abc159823d015a52a46925499a93210ec5de5499a98e526464b54cd8e320972a65c0ad03f9532633288aca9332134230848f24a636ec6ad8dbd07b6349421a86652931531e21e84611022124aa62c291065e248aa0ac813087a19c43f89415087a20548e754c3887a1fcaa60c673087611fc230881303ce1242a5fc43707ee1242a5ec07504b552ee30d892907a151bea378942a97307241e954b788c252d64088490a96720443f854b18d264c82a57c431047a0fb41be54ad88ba0d0c24754ab886a2efaa54c19303f9529e3798248a91b1174a464871852221c2a52c1710f031e042e654a3a7561f82a50c78322f1527e4809169902645a2a4ec0f5289150e603c825a90fb16bc91b483b8de6091a208c45703de104441d888d10fa50e2a4dc25105e952661aa823d0f2222b494ed29d06ed15362a686410d35525e2068376a92b0d541f08376a9271bdc37987f4a923033c954548f887a204499e548d8686494aa45c7470cd61f8aa44c4490fe5521e335890aa90b11241005473885a51cc4518477080e1014159837910eb220c43a547390e62204a3942a1881a0a841bb5483880a0ddaa40c477080a0de2a3fc17b0bb551f6293854ca8f71e3c3e654798fe651de37787a928eb1b3c3af5473856610341bc5471910e24daa37c8e30bb951b612a939ea8d7208c35d5469811e059a426c45b1099519e2d592e6a8cb24b43e74381870230caa31c445019a07f40c28191258a1934044802b270e50dc0a780aaa87f19c4223868f101e119c3f9880910161d3ca1f40bd819202f401554619136238c29ac5350bb1517e29785750ae2517637884c6a8b722243d988faa8b349f43ef5457910e23a2a2ac3550f2a5062a29c831010d514623b944fa4d61f82a26c80f0fe1512e339914708fe01240608185005550662199418a893115c34581af0f6608541d99447911a218aa22c71504b9510e03a832287030e04a218d7ca077044c81d5443a4ca0e046be9441177a4d9e2229366a88308946dd543f8e224c622e3c5c702f150f6134918ea87722ac49b53678ce64b121c0c43907020d142309367091e124c92983f51022356c6dd943b177a50de0669436a8770a3c692845706aa36f40f787d30cca10cc44a893d115950e61d7820905e950de0fe82df05b20644a16543585b250b6379824aa82b189c31c84610d1e202438892f0870350545de843907024d9aa0cc3791106250c3ef54159b76088c595540d88c2) (ReplayFast.packedGroup 6 0x1c2438790671daa3acc18f8e470afa0bcc670472ba60a381c3948ecb016a24ec76784f51c5214fc0998fdf0dce2c940b0872b20cf109420f81f903ea1c24387831f022d3a1e37390669c8714843924729816a1b9c02980471d3e1ca470348b981e639ea394c26911723aca05ac729055202d47658053008e3a7c703828304d23b4475989258dd622e628a9172816b0aa47148ed30e52106421282df0cb6193c25486e10a8a15dc49282ab1d3e013c72e84a903e6193c32c80b5048e1bdc76b85fd0bae2f0a05ac0451c0e090c05a84f709d63b444958ecc816b0114703802d096622cc45c8841107202d40978e7a816b021c00380b49c3f1bdca7b49258c9e196c2548577055238a476985450832109416f89ec85531ca420c842505be196c32782a91c6a387c2bb8ef11c86384c02294f9124a3a1c04894fb0a3a3c02a7dc1390a7e2b82743cefb1d0e3954a7e8f010a7e139c64a4e8783e6047c74352dd83ea491a492c2a90832109416f87291c3e3bc47218e13008a53e4327865b0aee38d449292dd1caa047c81480910a0e2b8429f8f00a5bb07e40fa91650122043a492c2a90e52390c70980451d56109420f826504fa3b04784870f04be14344928322a48f03cc7474e438552390c829c2891e11390e13d8eab0dda09bc9fd8ec09c3f014c0238eab0a2309ec70942cb8136047c05b42a98a22106421282df0e520b2c70f82a90cb6193c72184a90a8a15dc4f64e438832109416f8729059614447218e1f055207cc6308e01026a2aac11d815d2a1a0c6ca7f4e439c3e0aa40f980471c863a0409a8e87811e2aaa721c64f0cb6011c2bb82a91c8538e674384e91d19387e6fd8047008a010ca7c8e2504fa38cc3848e1f0a42244270fce1f1c4a38b420c864f0846196471c83a10bfa53ea288c51105960a2471987091c6609ec8298e2493e7543418d826f1c4d144616587290a2227cc92392dd0512394ca86831b2a2b09bc75f52dd85124b7477780532a0709ec75452dd826213ac48b5247a2b20a2477c51598e264bf2721c545194127ce28889f30a820a2477f49f38cb6193c2ba81310552020420c842505be059c570451184f6144404094ff22b20b2a288c2cb0e1204c415490530a21245e2a28e428a23019c040893b0832109416f865b0c9e15d40b080650a822b82282c4230cb25014a8b42cb8e52005400b8419084a0b7c32d8655083e193c2118659248e27cc18f951504f60a24142851105963ab478585051dcd144621186591c4a38cc71585058dda1c3ca0295188597193c32d87290caa19649238425083e27cc18f951504f60a2414282cb0aee0c8c0168015002e106416f82a90a22245c96e85452a06141477452dd855227b60f98b68922f07cc96e8eee8a23144477786e127e61514275881b923a22dc25945118e06126c15487310e1e14447508edd0dda1b849f985450db2245c4f687771035144638784230cb244e4a0285110dda546636c9517a9ee1e1a288c6550996196430e8ea31cce3abc2a28605193d0b2e00a8017084619640298e251d523a8438786eb280a1b643c38911059613942888ea5108e0192a8ac425083e27cc18f864f0caa196c32c92470e52005400b84232a2a545c2548c6104fa09e47088e090e1e1baca0286d90f0e14544885517aa2a37ec1548419084a0b7c32d81f30c9e15dc96e8e0aaa2b106421282df0e52107c4f983230cb6193c02380450aee53e4a8a81512a063282a8ac1f903ea109420f89f3021e0c8aa7dc5d706e631d296ec54516d131866308053008e380a630ce0b008a3a8a4f9c9f318c24b74a7d55138d0e0ffaa85cea309d63a92a7dce0329fe0a2412f870f1d514b7663089f329fe09ec13e825f0e1e3842630c9f318c2389413e82651c664c1c713502b83f207d4a7d4c618c9e196c39480470aee106421282df13e64b74a7c80472a163a8c2a28c6105d640ac74e550b808e09f4132950b0a8a3bbc9838eb8aa173184199808f15c14b76756827d04ca4b72a83c1171cad4b7676193071e1527ce327865b03f207dc97d85770e52011420c842505be27cc6fd826f1c4e097c38782891c6527ce0fc81f5055227cc2a28c612056045ca88502b8caa107c96e825e93e7382c1378eb904be1c3c1448eee93c318541e947298832109416f95090e52106421282df03ee107c0fc902b2a1653e44f0831f046a541a4f0d4f903ee07e44f089f31e260bac76080e9846a03a24f9c9e103f207d408b81f703f2544411a802b094227caa7cd51329f238d2a85d02b0e52106421282df0cb607dc20f864f03f215dc250802b046a0c7ca86951113c2544ca858e34aa270a941548eaaaa23544417682e91d85544632d86550c9e196472282eb1cad54360fc81f5022d40ae3948419084a0b7c32d81f7083e193c0fc81f51da638a476a8e9f2a220aac2bb84a1005608d418f8eb313c20bcc08b8e468e53106421282df0cb607dc32781f90e523b4c714950d1d3e54442ba8577094200ac11a8eb30d9a1b14135902b1da1544674f82ab03ee07e44f785410a8a3b3c76584a1005608d43628eb3098a144ca87c2691c0d543620c842505be5422a85ce271c3a389417482a713c154260fb81f92a151ca63948419084a0b7c0fb81f92a120a9c1548e252a17092411986c30055542620c842505be07dc0fc89f92a0f))) (q (ReplayFast.packedGroup 6 0x38542be8703078e2edc6fe88db11b2045c95d891f05ca1ad42594ca78e5214146fd81b51c1a01841d184e3016a109420c86550cb208ec15282d904f253fc7049139280a37fc30e8e190c0a2b2c653857d1c29141639481b50cb607dc32a864f0cb207e428284ef09ea3ba497d89f384f63f5a282c729074602d403081b509c61b9c282826f27f6389a490c57d1c6d1ace2bf89f31c391416394827b005e1ca41d1854300c206d4271865b0caa193c32c86b31fae017c14289210a091ace39483a3016a01840da84e30dce1acc13793fb1d751ace1d1802f0e52150c02f89210d654ae677992b91c951ace1d187290a8601840da84e30d6602d295cc0671d711ace02f81f903ee4bec01792fd1d5e500495c937b0d663ae2a00c57d0afe2b2c32d84250caa107c327865903f207d418f9506a5fb017c3f34eaf8dce4fea5dbc57d0b4d141632d86550c9e19647eb8ea100be53fc89c94051cce243475744e39c66384477f8ef909c613bc32d81f703e6193c0fc827b1d524bec2b88523176d138e0fb81f90a7e503c77741b580c21ca4a008e112a2a1ca403083a328023bfc708854303f207dc2518505046a00ac016871b1dde13d413d8ea9009e39842718e71036a0e94a1141b580b605ac043882f077e06d2282d4010a092a5675e8eb91d3a14fc1528c948a0b018497e43a38e52018449d8e11152a1094282841f0a060e8c191826f210e3afa54ac061127638443948e330a0a10940fb841f03f23be4a86831f281e3c2c77c87031c2204c40178eef09d62a52a8cd40510192a5602f81f703ea0a1454a8ee31e1e021c417934b09ae24342ff8e7107820752a8bc2851dc55436030893b1c2214147858e330e52545c77784eb078e543472955178e5254560fb81f9281f4beca8145878a1e161a97ece112a2a1ca296dc70b1019456676f84eb1db93c4618f950c9d0f00bc01a8e2c9c2f2bd459088c1865a2ba2282c8c10a0937de019802f1c491ed6373934e8a0b02d43da80610e52141470848b989ca13ac8148ef88a0b1cd4137827b050a3afc7548ee3046a1c5437995090a0a005c36c47b5816a0184394842508320b6437987b5117223047198df70e2a54526fbd1591df2017c098802f1bee3c3c13782851d7e3b8c8af8ecb1ce137de3fb8f10952b09bc1428ebf280a3b8a460c709281d22e603080b51c221c2474347b583f207dc97d84e520521ddc9a78e108eef13943bb84eb269e3be23bbc4e5269e3bba030c0b5084a07dc20c81f900c2230445c87b525f60b643bb47b589ca40a449c84f709e21ed249cce0d09d2382a45cc0610e5207dc0fc88f925f622e476c48f991f213dc27c8eec91f3383c2798e0a91831ca414488c11db21ca2460c06109ca1ca421281f7083e07e497d88b91c1613a470683a3064609c48438e0491730a2439443a3884a107c0fc81f5022e4b6c1d140618e520a2403047b5a2b23ba23bbc6f111711bfe0798e928b0f17c426045838c4613822a1c13f026238c2030c0610e524bf47058dfb0cb6193c2a18e0f0ae214fc09c81671661150e0fa850301e63802030ce1b25fa382c0308e151c1a1bfc3948dfb078e37f46fb81ed03e607d42c3857d0b064a8c70786af1c0203cc2d487770a862f7c34d89030c5218bc44d8bdb0b7a2f523bbc1f3178d1bfe3948dfb00c24bf470580b50cb6193c37f8e0f0ae214fc6e046ff84e2381437f82871c111bfe3578655280a38642bc87e50f86385a1e3c09b023e16241e34061a5fa1ca405a86550cb21cd413e8271050e380c7028e0904661bcc38a93f700ce50148af83a51bfa38646ff86ff00c224e48ac8e0d0c3a181448688c111f21ed43bb8a950db124e66fd8dfd023e382c32d864f1c1e15c40b08938a73b018ca0f52fd8e5207dc0fc92fb1db309f470148b98ac2502226bc05f09ad219e39a86128e531ca47688e291172219c7668ed91c0e011474f828127393b66016828b09e209dc02f8ec91d66501476c81e11cf639ac0978ecb92422432433c8b9005a1ca47688e2910ce3b2c703486791721ca476880450a163a7c13588671d653b2e0fb81f905060a2c13b8e9f1d923acc97d8ed70e363b2c27b92fd1d9e1b6c09987e6a8631b1c3af539d83d23b2276dc23f05b13b5e02f805d00b63b3475994311cd522e60fb81f92a3a00ac36181f903ee547401584a31d9a545c3948ed1016a548476584e91172381c32786591dae0a2c1418edb1d923a7c85c85fc9db70a2c1418ec9211e3a7a76bd5170e523b4405a95211d9607e40fb951d0056128c76684e91172381c9ce8edb1dae0a2c13b8ec91d665014a8c551d8e52547476848b983ea147445c4edb8f461f9476d539d83ee07e436a939caa431bc4287951f8ac21312a8bc7291da207dc0fc95170056547611982352a373a7c1358eb2aa331f0c76c55179d9e38a432d81f30c9e12847658571131714fc4cd47299c52196c0fb864f03f21ca44c5802b0942128c7658ecd2a2e3b3c2b8853f09ce295c2908e070266059c4b655178e522c94a07ce870169262e3948b25016a3a1c20c842504660b643698729016a1b9c32d864f131645ce2b8875e931708cc74f841903e6108c9e585151cba131c2f88ed707420dcc4c54b2583ee07e4a07472b85e63aca394c7291d9638a405a8425083e24ec7678fdf0a7e1cac2848ecd282e) (q (ReplayFast.packedGroup 6 0x9f41438b2503ea25b4079898b0496277c2748eb912423b724efcebb12423b7a4c5c27d13de13a4752496d964a39d473c8e7d049624861f993f691bb38e474048d98da21b0c2d4875e81ef018446c88db01ed23662718729092f08cc11a935681ef138c719808300c21ca424b94fd1ca63a3407b81f703e607e402289af005503de08f93571d521c5413c80f71dc6457c738450583e62af224bc4e300c21ca405a849711b2138c7858729084a107c1918e5305da141246cc08329fa0182282c4e31e1638cc04180610e52109420c902b210e097c7298ef9164a162402282d91d520a9463144979e163bbc21281f7083e193c32c81f91d7e0c7c175935704da1bcc022824b1dc600ac24b838d1e1a17f473085d71411138e0418061036b147c3964083816a020c27181b515963bfa0dac061036a138c3948505050e3b84a028497270a3c1a282c4e311b21ca2271c061036a08d446d85051316138c2d3c4ed09e63ba2271c98b0a0a06d4041871504be0b9439484e302721d94030823511b6093c2d38ee925721c04031809b0afe507a2d3c1f903ee06d411a85a700561ca4041806709c604e432d864f00c2236c2b8853f02c625b22d3c98b0e52141405a81b500c208d446d80831596019c2718139008a248429f86db116623742d3827d1c8215fc752498b8e52141405a81b500c208d446d80831596019c27181f703f2128c01580450086248436d88b3108209f47208e5b1c7e39d2490c04513dd141605a81b50cb6193c030823511b615c40418acb00ce1ca42718139084a07dc20c81f91dde14fc28284a30056011416c8ea9054a27b2282ce5311b63bbc0fb81f91df2139c2bf8a671b562cb4048802a89c7020c05a84e3159638ca271c729036a020c0338e1d025a018411a81f703f2138c022802b094638bc2bf816312e1138e13e8e248107138c03081b5046a1ca40fb81f901063bfc28284a30056011446cc27d00c9141627180831dfe3c0c03081b5046a236c7768e310e5207e40fa8ef709d20f1c728810f0a863a2a041c061036a08d446d81f703e607e404180450056128c28289210a7e23644d04921894607cc49089a08a0b196c327857103e6266a041c72900c206d427180830cb6193c11a88db0ae202d4212841905b214144c5871b13be27bca7d809125c5262e32d864f0ae2262c64d89ef0a7e277a4f7ceef04fa3a8a4c5c8d9124214fca7d8091192a139c2798ef892433ba42be8ef28a0b07dc0fc802b0d861b443af4083853e1374041892089bb0114a844083846a236c282808309e638cc1528ea8810708d44c5808309b9262e46d85051316277e712827d1c65262e09c82a50a7e3aa47568b8b176d248671882a500c914162828e2c8d6b1c3c99c44e3836a1c3ca0b80b4800f15f429f8006836b24840da44dd8cb6195432786591c5e0a947eb41b5884a138c39480b5083e0c740da95111f7a4d5a0dac41f084a0c740f989890e5206d4271806111b6137427293570cb61954327865925da1ad246dc1f703f21284023802a89bb1ca426e8425036a106427182d900c2196c32a864f0cb215c49ab88db0a1a1ad635a8eba91b74d5c32d86550c9e19649768a950d6b09947eb44dd89c6236c39441b589c61ca446d841f084a248418e865b0d6a106427182d9036a0184394864f13be28042b8898b0a7e27bc26e82a5192a0244a7d44dd82723a7426e8e410e0e15fc04d82e9283d27be0fb81f9005627bc5018a629403107c212831d13be07dc0fc8047164a00ac3698a010eea5442501c2a50afe3902500d5011401277e0fb81f909ce262c0238b2500561b4c3ba951113be2814152902c93173a8c7258eb9054a15fc1748c629243138c394892113164d5a4f9c4e71ddd262e05a8419084a138c16c80610dce419ca1293751fbd2486212841f1e21236e71382651c491ad620c842509c60b6405a865b0c9e128436186d122e514161528ea289c706d40308729016a196c21281f7083e193c0fc823325f601142b88b250056138c282831d0d6a236c9f8951091b7280c503853f0afe392a35ace271c3a1ace2bf82e9140d14160da81f903ee4bec32d864f0ae208cc03080450056138c39480b503ea141471684e7254638842a1c09501e514160fc81f7046601140158b2525f61bcc2828eb904e2390c7774505827214fc273896d012a295a271c4a303e638bc4c58ee8874708cc022802a836b3af4030872903ee07cc327865903f209c4132826d1dfe0194770823325f6011484b849700563bb472f8f050bfa175c4d140618746141470780b50e5201840da84e30dce09bc9fd8ebc8a0b1ad4282872900c20e8c0da84e3016a150c46d89210a7e38bc35988d892433ba42be857f1de6392c39a87090eea0c6c1378eb891b7141435a85430e520e8c2998061036a138c05a865b084a07dc20c86550c9e19640fc92fb05b250944f9857d04f63ab246cc9211c5d1c0e0fb81f91bee4bec74345438e520e8c35a8543016a1ca403083a3036a138c3738b3502c2419c39346b58a0a14cc3948061074606d427180b5084a07dc20c81f91bf6383429f8e0b25f60b647019425054a38542be8ca88a0b02d43948061074606d427181f703f214146fd8ca71c064bec7058acb0d69001e273803b0b4e135446d8007107e02da35ace0d09ce00ec09c81f903ea) (ReplayFast.packedGroup 6 0xbae0458eab00b238d42c8842508320ca416d80b90292144205cc65b03e6193c0fc80e101b601342b7408b80b238d42c8865b03ee07cc32781f9009602e4760808b25f615bc9c680e3058e3b4c17581490c550bae02c8e3503f2012c0f985910c9e196c0fb808b25f615bc07182c71da608cc01584a31df602e47608425083e395418e86b28117016471a804b05d61be40458e73108e3484769408b87463bec28480b91d82016471a8425083e069c5968e5500fe15fc6d58ed3063a04b404593709b57012c0f981f9058e055406d4b2d80b238d402581f303f22cb4769814b058e036a596c06b1c2602e41378ec085d7016471a804b0b22196c0f9864f03f215bc07182c71da6211c1758e72908f02e4760806d0c5709bc70942eb80b238d40fc804b03e61644327865b0ade038c1638ed3271a046477883a31df6015c28480b91d8207d40d3808b1caa05247098e8f05d603cc29186ed0c56092a045c425083e039c2bf82e900fe0c740458cda874701c470980b91d82016471a859107460b1c1378ed28a13142470984ef09f23bec8458f088a13142427280591c6a012c20c842300e23bec27684e71e123bc437693cb27ca092c0f4839c8a13016471a804b046607dc0fc92fb0056128c77884e71df502e602c8e350b2202e403a806f07460b1c76985090e1e457402c8e350b220e8c163865b0096193c2b78165271918ae01a9097071e398c78b87e70c0514268298e128747012c32d81f30c9e07e40718f510add02e605c81f903ee08cc02c8e35009600ac2518efb1caa15fc0f989a08173016471a81f9009607cc0fb82330056128c77d80671e2615f44d04059815a016472a862b01722cb476040b98746384c02e824f0a12016472a82731c5e3b9437680b900ee3bec4238e508173142484b8e630dda0e8c709802f026607dc0fc92fb1de214fc0438831257620fc30180b91e2e0a7ca7b45098746384c755850917830a0c7844b2d80ea02d44b4c3071c4914262848eaa8c570e8c72d8e128a130e8c70980591caa09ec769912b09a709a476043a380b2395405681f903ea01ac31580b482c307dc0fc83a280b3164432d864f015a15d40fb81f90242016470981611d82134c2c0857f1e263bec251871300e214249718ef10a1a14fc7848b2d0056392c4b44b2d808a38c2284c071008e236c28086c50989134e02c8e130242164432d864f015a15d40f984d300e23bec2848ef1156e01c477d81f501163a3c079820b09da3c22284c53f09ce2cb40458daa89a7016470985910cb6193c056857503e6134c778853f1781134e0f9899d11b5058602c8e130b22196c32780ad0aea07cc11a806f11b602d477890570a7e3c4c2c08bc080b304840738591015a07cc0408e5700b201840b0807d1c723bea02cce57005e048404d85910cb6193c056857509a63b9402c8f131cbe20fc0d5828b1e1214246d78ef08a13145484841ab84fe3aaa02cce57005e048404d8e5b061201644a08a0900f23bec739849b0afe021c418882f2696506c0d544d39cae00bc09085091d56134c72b802f02423c4c1418f091d0e1b6e387807d27fd1426056809b0242395c74092bb005e164432d864f0aea134c7898e87215e01f438d8ef125c61b6c2848f089d0f3bec277847089a7016472d87150612457c50483c31ce63bec76584d29d03016445e8e5f1e26396c38a830922be28241e18e731df624342694e5f917a212402c858101f60b945048efb09de06ca72dc4ef09f213d477d8f0910963bc272bcec10102048407380ad0b22109420f8e2f04d23aac3768e571cb63994193815f15e1396e1798e509caf1604728ce651e25393e318862709b5392e04780951c7f2c949714e398afe2ada718c26b1d5538be76082771e1138b600781169c4f07d47008e1111f203ca712c1f903ea25b603a81168a0b07cc0fa896d03e607d42824ca79dfe09dc75e4c959daa09bc7614bb7a4ae11e25c5c16702252a5676884f11d99298e75f82f31e15277e4ef85810afe3bf22a1c1f50a85282603e9086940721dc4534a019d5a0a0c78549ef93de280408d81211c1d28066fd81271c6127be6fe8e1d026639424f6c41f0caa202a4efc65b0caa193c32c8e511cae15f4727498b9cf60a24746496d9552089455d49219cf63a341388e788e531ca475982891d7d1ca613782771da10bae76082731dc903de030800f1c0e03dc6fe80750e52106421282eb05be08a4a7f42eb8e52018407b8dfd00ee01d403986e71c0a381c212841f1596385418f82eb28262482394c06101ee37f470387291c2124e670684ed1272548470749219bfe38147068655083e108c32c8e1907b2187430283ad19891ca603a82711c0903de03080f700f237fc073808303e607d40ae8e010997082455444979272384209dc4cb0e0224e4a0f40f781ce381c212841f1c0a0c74174808303e6057455640838106018407b8e29025e0474703806b1c8d03de09d8135025237ec0358e1c8107018473d8e21023e04c471d806b1c01018605a80610106125c07b451383e6253a282d441163d138e36186c50055125e37880470a26547a07bc4e30e52125c0308921008a03dc27180830e5209f4712896d1cea018439481f5026a03cc048850492db4d5c985898a924303dc39481f903ee00ac36184a309c6020c030851d04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x36a174c12903d2138c4868ee31d6e109420f81f5158e094456181ab95960c9a094c84703d2109420f81f503be06ac035806f063a02244ac8e6d1d92392475b812904120ba45614959835602240f48423083e077c03783cf00d6003c4238419091e25644b281f504122684041812b02521acc76749a195920f8c56349659c8a09b4723484b9dc63b7c2748edc89bb1bcc16a82488357018402084b5164a13740fb81f9109600ac11a8e430355212e423841f03d2106424781f303ea128c4178513012a03cc4b2884b099a2682425c1f31096269c3138995932a08944d4496583d2259476f482f83e607d4417484b83e607d44c248479096211c7578e78908f07a473e826d04ce211a4b2c65b0caa193c32c8ecd00c209e426e8fd692b339a413682671cd6138c73349259d52099c75f490d921a0a0413a8e9c921b3a841358eb6909707a473e8e8d05020a1c423ce7509c639ea417c985044226523f3c1f303ea4f2428246b38aca4e32315c149029e018226ec2d509b914ee4f98ef88a03026c08e85892739138e022805889af1b9c3af44d38dce424a25ac1f703f2138a175c57f041204ac56741ed8c0a33aa0d5d3572a363b4205ac7110ee9016616494a68087010c02c8f0109a602d4755804300b23c0428d8bc0816b010c02c8f0105d606ac0278e63008a384c01680b51de2010c27280591e02017c28d8f090dbe18ac30184b51e2e173c37b8501105e4d2c0f6890d1e321dec3d4838f05163b920f6cdf903da06ac0278e63016a3bc402180591e02146c78486df005a139431584b50ba212cc333804b1c6a14ec0228e130e021404417934b09ae017c2848689112e23b4739860b03c21f1c7724501808614040d580451c26017c01684e5010d18ae021850103560114709805f005a13943f3450183560114709800f009638d408c811b12b106ae02180591e0206ac28d8f088357016478080430356134e28e8e128357010c02c8f0103560bae2818efa835702d477880350e3e010c2728e2f05120a2c7698ee503ce398c0d58f1305d63c5c30188af269606cc4b48e5485d71bdc85c41ab816a3bc44a08715061201e412e83c31ce60e94004816b27a502d602180590a1e3c02021c0591e02010c96e80b51caa01dc03581aa816b4b7402180591e0202d4739806d00f606ae7098efb09e224ec78440b581ce06ac76080b51de2010c00780591e02109420c841f03ea0bac70984d30a02055c0ad8ed3063a0b7c74782e91ea20824a7c8be28a0307cc0fa84cb1d1d134e05a8ef100b23c0408c86b31c6a047474742eb8356069c02180e7010201fc05a8ef1109638ba0d5d2dd016a3bc4021807d00de3bec70984f109a502d60fa9247016a384c27b84eb1e123bec8458043003e003c0d585011d8102d62548043001e0164780865b084a1064327806f00e23b0477d84e91e1202d411482eb0aee0b7c0ad85b285d736ac0f48ed304da3b9205acec11d5607a41338ee4808710640f9842305d63c243158e35016a211c77889252546395496e84f71c26010c02281e91cc63aac7478ee5073204741b68aae924b02d495188471de20bac78481f703f24b742748efb094640a40158e55046a3b0421281f3083e3c4c19382f31311211e4928e13016a211c04b4925816a24944acd2a31ca924960fc81f70942211c01582351d8202d43158e3505d63c24212841f01ce046c4b284f11df640a4789832705e62562423c1f903ee4bec75582eb1e12011c1418e12816b18ac05a82eb1e12016478081f703f207d40ad8e131d1e03cc27b8ef125f60a0c75546db8dea161a315c2eb1e120164780842503ee10640f981f903ea1b6c0ab81591c263a3c07984f71de24bec02685630c551b6e1758f0900b23c040fa86b31de21b6c0208e1309ee491a36dc2eb1e121b6c77d84a303ee07e40d5802b1d8208cc71846db85d63c240fa86db248d1ace02686b28db7016478084f109d2384c77880410d67158c9c64511884a10640f981f901ba038402582da8a1313ac9bd450184d23aaa175c05912763c0205cc1570117010404b405980b238d405c804d0a1214440aa86b3012e1acc02c8e350a1214440aa82eb1caa140477d857f0172109420f806f1d82022c78486eb269e3c4c19382f315e204ac747408b8a1201bc760808b1c611ace28485170171144628480b901163aac0fa8ed31d1e1444079851904fa3c22288c2eb1caa140477d857f0a1202e40458eab0832108c0fa84ed1e124f3c9e58f170742398c1b98c0d1432082446d806d1ce5140605c80591c6a0134284850100e238fa284ce1301163aac05c826905063b04269c9251e1106ae0fb81f9046a01f401540b981163aac02c8e350b22196c21284190c9e15bc0d582db1da602e4359851083571644327865b0ade016471a81f303f206ac020815501b906ae0458eab1c260a0c78481ab09a63b920d5c08b0355134e74782eb1caa049c77884d31df6139c0458eab007e3c6c0fa80f30832193c246863108e2205c78994210fe9134e04585910c9e196c2b780591c6a142435984d31c251ace212841903e607e402081550c570b6c07144d38116134c75545098b22193c32d856f01163aac02c8e35271a010470984d384d20a0c76086db1e110bae02c8e3505d63b4c0a5808b1d564a8c0358e1300ea134a1d1c30f0225) (q (ReplayFast.packedGroup 6 0xb24a04876105d253dc3f8848d0692546419342e98e060464174828b1ca63be42388f0a85d33b7c77384711c9106ae35980690066054c0d586f300b20b24027893b05d23a3413b828b1cf239f4a0294f71d321f0c74b42e9848e07e40fb92fb03ea03cc1748277051613dc2788eb91dba3ba41f9942285d307d407981f903ee4bec21281f3083e193c32c8eef1cc2394c45c84eb1df2150c77194f727aa17f47868a63064e175c5be41ab8d6601a40198153083207cc21181f51276134c09d894101e628040d5862b0ac21bc42c3805107420ba47548e611ca64f54786837301f216245c6462b83ea03cc315828309ee3a8a315c1f501e6134c77793d509d603e20d5c4d3046a02440fb81f90056548425181ab01f20a0c31546b380d2003c02c95210d6624ec0fa84d3027601f407980f909d613c477746b380d200cc0ac800f00b237dc0a9811909ca146c28184d301f2132c50084710a03394c1418e4089971c5418493f0878339c41418e6681f33be41418ea480d300cc0a98159023202447008dfb1bfa026c49d8e110996139428185a91c1a018c2808e03025209ac7048e0501f201e403482e5061250ac70a4069812237fc70686550cb207d41e18e190c3a01a42c48e150e2a4fc207cc063128238542c481b3285622fc17293c104b603e41e082091bfd140603180910de60164164800f28121d7c70a86c728560b94179825f1c09132e048893b1c223804174c1f50e4603ca019c0910066380401982e905920d44265848d1d35132e49d84979cfa0a2c746430b8a02125a174c033127604ea171c2e304fe09cc74e42e39d6e09a4750413b9cea0a0c74640338122106417184e50a36143c281813b108e00cc007807500f21acc02c80b310960ba4141890d061251146da91cf069d0ba641781f303ea394c2658e708067211c09d82e30a06143c28d84e505d22504185890d050600cc77c8e5311b63c2a486c65b0caa193c32c8fd71d463904756803511b7048c238484b9dc60a0c75040b3851602ca417c123025e3872185c419083e108c37980590592013c1858247105e0d42423c13b05c6146c26980590592013c1a8830b0a36134c37982470832107c211882f873a1244317930889a7134c75f82691d51134e13b82831d39125e77182771d6d04ee171851b0122384409d8e0504ea09ac7048e0306171bcc1649025048d04ee171851b012238442818e0d0a1e07d409d8e030616003c03a80790d6637f46ff8dfb0412047456a430b8a1e382c01f85031c1a139417489411bfa38540d988bd2576422429986310b6904ee04880590592012c007834b061637ec4a082e51bfa026c08e8e1500c6162409d42e385c6125c26945139c0a09ac70144d383ea03cc26980910a25125e17192f9092d150e20f842307b60a2c1398ebf0e36508c03e915713c2138224bc1f501e61c8c0fa80f309a6109420f8eef27aa3afc1348ea900b20b24007834b11724a8c19342e383ea03cc04882e3092e150c97c81ab050624ec77c862b89d63bba2a1c1f501e6024449d85138e46384224bc0910de601641648053048e0d44289893b092d144e1fb915885c7106420f83db05c60b241a890230921140614582731d7d0b8e04881290e5a02ca0d5d50b1c0504a6140828b1c0502ce708827f1d51024620c841f084607d40f488470252138c059809101e6140411a806f11b61ad40f2839903561c6c38c854302b60ba40ef83d3180e1c8c72982091ce106ae20c812909c6108c0f4850100de024442381f501e61ad40f28399046a236c82b80b3083e0b8c9fb85130a86056c05c85b70d5e12443918f0b1ca606ac77c85890455150e29d82810b4e019229dc53b1dfd144e037841f084618aa280c091016604a427181e9121a1cb44924091816604a427181e9012224342908924812304a405984e3108e07a404842e983f207d4183810c8357394c08e8e32812301bc11a85210a3a25a41748091035618a400182811ca604ac77f41ab83ee07e428981aa85d3139431882e90a861412174c06f046a07dc0fc882f0357024c01540b38252211c0f481f503560ba442580f30166140477089691c9204ac04a86310a0914060fa82e9109603cc059850b1dbe415c7738ee30dfa056c1a7835105ca0c1c1678e490a0238aa425c06f046a236c20f84231096508c315d2cb0c2e2782059c50b012213942718ea100de08d446d8edd007e415c77381f31dbe02cc183916f1c9216240d988bd2576422429980e11c56047455b40b389c63a84037823511b63b7401f90571dce07e40fa810d0696392414f82cf036638ac45e809b023a20fc059409180de1064a568091164a097a174c6e70e1e390a0d5c1e903f207d40d58e4900d618ac08741ab83d204a4271890d1dc63adc423842503e6107c07382e900da25640d582cf1c5604744b283271dce0bcc55649658dce26820d5c425083e06ac1a5495981ce3adc21281f3083e056c770896512b20c9c77382f30b022dea4b2c15b1dc207dc0fc83411f7a3b9c1798581140e2814047802a85d307a409484e3121a3b8c37388471cda0824174815b12ca2686290934e92cb3b840738eb7084a107c0fa83271dce0bcc2c08bfa92b305540ad86e7269e509428c8fde85d3211c0f48e6d0412108c20f83cf01ce04a40f981f905d204747158041059e) (ReplayFast.packedGroup 6 0x269e05889a18b2e51f2460c747118125a614b900092cb113c9404959915611e249cc68b042524a63b89000924b03b41094917885e521c4918949080e22ac23d491388ca109a486c04b1a4123f60d7868b042123e632b856e91b71084170478d8f1a244a462c2dd05c20a4c1a748c181620aca43cc89f10f122fe220847e9173115c9b944d58bf6518a116c4e709a9047608e822c8d731acc35c485b8d0a5362150c4310541212e031942a8c571bd4315453b8d0649da284c335118107b60f6853a80bf017c284484988ce40fa423c59529e120fe08f8916907311049fc41f1888e502a01cc03920f1027e0f8809e8fcf1a643f3403f807e4222154c329055120de21e94b68c0700f43014833886a522a417c44525890b4602582d0904b128c9dd481f88be4b7a3bcc42f24d91dde0f988fc843b07d410e472b8876080216ac6f305a905be1c4816e85d71bd4175472980a63d42381c67f2139082e28c820a8e0301f449446ff80a64b6235cc69701ca4fd493087110f811ace22f94e28d4b525c156418d88fe080c050818c8c57130433e94888c271114a2545fb819a325a2f5c687035e182c3528637056d169e0678c988b0f205c0724567a63e08422acc3e308f9150e22082008a270d142494505a6521a82281c1c108ca0f3a280c31f064602849ec44dd885e4d9226bc0510bd65172269c67d04050f063ac931a85ab012c16a824c876f15642b3865c876b0edc20283b486171a34970820e85db1a242de94e50c1105be0b7877e85a71bcc169824885d701442fd40f983ee07e407c42e38dde4daa165c073022d07b62d38ef709d23bb207dc70f01f504a600f938081f71b9c9f740f98466012c01540f78dbe12ca048c7bf0c3900ce96687e0805f010c019812901221ca407b813b00c201f4094809101ee1bcc09d8061001e092414f82e304960e3c1c6872900ea01e402b801f0106109432a841f0cb203ec1448ef91cc238cc7388e5300620b2c01780f906463c2c30e8f0f05da07b2165c09b1df21bcc20c864f084619642c4857f1e163bfc39a86130f0e1fdc3f8875b0a66158405b8777107e514a07dc12901221ca407b813b00c201d4379800f04920a7c171824b071e0e3402b801f0106106432784230cb22a547668e4705d63974714809b0b1200c476a80870e6a184c41887870fee20fc3f88825016d03de07b8ed105063a7a07bc2892a050246094809101ee381c708813b1db100be39a812908461964394871505c6457c175828904f63be47298e711d52126c02f81250de604ec0308e33003e003c017809b0c26092c124838d071e0a7c730878702d60f0c17280fb10924f0441f881f117e20cc16586b90a12021c2998eef09ca4242175c12905c62a547668ed11dae0a0c3808e9f26f604ec46280831c5220e4017808685c70b8c14582891d910b8ea8b8ed082530b8c0488129027603dc030807900f601cc5658c9506160bac766826f1d750c2e723826f1c890bae0308073083e01e4212831d0106162417595110e550bae0ae8af085c704a409d80610122109420f81f5282e1c34387870900fe0c7c49d8b8a8277012c26e412981223abc05940f9884a107c1e19443280902cea7f8eb32a1e3a7a034c779106d00ce02180910cb6193c019806901661bcc02c82c90096014c2b884d7025225a407c41298616384470282751c1103e601980b300b2014c025800f047601a4048894101f204a4171813b1dc20a2c77f42e39dce0a2c785413b85c6160409d42e39ca60a2c724413b93de07cc0af8ab6825327bc0168e0f18c237f46fd8e150a7e160470888f91f6d03e637993fa816701a404880f9016638240948eaf1c2102ce048806901f202cc757884a8167024403480f91d5e02ca07cc2e31c0638141338e0880d300cc0488655083e01a409d84cb01f104ee32d84190c9e1bcc02c82c9009653dc02985711a121fc43b040f985d225a41758941027612340f083f5284603e470d413b85d207d40f0813b1c1e38547008dfd1bfe04ac2c08209159d04ee2808587027603e4093871b1c9e1412175c2e900fa01e40fa80f91c1e38347008dfd05d637fa07cc1f50a0203e42c3813b05d60f02034c655083e01a4265c6e7159606aea09880c80d3132c1678069001e0164019809103560ba2265c069001e016408c80330122134c299850305d201f403a84cb0a86280428080f90a26161e03282831dfd144e2c484ef0a25150e7078dfd1c223854706893913be144e42d81b28a07134c034800f00b200cc048865b084a107c32786e715961cb439385150e1e15c40a583270692123470d8eb104d23b12269c069001e0164019809103e607e407181ab05d21b9c26b41ab80ea057a034c033012207dc0fc806909a60164164804b25f606ac26b875f0d8e1cd40af8969228a07d42918e27194e144c27785030dfd144e77c82771d75140e277857d1b61135e8b584d689a701a4019809103f207d4269872d0e4e14543638b2503561d7c1a082cf022e057a269c09105d2250432a841f2a3101a601980910d7a1bc437386f300d10ba626985131c2106ae32d864f019615c2034c06922c2148a034ce270c5604ea019c0910caa107c03486b30356146c01980b309a6212c4a09518806700cc0d585a90a06146c27286b300d2054c0ac84250832195420f864f0de6))) (q (ReplayFast.packedGroup 6 0x431c1458f349dc33b7c1ab85029dbf35d467f8ecd84a23b3276ec385084d3b669f893929daf04641a74ed59d923692736c43f084e39b40cb93869da75114a6688069da30c8c18e87151d9f01bc9fb4ecd87ce430a764c46f015d3ac62358eb087430d4c1d04ec5887e38c406c838d05b13b0e234926e9d83074c1e94ebf9eb209ac7d54ebd85ea10341d749158d2e11b448a4ebb885e1f7a75cc7bf10191cfe32d873e91b710fc46d83989d6f1dcc9874eb38b6e4052758c7730ee238fa057cbdf032647d40574bc19782165c6f04ead81da2192057c0af1be93aae2d094a88623118c0fa81c10a06109c1889322924f119c1f983570382140c1e98719124d3aa64b393189d4b11ac3b9831f1d471c644f74e7b88d61a5c4b386d91c561dcc1934e718b6a437272ac6971229389e17087e5073d2b2e08c8e5487071d943d689ee815f046473887d906c602bc40b833d21b20d4421f834f05260f6c23e88a11112495474d872d07e611ac2138daf06a60e0c1ad8e7b1c4e2b2c88a90bf22421f0c13583b09d4311b434b8e529d3f07849934e9d88a6298a74bc5a10956152a747c64b0cae15da746c3ef08f93a1e11c8a369d0310fc2348c9724ce03040698649043a39840154e7d88d61a5c2c3830f24b939c63ec88171ce139ee34b846b102e51ec9fa8773061e4a243e04e738cbe49a241ac1bf1069386e2178e1b08f539c61f790e69c6303647184e6d887e109c1cc823f270d39ae3c4883890cb49fc432428d8372171a042c0850e460a32178c40d05e20ec2734c0af1b49399e22c82129cc721a46c34e6183ee0d649374e2b821638aa72fc81727e93976a4392f70341396e11d8398927303ac22c8938924f140c0e0892704bd395e80994bd218539560898dfd2025394e7238c969ca308fc9c74e4ba732003c9cb4e47a4ba02846fc4e4580f2097a714c69724c1359e92e80a71bf12cb63d1839c9597307c6b3868d183e38a410949a78cea2cb2401d25708f51cce22980ed0d1a11ec185d257042506863358747134d02be5008d47015e205c0d0842f01ca200c399880b08ce0c2a401c45108a630020d0c81703420c2e7238d7483432b2c3888803102e0d5c3dc8e9b1c8a33fc99a88a324b613746f581a1061621a45ef41a1887e109c5ef8297034221ac120839895971d9440b8e9b1c8a10bc9fa8acb1c1a11ec450925510f638347228cff1aea315c1f280eb041a47e41d682fc95974fd41ab846707a21c545658dfd02260d3481e4e498a5e37e2493c0752645245648a8075124d1cce722847b1142495407286810e65391619a8cfe9c831af49db4acb887e0d5c2338427052e1dd2057ca01015e351a50cc3e5183d02be40b80af14322b2a71cc421082e0e6a715c109005524960c3802a8f0f0d6c3c34917809e0922435ca9f15361b62185ca191ba6245c65b40af90d602bc40b830a8e6737844928c5686170a4c235842f28f6039440386550d020c6454f8e2706161d443ab8e3f0e320cf4715430ba8f62a7c2358655100e0a4c4948e411c7e1c2c38c90e7222a09d486540af90d638e440b874108d610bc3e9947b01ca19543408693063249bc71383531bc2374c62b80af0a4e03b42cb81ef04262184432882110561ccc2c740af8fa62a7454c8de11ba635d462b8df10a4e03b43358597035e07bc109830b10c2133c26888cb24b6225c4d085470fc617042df803b015e1b8ca354e3990d638e440b8e418d7a1b04235947b100e195434983190f8138e6435881728f619542358319067a0a4c217947b01ca201c32986811c4e1cfc54f8e3f0e3238ae193847b01ce228492a821318ad28de1ac802a90d7205c4358293087e28dc3ab824105b60c2487390cb04ce42fa51bc7710ee611ac74d83191c7e391c51b486b902e16d43b8886b061238e43ad82c90dce37846e985971c5538e62da8293087e38e472082410dd639141704e4787c6439a722cbc121e6446c29e910c9c831dcc3934e39953e1dc43b9846b1d3638fc1208e389c7f10fc937929106b61b6271cd0e7222a0a0485f4e3588d6249a435c7710ee60a4c21f846b10d61d043ad802f0dde09041cf82d9009241bc9c780dd063a00648a6486b852610fc43582db0a2208cc120926f06b62a7c36c4e338a863662718c67d040926a63de89a89c5f0c7c70c83229c57440c032826b2189385623f8e15040503f694880fd084d38a66b380ed183d389e229844f183d319e19a833b18cd389602582289c1b11447064e1b9146496c26e4e1980ea4fda70ac04901bd384e101847f00924e5a708ccd3066640446698d55297a094419990c09c1f4d047e290d102424042706c44f198d382e0998fc49c13109c1bf82d89c0f0d6c2134e058d821af43e04e0391b60e826ffc1131bfd27ce21f89f29bff40446fecdfd19da03b46004dfd81d603bc6214dfb852a04426fcd32724ba01cc0884df7a4ae11d26d7c43f06fe416a6d5c04d099128065008da49a4319f488685650405329e2da910c992b01ac9914c6180de096a603c293087e00bc93982d89783374c06c8bde9717103417b4b2d897215ba565c35121b12a56053829c94c703b4346821294330cec65b4a01885e0f6c19e847d1146496c9b2862f1bd527ce16d837f084d27be34b846d101927861c682dc93bf1dcc36c49a98f721b620c6c6790319) (q (ReplayFast.packedGroup 6 0x39b623681f5252239b43f94efb881a0d4c77d82f4897312e42db52c58f2649e2736c74f1cd94b0e3c98deca5731e142e58360a5470d7c1e84fe386aa0dda792cf251eea3f8c09991c89e4b4a8c09c813f1e494a8e7fc81311f49037602080dca4ff4364939c0e5061e252a936c7412985499e12b83269d73119c75c525987d611d2780c4651e01491e12780e7063947e61f58478a2e70c3c1a6516b884e37fe18a8dfea2c316dc884515d81ca4fd492480b485fb0bfc0ee42f985fa101c17c5159889e11e247ec45711f9455ea669445101945160dc8360a2770a0c8f75125835e1a2c1d994470421437e0358110a17342e468583e91aa942e61ef83e31a3542be16f82db213b012c80350978046005406e4ed79dae437a849c04b00920e621c8c4430722124283cc7a1033641e47344ed5824e3cda057ced5015e422e1fb8836a11310b415749df8ee2277a843c42d056541e609d839ea0d70c8c18f807527113c3600c800f01bd3aae012801701b539a622187a10cee1fd26bdc04106cd280633a85770cae17f22a5c441068d05867db8045073102be6fa8ed5086e02bc1f8835702c22f7c1a3c193045e325a057ce690a86152c1a38161015e21a464b8c8f1b32361c056878f106625144278eab140235ea734cf0d0a970fdc1a3c34706c604640578e691af605840578c8f1762150c4348c971b32361c05687470b4212ac2a592f7290d0d1e6ba8437068e11ac248846f02c22f7c4348761196e0f9c87087472585419e03880969ed309d47b4505b8e8e374a829c6370c1540fe14c80c327991f7615187dca05b1bb4374839ea0570c7c190829924b140a636786c70f8140964498936a04751ec40386930e331c643e04fdf846e08d418f4fd7a7561f727dec69310193ede1cc8f1b0491073e363875c8397073c0e5802a9f273bf403c831c9ebf115c5314f518092012c1cf4efd86460c74491c71527ed0d1e49183f31dfa0d1a7a5c46d1c8d3d2600781109dfb0fdc491439187221c0a6ffc0a720d5248622f8e46868f058408c80af068e2482633c67f03e64994736873501c9248e08c8bdf1246319c34b846d1c8e4aaa633c16102323bf4633834d1bfd3c5e216847a9dfb248c4088f169df7093c1e749239e2e205c6fa8bdf1e2e11bc0b08cff1df63bf4148892310d24b0a79ac17b24f108be78d822f07313cce92d93649e23521c9d58f109e3324f49b24f179e2e02bc78c4f1b87321bdc1ce4f199e2e36920cec441033a0e7c02581fc9e1f232c2fb85490c861762781d3ab0fc5244e1ab891298cf319c7878cd29cc73c0c7314f1797be11047954cdd99ba24f2789c43526c93c46058874705613c3e19a832f191d0ab614882ac9e1b02bc5d84f0ba4d611ea760c3571d813c2629e803e9e0f117c92e4f058cea15ba781c43510664eac4604f018d2a074c10f4eff8f6616f40d7860a9dfb058465b4efb865e32da77cc281231d3bde7ae8f4905023d8a771cee31e72430c13b90de9de707c486c4ef18d2e259a777c70925b53bb62cb8ee181de050a1c8c39123e93b7e3d985bd0acf1a2c2b34e11867a3692490ccd312423842717ce2f227650f47b84e2f9c5e09dc1419124859f19fc95582cf0fe93b5e13590c29d930b1c1cc4ec58b6a434275fc1c528d93a4e210838705b539b69fa80e50d2e1c447544e3f9eea464c13491409c7310fc1bf8e389c5f3d2c1358f5a9c1f117c2484e0188361242603c33319fd2f06142828904de46624c5c26d1ebd0586764816108c23692490c0ef1b210c661e689ee82c33b240b08da484b33eac13e8f5882c309647368921046a058419f8293087e1cfc18c86cb0e2a398428082d9071a07f218cce6d02c20a4c19f82591d8a0fc449081191c324fdc03785b51c1e2f0479f90d1024a405212cc3191cda24840b0833f087e04644c5871504b215449c4928f0e82301a4c5c161067e046473683f112420a4c9fb8e2f003e01bc75f8e651d62262c700431982c2248419f81f505263a9418c914d1c3201e499149f389d23e4a490c9f302c20cfc0b08293063a4a6c21f81190ee21dcc749801f124209049a4941705b5248694d8e65124238fa75fc00f003210fc12082db05b21d5c06e4e93852610fc08792a32712009416c82411d6139e67b48f7504e23eaa4f9ce6d02c20a4c19f81f51d4a49bc4f9837f282e4d22736d16f02c139561ab83ce82c3058476a4c9580da325271cc2c1084d2c96993807324b905861fb81608e7f10fc0ce80d303f906ae73281aa82c33b240b0843f091e36920b0c1610e7e3b5c1e183f1091a51144034acb9d7e3da239fc1610e7e0fc476b473f82c204641a7848d219617e667f82511ae9058676b85f915960d5c11a843f092205841e987190fee097c00f806f0e7e0e6c04c93b08e7f0d5c21f824105720b244d4873f084d058603c930702c2097a24bc4971c0105863658357087e05849d8823f05722c942134161887e075c1cc82b902c2109a565c5f9297a38e412e870f18c22b2c6fe8f270516405a71cce550bf33b5c21f81191dc23b7c248835707a21fe43fb87b919fe0d5c1e7843f038a06ec73c8e6d084e1b0c4b382b91c7217e41cc4e7983f239e4749810d05e638ea774c7271cca1c2c4034ee78b9a1972772cee504fe09cc8544ee59e6a099c7994ee39dc609d41398f409dc7) (ReplayFast.packedGroup 6 0x19945df418f80260d640c78fb6922707d44894bc197823d6aa7ec23705b5526633186611b05505ea0b833d293153de7a89396a31b1d040174f7d8dea4f12096c5cb02593dae7b58b67066a2d827b5c33b065e2dda597c6630cc22cba7aed02d1eb93d8e84884c122e21bd41cf4f239ede09cc8c6439b8dd21bb41cd4f1f8cca19846ce4e93886a4ad43ef4e0b8cc619845e14e0380a6380a535c43f1d2515b6331866114d5050622194ef0fe904de7058f230ada04dc0a08f1e9ebb0924a7b4e0b9ed6382a5e0cbc11ec609c41438f5c9ec72f047b1826d1ef953ee33d856ea9f319f42b754f79f6e4f141cf54f1a24e5412a72c1a7056d5366227932a97df2fbc62a8747186d032e065802a90871bcc8d7412d86b2210a092ced5024a04b479f54b78cca198c5e4549995820cdca0b54978cca198c5994ed79dae42b299bc5ed266d522e5d38227156952262fb85d8a8fb19943308bd6924b0124492542b975208945a954098de213026d5c6f11b554fe61f79408a31f4fe4a154f1d832e015208fc125023e3c728a4c0610cb9449e216842f16e5404e80990dd02423f1a7e4d12722923f2408d8f3ea29304840938f1ca25b01c48135127a02a3ed40998f269dab404476a90d0856f1a1c15b82109ee302c45a9430b88a60c2a4d4c9a9101934d61ab8d349ea7381495f4f4d8d061a7a77bcf531ee23d3413582831ded3dc67a9828b04ea3bda7a6cf4d04ee449a7a9cf531ee2099c13f8ef69ee346641348f7c9ea7452489682731ea5380e21f804d00a2380a7b5cf6b1f9204c479f4f6b827204fc78e4e0ba1a2382c79b4f5b9ed646248c7828b1eb53daea3e8f7104ea3daaa3ec27704e646daa36c359030e05e272ac07300ea39529e4d3c915660894554546b84ce42aaa31caef065a2b82a29c6650cc630f2a25c59f1215511e33286631b15510e22081f3146f4a4451b8426a8831b2435e87a2a87b4f148374f0b885e3c2c75d542d8e461f42269c0cf09a550ae5fb832b17d14a0626e842f250150962d18beaa84350845f1833515815086196833b1585507e343845328371a840cf8212a82f2fa419c8ac8a81f2edc109540b88b2544aa04c3e7183126d64e289b5290e27725f3c3e517cd501622893351e2e2fd29f0c45527c1500633286630cc2372a9ffc64b02f14fe6198833717c50ffe343845307fd4f061ce877b165b3c6c59653b7885a10bc575539d8d06181a9cccc5d086a335a43ac747086a21d29b9c6d50d961f02961c679105d069600d800f0349083622c81ef041949b634581af0429414e36a86c30f5140be20988088a2711842894fd1a9320de2289c4390a250bde19582f69c23414c4564dfd85be013ca1642f785220bda41dc72910761eac2b942f98c9e49b401742ef8cee4ccc3f8420da4aa222444a820d05de0eba0b6c16d05f24dcc6fe4e0f8f5a1d944024dfd9bfa05b417c8e0e9bfb05b417c8e111b4a315c6a38de108560fa42298df714c5301e1108c128bf3071412a83d485f31184a5f846117be10ec17c849287471eac91f81fc85f33f441ed85f908c205b462b8de101da4b0c349932110121d943d683a3067e0be21d1c46102da17e462b8de101da3f441ed8bdf08764b0c34988092642351c3958deb0f2604640f983a325220d2c9ba87710ee60c0c75484270ec64eac9cc902e8747044c1d1830126c24e5440345f987ea3f4217ccc0719fe37f462b85f91aea351c22c82f906aa223c9f04ea983e63aa2961d2c31ae94dce70780aea5a310ec9684ea98cfe3aa2966c2010f514b0e62b8d47289237c28dcc7730f8141b683692c31a9141b63c893729fcb19e41014fd197be3b6621d8f2a82534b3409486d89c1f36946d7c22118ad0aee1e4842682db2f7c9fa80e50d2e11b4388816d1fa2252c9938e11153e4984a7181b90f821e0c15d844121720fe48dc42bb83e64a44213873d057637fa633c46d03e611249488c6682db36bc072846d0d2e4fd45ef81f302324f044a59327088a05b49488a9f24920aee836817381a606440fe416d888a07cc0b9816d057607f21e4c3c9276d36be9fa80e50e2211b434b8bdf03e6046421d8e0f12962c949398fe5273a36bc76c4fe5a7ea10ec707846d0d2e4c9c1e2894b01ca07cc9db84271bfe0aec0ec81fc9e4715b479181351edd3c867f28137027a3c827f2cfe5025e3dea7e2cfc51e6e046c80853efa00e092c37987ee9e9300447a453e58022003c08753d98496006c360836085af259c16b41298252009408653d386c2109a836ce2b01690db61b7836d20d94f06939834ca7771a4ca3d53b782e64eae3c18360a24b115c892539da4e60d2a9ccc01304894c7e8fa8185263e53a25c5c25107ce2e2c9f0534184b6318403c81ea976319f40c8934096b72ec41108b5aa72710bc1ee93bd271b49ac49f4ec99d92325a718c4451c614e1613b9192a70308141cb82d8a6eb08f465b53738f1e34ea9b8d2f310761fba9b5c0ad25554d5e281830729d14d3e2158378a68303540ff531f83a238aa98dc42f0fc14c2e46b8608a5fb16f425585d89c93194c72452fb852210c44104fd188763f423f1c4330fc50b0e21382c325554be66fa905ba0b632da1e0c44707814bb66f0845325bb2edc53152db888e109a96cc3eb08f912e633a8577097215d2966c023003a0432965c7b30f99)))) (q (q (ReplayFast.packedGroup 6 0x494c1b0498193ba088c4c055ad8c52473c9b95599935e5664a9c86d10d961dd423595ad105e49442da55ad888a07cc36886c30cfa19fc2da875b068256c2accc9af2a7256acab39599135e54e4ad58a9f0da21b2c3ba83412b5956664d795392b561b4436595b30eea56dc3249598ab6b17d48fa5599888a258c54f86d10d8656d43ad95990e0556d622295b4ab6f1b4436589af2a722a7cad595b30eea258c22286c32aaa1d6cadad28f019a56b2ad9c9af2a7256acab3c6972acd568e36886cb2b4556c614986cb0d86007c00b82df05b6053440c831cab5f114423d52c7a58e4a32ad6d10d2676255246ec6cb0d86128c250872511b956ae3fe9555102d258e25284a10cfa03642b8495592aa258a9afc33f26bd3aae36886c3094a128475585710ae656a633d875cab0319f4ac04985844625f24a7c94f04462612ad3c43b091d569601486d508c2204421e933d297e473c1b08a46ab471dd4ad0c107129554d62da8522a7a710bc9954a478da200942498427068a0a724e7c29d27a5266e32f899b03e6259a4e0c665085e54724b1c963044627024ddc9cf139a26ec2de940a94871284a9a90f2942b198c34382250d36242c523890513d6496c2fd93bd142927165218225138929564ee822514a955fe06792ab2afd268e33089a2ab3f128c250959f240e13a47c3c4f11f0d567e25184a123f627cc90d47058e0a1a72acec9030d35566e4678908ab3349a4100905292ab089c1128954ab2f0cdc78b5595a65211e2048c6930946129c0484a978b2a1a8251fc4a3094e2a5c51f8693012307240485567a7ea500e93095669de307d4778512da80644b2ac9c69b26db4db4482559188da1a5c0128df8ab1f1a4c9b9558d8d0a1a1c4e4558b83e619f44b3558987e212424cdc6631335561e2308426ab0b1b0c36a87a50a861e8aac1c23d066e44d24acc3eb0f2210bc4569419129210144ac516b86c245aaac0c0cf0ae155f69f6957caaff1b4436184a5094219f40678577105e1d72abed4dd0ebd46763d9919caaf7204499f55798d961b0c00f8017295a123c12f83450e4e55de1248ef6a4d749aca82557588921e92ab9c67d019e0812ab8d43b0fa155be2248204aadb19e42fe556b8d261872aa9c4372aa555a63ba89eeaacf1b2c36a87c12acb11b4a71556383c21872a69c67d29a55586221839caabf13ac7a0555d86aa0f843d99124aab744f4898826f1ead5566408816caaaf11b46fc5459885e516293ec43324fa4ef2aaac1f30cfe259a510c78f1441483690685451ff1554e1ab83f1073955462ca890aaa6b128c880953509d24452510c7911441553e7a38269219555367728f38aa9725f42ce8a80aa932414aa3d25b277955163388f26aa7307cca9c52a5867e4a92aa1d2510eb95506539874713f54a2622f9288a7070fdc9c1535f88ba4d7aa9fc473237554f623494e29523192423f4a2f95221e4c51745378a6e226aa9dc46924b954e63398f26aa6f128c250953721d213b4876553789ce13cc87b553589ca54ce36586c30e4927ce27b89f2aa6311a4993552f886e124aa96ca810b2a29ca793c68f12cd262e4c58f269e0b195c78244b78bae12da42ec3bd10b950c635e94309d97016c765552b8f424f6aa94c43b031900ee370803aa80709f4a0155278b3e16646e05403a25a0a048da512da3ca09e48e2457b8a3215ea6ddc68f0b6d2d6e3918dba8aff141c0ad912c80c7018c2bf8121045900ee01d8b5aa11f013c847491984be0f423c6c9190f1a1d226a6c6df09ee500a688c7c3001134166828d4d07c234425adc54509652aee9e48b5b1575549630b91f2a04f01bc8135523968a1d1c598537b887607f2000c4e70a7a1b849bd800109651d2e39882ab0e9550ce33a94330bf9547e5748337164111d62468348841b114c215835508ea0834450551d88a61a1c99649a988c626a2a8dc0ed0b3a507a8acc3e522b14276348845f264d0e3e1c7909caa33108c20f83cea6f3033c2b94e25858e3892383c70726f1206e2a2803b10364fca79cd0ad218609a479c5517a4521dd29bad3751a8d545638083ceaa23099c7b0550f995a1d1c6e45239a4722cac2cf8b30a47316942d18dac811704c404551eba3d63d547bf82671ec947ae8f5827f04e644ba8f5d14b04d2466a1b7c06524720dbc8f547ef887a1fba9edc35707e64f6aa86c9311d75542e3c7866b0fa616f43419325120624142fb925b0bb21f7c3ed84010a72226aa84c4690d2e252c99381b91c5553461ee8476a97711ac403493591e624d2386c70d09b540063a69000a8df1d4c3ce87f4a3f310ac8fc5437902242caa05d3bd0f2a51ba167c447059d3bfe3458efea4db115c9364d7b82aa35ea146c189051924a614d8928a3671094017874108320b7a7efc43529a114067ef85008d4b10c43525195888a50da2f5c7b30bd5462e03d94ba9f8b10d43ef4fb58d3226527bbc1bb02f13db600c800f01c504b60c3812c932b26544c2498b931646541378f7693170a144c54f279eda462c13991b29dab03aca054e6781d6399a6d5c07b09c104c600c800f01b5047e7e2811f1e4e04c47da456b8ad636aa092ced5024a3c9c09f90149c07380c261550788861fd2a81c6a3265211f2a80c0210026037aa7ec23329f9394621f82db1ca20b7aa7fc67f0fe94e0e21b93829eb7) (q (ReplayFast.packedGroup 6 0x265436586c30e4a03a44e681ed01e5265600b8994939b189c15489cc93e3005c318899581d226524f5d47f23e9277608394e891b3238c46646d58a861b0c36a82012aea23624e6c68f05b92726229885a8ad319949e944a3885e1e9a250c68f100907b625184a10d5e1ab40f644a78946129cab542dd9016201423393728053119c405401f94a2005e4d7801f00521b4436180cd29224fb43ad801f00520d1436180170ad20b741fb824a8b131a5c4b3401f92fa03a44d7801f13922a7c111802581d2276200fc2a90052009400f810f0aa2272454f954b094649442da9015220e162487a494f88b6253a4ddc3f12601266e22e833f25352616864911d05e6406a4c0c0cd05b1259e4089320929f0fc427f481b8f1e3f12403cacb04d20a0c8d6456faa9e42fa252c28b05023d6201bc037094a09e413e8265233112964cd82671df112061fb906e8053005c3618249090212944e480e9103626bc21d872b2b0a00a48378a9f135e1b2c3618727002e09242da867d2b1611fc349817b0ade07949d84029890203a401486cb0552007c01283f527ee201c246810f0641206e41b881107ea201a074c2a913de1a5ca01402993922a7c36586c30e4e118400b824909021b44014801f004a0a741a580e92b22206c4a79348903707cc21d89dc8adf26043328985137512062b78481091a121424584a502b655e2240c01f0052005c012856f068603a4252815b0d8609242308ee900521b5477b82e907ea0fdc1b084808adf15bc921880785521184405958f0f871184403456f902212942c889c9153e15bc2d487c314e627ec4858aa68adf259c2b747c393922a7c34286832b1a1acc53c456f894a27242d744a58f86128425184a5012a206c29144a58f8615bc36886c3094a128475594f90eba10ec1548461102256b440347c394c22734a9987c32b3d27362b789cd1d56079452d49cd8ade259ea4889ae8f87272454f859915011a0621d884c8adf272454f856f12ce1f0c36886c30ebe1a042b784a309424874904922b09d22982340c7c30ade5504530801f002e567c34080968f8754cc2b7c6c3002e15bc3e1824900c91f0e36886c30ebe15bc3e189cd10221f0e25084a31036148c36886c30ebe15bc36a954113d648ac3e192330c5e1e8a3e1c7c90f86479c004848d14ee471c13891a4939b005c250802524ca48dc071920d139a3fe24f5c6d10d861d7cab1481b8d961b0c39346e18dc2206a2b7c9c90add273615589f093930aa431c44818902121c1a18a46938b13b427c8f84936b03442b84971aa861d6a2c4c5891392281c07589709337462413591b6930f0fd48b7496792ce299c2cf8a5c92cf16542cc8a5692c7088c8864955a28223768be82712265236625084a7032a55b2400cf912b623e722b2c1072a750aa62b28a9f0552552c1548591100226bc25284a12b0120062b28a9f2a5a0aa22b2c2a90aca1b2c361863114c21c94a9b41ed83da3c9a2b2c5650aef54e44d7456585521b443618a9f0aca15dc46c954b2afa200246ccef10fd2559a400ca9f2a963ed4340d5a510220be22bbca9f0b22129425094fb2a5915bea968a9e8acb2a7c15485910da21b0c4d785650eba258c3ad45658552164425284a129f254b2154c4a5094256644cd8565055223642b78801153e26544aa81f324ca23744b38681130e033c2bb498794aa199434d890524b627144da890b044a27aa46ed26514aa56144aa867d0cf22714aa08a15248a1e3c4e648018d961b0c25184a12a721a3c40086310e4a03cc46e866f0d56550490e920909d248aa46ec017004a568c35880db0b56038a400c6712a8a10643f9456f935e0aa42b295990d86129436a84a124ca237433e85770ade562c06788011b76146c31787a3130d28865108a2e930f448c88a87c322412376932954122352366ab382a98aca266cacc87fd05521ab4ad589ae8553007c00b80251de2259c0f9804311b2038caa082a9101e2a7c4ca86a3121e22ac52889d908a63c5c4c348d983e63bc425284a125a215bc357899511ba29822b2d5990e8256a42b287fd005e259a2b2d5990da21b0c3ae95a91de21d7c4cd84a5094256cc54f8fcd0aca15c488680cf1f69159636886c30eba1d7c46c8565255626545218a609f9b266cacc86d10d861d74ad4875f1de256cc54f801f004a255474d910d12ce15946dd8fcd0a3a043c7a3901d023625f2ad9c741005e5512ad8c4e91f5556a636886c32b521d7aad1c6d10d861d7425284a112ce15dcaa08042aac7550491b499b933626baaa0d541154d4b4600b84a5094200942b785770b52036a4cdd5990da21b0c25284a113364b44a7c958b0eba1ff438195b510d2414a968d53908761184acc84a3002e129c01292d10e5618cc349956301be07f40ed81e70c3a1fdc248556388761b4436587750d26128c253933d295a1fdcab152d193364b4436586c30946128404a87270a454b464cd9599002e009406f843b0d961b0c25184a10e4e148c0f281fc933754e454f81f30da21b2c3ba92d12b16259caaa899b0b6a568cac6869b120a496cacc86792a722a7ca468aa72a8228849a852d18da21b2c3ba9539087607cc23080290daa1ff49688343060616d42138869239e0d82968c7fd25a156664d79599088a118436886cb0eea0cfc0f9829313bb109c01486d5109a) (ReplayFast.packedGroup 6 0x28e40198c21029a089c58a80c7017620d49f44c8588d2041c10b414d806630840a68cc92b4232146b98d75006630840568b151ad216744a580e7297132164f08d57190a0cf458a4c85806630840a695a1199105364f08d57029a0cd41968b15019a32120a6cfb51ac23f3458a8033184235cc6ba894b1ad205340a5859521a13f367da8d6113c2355c2288033184202b46b98d751472168c34b846d12964c9c0738049028647d44278d79114e4bfa7dac2e50066308406780c31e4f1a5caab40339ae635d44f08d57044a3c9c33f867d1af235848178b15019a32143a380331ad13c9e7e68f27162a033c6b089e11aae32146b98d75044a114c7da890f1156565a7dacd731aea198c34389e11aae08947da4f27990a27846ab833b085a35cc6ba822508a63c9c23d4fcd9ae635d49288d610cc620bc7e68b14a05f35cc6ba86631f9b27846ab82252a3635a277cc4691df13ece9de8d6c9e4f228492a8a631ad1383e92b924e9ae735cc6bc862d1472383c610846d1b75383e0e88d6d0892383c58a89e11aae0884a6d880f0b22499469086312a4235846ad84ab21e535ce3168d6d13c2355c26e894311c61e3c334867329be189c6868d731d5649e43d6817b08fe1a3c793902e9f0b0cb449f4e0f9c1e18b46b64e0fa9be34343398f270d1e1ac4318862714ee35a42c88d5b1ae635842938689099a12ac2de87930cce176446f88d311ae162c70786069de31a4441a8103043127867e68c2113c22c5477894910e5635b47d98a39298220446ba8d791f0a033426a83450bf6059c686859123074ef495a93249f0b35e46b08c851f0a242a749c535113527863958d6d1f663f3461094c1102235d46bc86870cc2088c3c789e10d3e3a4c64249e19af235d47e68c210d0e2a04482925b277a34343c7936526a20fec230874113c22c5442d8d6893c310ec066834503fa2784ad34fb39db2079c8c18ed90e5635b41fb8d0d0f2647d43b181e91f65460e76c872b1ada0fdc6868793236e0f6c7e68c210876471c8fa847f26f635e4339867d277a35d44a1822310522c543e880cd05060e8c8c151c783ce3b628dbced908761cac1fb8d6d1a1a1e4c890876329d649948fa81d127de1bbc0f190bf0e4e3d1c1419114a30735846428d790ec21d1c8c151999b5a20228c4c0ff002d3f3651c8fcd103f10ec3399217103e11fa7e6cfcd1ae945ee8bd869a831b4974592818ca20f1a0c5404fcd887608043598d6d1ae6441c3308683120a1a6c7e68b15292235a48bdc5951ac13f3621d82010d6635b46b986610d06441c4828fcd0d35441e92d85f7087608046b6866108be28e48838d79277a34349348869192e19246b0925d264e521c0508c850e7e20d2883c43b040235b43598d730b7a0c948fa8d0d02f61e4c2ee50db8f761edc36c506fa6521a7a40fd09d0092207a829c42f289e11ea7e6c59d1ad100ce32f86730cfe19f46ba8d791ac21654342842f00650aa6149831d251e0aa416c4fbd8d1e204c23088089f6b1a847c2c5951ad13c9e51c880f10261a3c6bc8d57085e19a43ca93bd07d6250c4a2894911c621dc4558f27184211b499392df164a538c0dc8d7324f205ec5d18613253e321416e80a1162a00ac19d8bb128b2358420388c09e4f19a421784532a0a51641108ba3162a4d9c19b8c849df31a4496f8017264d3bc63468d689d97110c3f84eb18d1e19c44048dad10153aae3c883eb2a193a1e4718862811b024c046802a8093028402480169d034974715c413040536ee3388691089211fc90b81d125be4c9c05080169b5b1c443f9873513b12a9e03b92e4953f442c80d81271e892a06330869e94f316f4341860894ef19bc2d586b094e71c54184885d04b9299e69a87c094c301342b584c90dea1fd252ec737014a14c200bc01722f5295e00b95289353005c4d44a55802e54220a0c0170281294600b8e86946f005c51b4a47802e510a177c01705dd249600b89248397005c0e54835802e20d2521c017263d277e00b89de947f005c7154a3b802e3ac207ec01701f928be00b8e80831b005c0c64501802e1402433c01710cd184e00b8612839b005c0e64a21802e4b4a50ac01729dd02f600b80bc940f005ca1f44d5802e13524fdc017270d27c600b933293b3005c98c46d9802e1b62015c0170055273601a84eb1d9526be87b90fd0f92436a499c04f1265268e2de898f8cd2502a4bec0470985212e1a080968dab352c63d87471a5d1b4661e843517d51b0e2ce924c8aef11847de456d8842105c1cc44a78136212a065c017017e032a16ec017018e4c32154c0170de6219a07cc01701f201820f6c77b254503a6a938dac8123167c2ca8db0804b43bc2eb9116803f0fa419b847c802f03a44ec801f08a615dc54f801712fa216c5404017935e1b4436186d52afe0094324882f24d21d7c829801708921fd200bc57720a607b400b881714424482012c0250aee005c1549555102e0b72012c091003e0f940124091812228ea012c6930c4615b401289a3034e129c3d68577153e07b4343869f121e22ac48388291206222400f8453012217fc23c847d0f9e0ff421782710762263caaa8a3e934715dc54f81ed139a007a2b6c577153e15b4ac589a2939b114c15b499587de1c9619e847c8d970cec78b41ed83da54e454f80e9003e08944ec41ed93e2))) (q (ReplayFast.packedGroup 6 0x1d444b445078a0e41a2690c1f51cf52e2e3e98fde949311545c54a35880a3bea511c4452701282e235902293fb502470149d1844a507a1ffc22507fd230621a88c085e3115417845eb844a17aa4dec4471cd91bee39686fa85371a4c987829b21b526de349843d08c2259e408919912cd26c61f5830a933b112445d875901b238c41cb88c493230faca81498d832a38c24c4c4530d95261640b90b293074f9c8c4894a9303391c64c4975ab2a1a7a4afc80f1d6125562238759277d18964fc862508720ca4a7e8741005e254611b82392b0d18963128a4d0662283a312c95113f21894526495193f20cf44bc8329046608dc4d5894d888a2602432c727046a25543fd919304d6472a3fdc26504fa46b2030cfc300c1043e36986cd1dc904364bc88651356281417c810f0232043423689508aab0f741aa934e821b1fec4d58a05021a0cd41d6c46b141d053694390c8821b26ac95580ad140a1554216810d1c8626aa086c9ab255602b4502844d0892043c08c8a7d0b3a05341d689b124a204347624555889a11ec45088a724aa213c2368a7d089a1554531846b136d219617c8a4c8ff7043c36686d70d8a1b4c43543ada556046436986c5075a3bcc690875e8c4b117419f8fc285f31184408843d05f24a422aac59d1dc10eb693289908753284423e420d93fa2752087c10f08923f1c36286d729be4b32088c68f1015043ea0a868f101e260c08886cd0dae253408784470a06189c3e0410f841a1a3c4078983022219c436686c50dae1fc43d4810f0c3e5382106c68f101e260ca6d8119022219c436682370dae110c3f994cf129a043c20f8a670c4a18442aa85b2821f00740118119021e08dc11c8427133a38ea088d4db0232044435793f50c324302086d17b0ffe12141948951046a0074011881708d61fec233810d13aa0ea45248a0b146a25d44c280eb07ca02bc71e900f14460eb410643a992f221941d48a4c90cb167453e43a98752262495580ad23190ea63438235130a03ac432830b201e02b41d492ab131925464af89bd12a2089c4e8495fa36e0894111895ea36f29241108974a31b25e45078865854e03ac432517b882608dc119917b05c203344d5517b93561d6e36986c527da49443ad50c7891a432a508c3eb07ca2842860c6cd0dae4ee43e093f4a15b19a43c7950ca1531994112842f07d649ac4565097844a19948179087a56a3d32817c6651d753d660fa8f589dbf06bc76f50138d0e4006332869e9f8f203c3814f678f9a50ec23e4f5988da4a42721c46d140938fe33f956e854f1a1c1118e6681c70a449a6406188c20182059c9e313f101861538a05002a008c00e8237047210f4213806101c63f1c11a8233016600bc21e864f0e821fd400e80610cb6055c9e794fa854f3f340f482a693c72a8c3a38a6e854f390c8009013086e3d9c11a823313c638fc1538f5904de44ca809c493200308dc11c9001084e08cc11a80b2a00312247e6c233046a00dc515c6cd0d8a1c9a50eca2b0f222872721c02f2522390c21b8fc11ecf1b1436b87a5046a08ccaad8f67232209a47b94e4383d2390a4aac23504662552721c235046600dc36686c51c853f1e00a801d004607cc06d80609f8708dc11c843929fa46342134fc1944e1e445514f6784f609947b34f39928a252443b88ab210e101c23b4ed78e8e4912088c691003a008c941932708d204424c1c6d30d9a202476b8804929b04644a689829dcb56843ba80e493fb27f44bc4ed788d61dd273ac6d300461a9ca334991802a008c06d83c1212d25364c88221129928160f98449252127f607580ed1409278e4f1879113f9140e4fc8e750a06046400a802306723b5c06d81f31dca404c1a84ee59f9a3b9276bc23504663f047e182671f8d39d628181191cea388419c8f3920020d4273ac119002a008c06d8e7506720d4479c4e7583e6404a185c30b08f92a3673a82ab008526764c180ed133928ae5158793151928763c78a1c8a07140c76b501388b610ec9484ed793f20ce476b8f391dc93b5e7148ed702320fd41a8500188b6121c9484f39846a430411990ab04d207a479b4ee5846a08cc85690c304ca4332281c23504720f6c2818119002a007411982351dca025c05680231e72046400a801d046608d477280970046099c14090c70a3e4314090810f201d3f3611a823328d6430279cd0a904ea42d428f8065021e4a4a76bc0ad023208d400a801d0466008c76b8f39012e147c08790129f6b28fc4a54fb396563bc62d2859916693ab6a918ae89af319945f0486791ce2242191c32310ce0c726b9c59d188905160a288510d412b3e5678595159935b62ca8b349ad306bc1f087b308ae498a5dbcbb70421332600c800f1de127861ab83f30739190e2a486430bb5200e22983351006399a14dc29b200100ce4f08d571ae635d46b48d6d162a089c0198c212a3619946648d7880673ab46b48d731aea35b458a89e11aae089c01986c30cca4a846bc4ead8066241492d8c971a1a4aac64c8eac9adb35cc6ba8d690d0a00cc4f08d571472325c9558c991a1a35e46b68665277a251c4738fb3044a308434b846d12964c9c07f8835176245ea7d9c033192e343464c8d6d255635e49de894711ce35cc6ba8d690d0a2a02756cfb31af1332601992aa829b298c2ce8eac806735cc6ba89e11aae) (q (ReplayFast.packedGroup 6 0x19ec3fa4035a88a53344024007847e2942000c11b21e2001c889800109ca13a427984f721fe442c7a2803521ae4f542bf814c806b001c889811b21e2000427b86fd1e8900165489326800300040048035000a3d1201ac0392192001c8898e9905120a2c14190d721ca016485e4005800e444c0318001001200e4864806f006a001488e800722263a64271813b0de6011442190d71f96092c40c82d305820a1c38d90e521fe38e442e83c718c20c5c80d4039800e444c13b826b04e23d1485e84e321ad00160039113000a435c01c90c904ee09ac7a284e3217900e600290d7000e444c74c805d00b2415c85e82831e89001600391131d320a24138827d050e3d1486490bd21ca011416982608003001c889811b21e2001486b828904e209f41438f45219242f487280011f9620fc370901b00ce4472000c0351d320b44130911d0002142c87f4001806a000428e910a8003001c889811b000243c2002c00722260014864827704ea0e347a24005806a046c87880072226001485e82831e8a415c285851d223a43fc000910a800b00d402e811b21e2001c88986df1d3200e44a0911d0e6230740258fcb0076151445988b5116e246c42b82530e920a7c002405d800e444c87286dd046100e60039113023643c474c8019001e01d4037807d20363d1487f828b21ca423402e82c705723f2c539803900750176846824504920dfc35e86bf2562097414e885c80b31bcc1648059048e0044007838b06fe03c495886c7053a217412d403580ba3d1408d90f100be4aec04c911f006a002401d8fcb000e444c145828321ca0e3c85e40358132447c0039113023643c402e8f45006a017c95d80f70a6635342e78087224502660039113023643c402f92bb0f92180c87281e720c5021e3f282e280bf01747a280072226046c8788e99117a021c86b828b04ee0a0c39090e5219242f49ea90ff00be026c88e84b1013200640079445211a446442e409b9d3206cc2be901b22160c1c0a98075103a307204cc00722260c2413b90c8810f01747a2800708e10176003911300ba018e85e82810719017604390ff00ba4324003911300c61bf486b4063a04e011408d90f11af61db40ad8fcb2036018c88540878ed60176003911304ea0e3201cd0312239001e00393051e89001e00390c90df2001c86486ed125643fc01c826f21ad00e637680072192017408d90f11c4a24ec7e5910b02663994116911c800f24ec8858007010e00e48728f4504fe419485e4087a2163d1409f8a9f2256435a01cc0071e8a44e4842805b023643c427a839520c600f404388312576180c04c4007823643c41ca9063007a3a6441e806f217a4c1c17283671f96001c80d809b036a442c29f81210272435c82b911d007202dc15580090d6a139428684a721fd00e629f86e5108a210448e88b30e9600e407d8008827309e41c6400786ce3f2c08d90f11d3220f485e86e500de1c3c1ca90632256019c86b911d000e442c28f9339001215149f9891d116e244425b911e800f0a9408d90f10272001c1dc436780de01041de8397029214841b343bd8a3e02e21cbd01b00de442c1cb83b989be43fa1cbc1e91d3220f485e839520c61c3c87283970a42244488f4397823643c42738603115e09e49a590d70366415c88e4395897624ec885811b21e23a64040803509ea076c842805b072a42f4499839700ea447c54f86e3010e20c495d84b30a7a14fc004813b1f950e5649d910b01021c3c74c827f21ca09ec86b912b20360e5412e83bd0772448c23a8fd51b6912ee0f28f448133026488f422d8afa08b21cac127023643c427a8309223a16041ca8eaf00110e5629e8ea71e11046e08d878b072a12ec28b8f448977046c25d878ba796444a25dc4bb02360a0c2f99137217912ee1ca811b09760a0c85e908f0516439237cc269217912c6144894121ad0e5608d9099223e1f2487281e70237504488984b121ae046c872839505160a0413a8f45217a432402393cf0df242c4124824b00de0b1442593db18c10e5608d90e52822444c28b8230823712c486b94112226418c74c878b219207a47a2878d006242f402986f9211a454460e890d049243fc03a8fcb057213c480d8a7302360e523c6c1e91e8a504414191128f175044889827703d23d123b5d3d5219112c6a08911309621bf6143838c89633d14a0884718512444a1cac47122390e360f490e48017011c04b4005800a418c005911f1c3e4bcc1ca838721ca0584118c28b1e89002e01e86fd0dbe12643c7878b0f221aec0058182800b0e5c91f911f071a1f2487240018a7a1cc437e84f30dbe12642be876b000208c401f84b1117a001401e90bd0f1a418c1cb911e8ed715f439888af123e1daa36ed057223a439414090bd008a138c00485170a3a43c4885853d0f92447c1cb9007072a0e1c8318161007a0a7c11892b70db93b8600792e48beb02942ab92708abb19e40f985c30cba47d4955855d0bea3b7a498c6650f2224c44564edf889253fa715c219042e1924715455f898a131c2af855326d13b0e21c933c9d6344b40324e7b9e662412736c3eb12e9390e2fd919481d3115c76f4091812203a271ec1f51d8512de01e84b68dbb1b7412949f389e627ca6ddca051b7526ee22d89ba9c07110ca954ba38cf651ba52ec033174515762ae8a5c92d3) (ReplayFast.packedGroup 6 0x1b6237ed4db0df91dae357952522011d9e3188a5e8eb71e8445d4749835e23f498e86088b37166c3a4474b809a0452312c9db0c4a2a0a3a4c4530c490bbe2229147018211fc06982ee8e63126424f93bd0e431e549ad462581da189223ac47522851be637c89ac8e374fa44eb46fd8c5a1b6237cc62d0ce614cca6f86f90db225ec2248fc7101e4d9ca3c46f98c62189ca6f853315261b642f28a290892275c28682212aba2972372c79107d619aca2c46e1a012176a36fc54711b217622f2c80f29b603949fa87110b66545c39a80e50e761b3c23693e927ea1a440fa867129e61fb493d86190bca1732174c46b05d11b7647988a88db32a942908a888daf0d5c1f988488da70cd449f46cd88ea23b430446c5a90e1d1c35ac945119e153a32dc815087a117c84e81e10921189624d849d0d1a4b841094613893612742cb858c8c072914a4289928b0310bca82457f8f1e3c2a2bec89b1e3115865448195135915163358a708a43126424f878f0cd24d6c26e45038cd2140a28fc78f0cd21762286c46705d1140e24c849f093a1f4c3c784e3a68e23da26fc4df01de03ac62244df99de03b460144d5846a087a25dc2bf01bd12ce0578b42896347bc7d582732359129e253921309d6489a253c4f709e24812241c3572ac1083e076822329ae083a17ac45504a20ccc17a4475893a127c44b4471885e259475d444d98322c2c1118d54878f19c43fa43bd85ae30c405543b9830a0b5a1d6c56128110ea63ec83630f221d8c8714397902e44320d0c32f0522068443c88c0802b118421e867b00290e562228202864f0a4c193438f88364a521c6d3ed29ba50c4932438b820e0c8200ac01512cd0dfe00a89b68537005414d4367802a260a024c01500910c5e00a8cc8811b005404642f9802a436a179c0151b590bbe00a8ef885d300544af42e3802a3ed20c6c01503190b7600a881e85af005416e40cb802a032a00bc015002d0b4e00a8a5685a300544d442c1802a29520a0c01502810a9600a82d6854700541774279802a2492130c0151d51072e00a81ca84a7005441a4239802a290a11bc01513bd08d600a8a3e846700545174231802a34820e6c015039908b600a8a20841b005450a40bd802a02f20d9c015140d053600a84d4827700543094139802a27c2087c01513b103ee00a86d88057005401540618ece1fc200ac061002a3f32030ca2b046608d400a8061021e07a47174061949a03ec00a848300c104a60fe81ff082604463249326821f0cdc31240fb802a1b34362886481b7199434285992b2502ce2d4816680bf1ecc0004059829e252a013cfe70047008c8d482691f4d008e141826b1ec9007622084d2802b005400e812900bd007607d801580b200541a286c50da600743ae89f90686283c53e86cd0eea08cc0ad814f02aa008c01380b3021e160492082ab230902ce02c815502b600541a286c50da600743ae848b090a017c06d865b005e15d4059410fa0aa0aac819405f80be0052013c05902aa053c00a80271f76387402fc48b090a4a42013c6d30d9a016400a83430eea283c1a289f90d8a00743ae815b029e05540118a7d01ea16044ea90031c6e117c2459290804708d4119806500460aac7dc8ff705e63f72011d231234a0bcc823401d85f200564d58015140a0eb402c8a7d003a005450284491eb22754226867f149a0ca4927925511423c5c41789f8803b0054526801d153626ac1128a0508da275200ec139002b016436986cd0d8a005411b801d0dae08cc011802700be21ac4d5936706921d744fc846b2452291c0888a271f8208f43d2917e80bf009c5268699044a043c4ea4027804e017a090ce0f2669044605986c50da61d7408889ab0b4e04ea02fc6cd0d8a1c9c40b8120804f016401386d700be203c33894db0c5a3a6c31385cd1ce9017e02c86d30d8a1b5c4d594df00be18b43d2875d143a04ec059911682771b1400a85ab26f218c4263413980b2203ca6d815b01f5043e02c8817021d017e3ad805e82674a34963922f09ee3e9202fc2370466033402f4129846a08cc51582e8824308d4119812081f71b343628233046a1c9c07d4121a17e046e88a826b219504464fc8a9b13c627541128a4d292226aa086c435290e1d1c9d640fb900e2b2c899827722f9036e327929081371a1c40140998cca1b0a03ec43f1a6901664bc810d06522a8c02c807d149a089c1108a9b13562754a6f93b9144e28e4508844f24fa18b45434059821a2a8c02c842f022101660868aa312f20ca407d8a9b013629344d5867300b211fc0bd809924a229bc335895929be289a04cc329021a25e404d8a4d00b20d3404c89aa80b326ac55187d30da61b1436b8233088211145138fc10f4a1d7428189f91d2a42ec88b8a3905460ea422780588137026c21d89aa8137043436986cd0d8a1b5c4a881f5083e036c19f8129041a026a06dc1f30da61b1400a823300461d7406d89f9151a388207dc0fb0223293403ec07d135503ee0868aa30cca25e419480fb08f622a447386c314f903ee237869908a2114c5078e7d13a902660f9809881ef11ac08840f19286252444188ab290102de2028476813738ec94840998d9a1b1436b823908d603f2043c3ed229d01f621d81f312a1018e1f5945880bf1114170405d8cca414a02cc35526b100ee23492da8073)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dec0d381af147a1a041fa815503d50aae24c849f093a05ec0c985db0dc228b447288e90806103c46788870d9a1e4c303854705560dea46ac6cb1062126424f92ab23ea0bac0bd83b90bb6235446f456186ce11d4547856123e9235634581ef093e126c24e88d71136189430448c188ea230454793ed13e92306365883108ea1a2c0f78499093e126c46092ab23ea0bac0bd83b90bb61b84312930b11bd230624c849f13fe05341a280cd0d0205749bd8a3d01ce05ec9368e870bb513f61b386cb106211d434581ef0932126c27e88d5088a03349f681fd151e294c0bd8191044a230437048d583de12644f489ff13ea08948fa82eb02f63a0c37048318cc2198c53444fd86ce1b2c23a868b09fa237c481883114ea294c11286cd0d3920c624c849f23ea05ec2ed8603044a1a7a27ec6cb08ea1a2c0f78499093e126c24e88d71136182427e8831148229d411282eb1d0513f624c849b2556294c1128e831d12388c89b84fd1cee50241558e909063126424d80c7106247d4529822511833a0c744884189fa130a418c0ad02f60ee431282eb0d9a181c54746cd8b2a2a0a312c49909361892365c4750d1607bc2c58499093e126c24e8aa1150a29b495591f505d6199c1dc817b0bb6237c46b889b0c1218967418eeb041201dc72644758d1607bc2c58499093e12743e9862524d2325c2fd865f015a226c23a86cd119224f43d681a7035e1b2c40f87c913ee20c4536481f893212744f4883114811f263e988408d97253c518948713cd18963ec87d30d1607bc24f849d09c65004365889b0d9a237c49e81af0a3e287c2198a330d020d14a8787e089c7162c54284e314490d9e2c5867d0c4a169ca4880cf24d2080c95594d317621054209818509920d9c4e98aa1103e2a1451281ef09c50d9e0bd87c9103a0d9a264c203082621ac10b8e81037e1324129486b820603fc015481d893e272c4c789b886cf0d9c4ed47c98d0605ec2ff8499093607bc3658a8f14a61b841128e831d121d2427e81db03ce545451e46cb83de1f4c3328841118118963e4886b0d061b2c395881d0c4a1f4c332886510822582432c1ef093a127c33287d304461dba312c81d040e1b2c395886b12fe294c111845315061674312481d8d96219440e89da90cb1b2c4c6872b10d61a0c432881d137e26cc21788d890cb254c40ecbb110ca3262365c86b0d06207446a86cb12e621a4478c8b312b51b2e4358683103a235433e86cb139621a49288bb1143e27d421988d9148a219495348d98cca1f4c24f849d044e0cec3b7840926551b2e4358683103a235433286830cfa126424f849b093a49444348bb10d9622cc50989b90d6e4a9c0bd80c311b2286a365c6650fa6127c24e822720021cc43b7890f13ca102445586ca91ab19f44ed8a8f12fe21a43309251145a27fc21888d5147a23c4529822706765362478cbb10cc219f424c849f0936127435b92a702f6030c54188d98bb6094c2ce88df0c8e234c073858c91ab198424c849f09361274a748a8301ce16742c688d5105617dc48485db0d3a05ec11386b714a5207643588d9151e20744bf4749893e126c3a4481d844619840f7868311e2102c40e890324aa298c541481d903a1a72478c6610d06127c24e876e91b307bc341886911b2088c4b984e312b5236624e849f0fa619943b748c1948a138c509486b8b1625dc550881f10d6274c0f788c1150a138c4348a249183162c395898d149627dc19d845304423c5c450925514c629ea435c81f0b1621a45d8886b144922de2348235042d22ce334873090d7162c24f849b0d2e11b49f482c1034e391c3048c9911da551c542481f8b161a2453d44e38fa6126424f849d0cd21e5427147c9903e1f22370c499093e127433086e0903f1cac8fa817b10d61a0c24c849f09362a2433085db11be17dc46b8905273a4c943d9881f12ba22be1fa883690d7162caac89768f931e34527948510d61f24544486b844a089c95581d112a62196061884b84a64fa23e4c6830932127c3308a810f92100448287c52911210624f849d03de08943b74401893e127434f88411206100c200889a908b199484388ac9083127c24e89750812102c3b7483f902a272a41ac8350d3520f622f8110906b566c2a448318e8e153a38dc6630cca1c6a40fc59d14fd06364ed8a530d2e063240ec59d150520663b589ca8de31a5c00a44c98ca60ef20c6c43b08be0632175c4490cfe298471f805105d613243788ede902b117c08886b6900f16544e347ed82f6534a3e4c49f09364e7447591068f1b162c54e45218b161484525478b84a20ed23b6c58b13a61dae9f4859ba55647d4024894a8b17166c313858b29822692303c499093e12743b5458b8b3653042cd86390eca181c7de87ad0b16267a303c6310c0e16442cd91690ce6265a303c5910b3645a4339866f1332164c4cf458b893e126c24e86890b1623c43034475893e126c23a400d8d4e19cc35b923503e618e42fa800c8ed7199c3b3c54911b2176a38dca75292225fa28fc499093e147a1d6c3ad0db61fb237cc72b14d1166e2cd8a4e8d9b127c24d86cc8b37166c37c8a708dfb27942a189f48db3536c40794d48b371d9c37e85ab12f629fc36c876b0b361c6a3b5c6fd0c62126c3b586d98dfa16ac4bd89ad0d1e08845d889d7058211b47238dbb1932) (ReplayFast.packedGroup 6 0x2ec4171939a85db02b464c428d8402326420a8413018e02ec14642eba9a6033c33e8bb1030a1322094c12929ce06440c2886a80934aa402486b6855711149ef41298386538ca7381290836104c081847f27fe0b5a10fc0512132517476f418d8ad63b7a0c0c78d05d619845448475135a0bac0c082ed031a1a4c2ae41cd8d26170c23681cd13de087c30e862122c90636330866314ea2a3c541836708de1c6c155818c86cf2a0c52995650b4e276c4e4897e85d706044d682ed154a11d44d6867f06fe11d44d6840105d6089c11283672aca254a1b3c44929ba1dac4e182011396201c1b342eb88ea26b48fa817b2556112424c849f093a180cab28201030a176c4df88df03de1a1c111889b12c2537416b82eb038e18947374401949e100419289ac8803126c20086850d0e271c3b589ac89370fac514447583022a4a155c2230b3a03b4155882b12121a8a176c2ed1525103e342955085db1e3433287d3093e127420781ef0d0e0bb444c8947093611d428188ad09c629142a18a1289c7524437c94870dfa4b0c544449b8d0e219223ac2ed0d0e07bc4b08503087608044b9440faaca275a201c46d0f7e3b021bdd487065a4e321b3c663093212741b3936b0a910d9e24c849f119a238c4f542ed8d0e19943e442ab89361274342858c830326b42c5836705560bb41bd89770302521423a41818b1629b424f849b0806234c46b8a7b0d12184c30480e701da03bc0d389d303022832201c67f0b16126424e88c911be103c20184e2881f162c24c849f02f606542ed8a8486f70d9c15582ed081e47d41bd86830932127c0bd819508ea29a42ed85f7120a153c34d440f86ce0aac1bd868305da126424e85a30cc64aac056883486f70bb44b5856123ea05ec0ca897326d6181a176c37b0a8a103c17685210d0618d44b585610932127434d890b120a19e44ab46358d06151424c849d0c6a29042d1869b121624144f4867991961114a6585488c6b1a0c24f849b044e40042008903120a235c92d939d0f8a40ba290c2ed081e0dec2a2858b12ee29b42c58a4b0a422a1433c84030c6a1d1c96a89f68c6b126424e86b52635100e2c580ad0162081422289f685db103c1bd85450b16126424e937b015a0bb44bb8a6d0806138e31a85488807162c395840315090bb6207937b0e560dec2a287d309c60bb44b5950b0ac316544b742ed8a8a1f4c2b082ed0a9f167453242ed8d06127c24e82ed0a9e270a176c6b70c92126c24e881508be49740d380e705da29922b0c68326f602b424c849d0d95138e34180ad0932127c24d849d12e629a42d185491192235c44d860903de069c41f440f86f6151424c849d02f606540c984e30ac2103c056869d0d061b1453486cb8b4620d2362c69d0d06151424c849f0bb617dc48287310d36168c50b469d8b162a1453686070c6b165c53d44e3832606542c584e3032a064c31a819102f615143e98499093e126c24e86830d3a25cc52282270ede39fc4208e848d3b1a0c24c849f0bb617dc48287310d36168c4ad440f832606541bd8561081e18d653488b3142d15860c9819511e225ca207c193032a162c20784e38d8a2a12207d2a70c9206542a287d3093e127434185a3081e138c2a7c1ef04461c12271d50b1395103e22f81db264d0dee2c58499093e126c4bf8a751542168c341866306f605ec0ca8a8f0bb6181c46f85f7015a02c446b890513fe182434e8445034e089c111820314a620f44ed437b8b162a8433186830b46126424e837b26f6294c113869d120a232c2a480b113fe11140fe437b8b162a8433186830b46126424f849b093a02b42a488c91196235c48286090d3a069c113822314a620544ed42ab86ce162c155872b032a150ca4292d50402326420a8413018e02ec146837b0a8a29d43318aa086f702b42c58499093e12741bd8aa114da274c4fb87d303de1a2c3a3889b1192153a1bdc0ad093e1274341837b03de103c3e987c91136232440f440f8d0617fc52982250e9228f420784fd03d6052427144fd8376071416b44e393fe28b40ab8a59047a000a207c3db08010dee20789da851b0a344358253042d0aae1b382ab06f611d43b6881923ea4aac0bd80ad0932127c2ed88e5119e1dac4e188ff138d11d62c58831150a199c536437b8b160dec32f86350c7a500493484e315410dee1bd8191030a13f423a89da89fb0dec0c2819102f6126424f84fd0bb6237c46b840f0326162c2b086c5916628922b0c193030a06440bd849b14f2069c40e851f90d638aa27ec9cb08eb21ac4a5437b8b16127c24d837b150a2a3c4e58a690d06103c0fe8129088a069c4fa86092566521a1bdc58b08ea2a8453689d30a3e031c05d84fd06f6292a28fc58b0932127c64b81fd144a11143ca89f70bb24a2c41944fd8b16126424e80ad018e02ec066825313ee32143a38a0d0a9e21e4594447588ea276c53a84fd018e02ec42544fd893612740ff81fd0252192420981a724ba039c541859505d911d6341849f0936103c64b81fd088a11d44768609034e04a445989b888eb126424f85f724b617643ca8a17290e2792207c0ad018e02ec066884b093212744d986c51385100e46688e30a3d0dee129881485570d9c24c849f093607bc34584750d9620c427e88c10ac2235453a82ab26f602b41bd860911da232c47f8a8286f7)) (q (ReplayFast.packedGroup 6 0x18d459046b98b2a2c6a31ac2272aca088c61646078c7e263a1cac0c1015619341ca43038d3a048499d83030d321a7459f800d0782181c2da863486071a749fa80e50e22048422f81f5001a10f471486b9298e4bc43c1877d0fdd05be006869d02421c0c33f94c30dde1cac93487a90ef647d421e91cf02de4a9c0f9878708ba124c03083030f851e1e39c95868e6705bc8bc8edf0d8251d234ec1211022003231acb3f0d3a044c825449b8cfe126c19f82930cfe288a303c6071be1048631a8121167e36841108c52824304845ed46358c6a2f6a398c7930fa11c66076830a8c6b00342248635101e0ba46338731167d1be62ce86a28dcb034c01546359be2003459f86350446089c614876b175d1ad64278eec8c6b2f6c6d0800d0ed62cfc35a86351966314c6ef842d0e651ad6006899d1b421dac59f8c531bbe373c331951a8b37243c45592d88a931d543a780fa82431a5c236800d0b364c9a006cdf3167e003409085488c6b18d465941218242003419493d10d69048659f800d0242152619c8cb282432f6c6f88b3f0d6a4944303872b0a92176c3c681210ec616d488482231882312460886852305152659f86b50dca15241118c528dcb1be435a4549967e494439585490c0e314c34386a1120649547338cfc8d8b0f2c3c18718800b06e40c280048d6b003459f833d1b4118d619d8da0801b00346f945db82e60b020ebc6f523b5030e92f90ae801b030c0eb800d17b5075e06185db03ad180e05686a48bb72cfc2ed8da117b6537c6ef8c531a8603b434682211361176e6d082c10bb62ec45ed45db9b9e4ee46ef8e5d0bb6113c5cf82ef1905176e5ed94df05de1ad463b45498cd219ac6e242e3895615220ebc1d717b508ce31885b283af030c59f82330bb60d346d0822118a61a3ca6f93b908da4fa431a8b250372180c06a82e3253e1d8c09081d71fc204bc7b946038c06018c3358dce8d6b1b9464f4603997a34aca628c768bb71a3ca6f8673167e4b541ca8da104423d2c35a8c490aba3042119c0c30d1e537c59f8233069a176c1008c990826391c089869d2021176e3b1812121a908ce06194df25aa1d8c090834f21a9030e0618df082431e443c78d388187048423785db167e088c629812108de176c59f82230d8a1e1c5ed8b3f0186377c6598e5d1b9d048659f8233102a0484628822108a610bc301847a824320540908b3f05822f646ee8173176232c472e8dcc902b207c1198b3f044e205240fc121167e08cc113881724fd08ce09082330bb520768548d2a902b314c9ae89c083431a146ef4121967e068440a8cfb103a314411081211bb9207640a81a1167e2f6467d84510d2e4fa493081b91ae2207465894c51b9a21a417183e51a8249f46f3481d8d2e49846b8894b27d24b542a28de72726350240cc4bd0ae518d6228863482e711140b9481583422cfc1138817069e4362403ce551bf51e1e62982c10d762f6a119cb3f1b3e088c6148baf1b1e16741198c8d1cba3614370cbb1058108ce6148d8f0d0a08cc96a87871a311b162ed81a11be22f6c59f822318a62cfc11186c508be1a5c9f48b2503721b843dcc0d525511b869f481b91c522cfc21d845f26ba252c0f987b904a64e5c053937b192e1b8421347c98d960d823dcc72b03224dec05687b919e6338c632878f1216190443a47b99b9e531465946c58df2314a0d0c5db167e367c668822318522ebc3628c8d034236144348d191b1e1a142ce8f2700420b8c3c3d1831b2d1b162ed8b3f1b3e2ebc1118c2924a24b546c28d970b46363c34291831a324fa42a2894a8bb7176c6d08df117b61b14395878718a632cc6f486870e2d179634385e48f0f2cfc061935d0f0d1b163628bda8f1b0cfc9c146c5867e2cfc92886071d8906063628180818719f49548bb10d6e030c0c28253116d1e1e3b085b5220a373c3a38cb28edf199435092b5290d1cc6089869d20391bf623686971301176e37e8da10e62176c6f8476d90be493a2edc5db167d1a7634e8bff01de31023a4c28b1ed11cc622f86971c8e4aa45ed46edaa9a1bb4771471b96fe09445cf42c585720b142134717886a14820d0c1a11b1d1bf659f8df11b4233f46e786650b461bf462987058d0e20b415346fd967e33f4a628cb317b61be621c86f88ddb1bb40d546f9a7d206e422f8697164a252c71481f50d7615144fd8e47084e4dec370d1790d9b4eac365c6c90d9e55a235dc19101a64dea27dc4a909f50bbe33982ee8303060435d46c58302208a35ac45308a22ffa34ec0eb01da33aa33cd13f22e24a7a31ac44f198918ae1aa93e08c4b168c48546139c0e299a303c5a31b9d180e450925514c637722f2c6851881026e217809a8bb7314c67e86651da9162e9b690128ad711b40fa843d0b12204435c8dff283a4fd22b0c35726ad018e3c8806284b752f412d80790c8d15761f5927c8a9f40fc015400da62a48d433981f30d1e18e47de91690bea0034a52865c8a8b1cfc64b80a104a514869b292b51501140e0d3894e8993222443d844f0991138e388942689930cc41288ebc893f536c31885ab0bc9127638b92cf262201dc991449b887a52ca24cc4670f72203223ac5c90f0d1006229928086cf205c0b6421f885645620c6c449043e18ac0c68e3e81ab030c06a802a85e71fdc17942e38b4e4fa44a581bf1932) (q (ReplayFast.packedGroup 6 0x35f226cc2410f3e1bea238c0071642001c314811b2aca001c2ea8699022603bc759430d8b3a364a077c0ef08e2309208dc5a51af903be07680ef17ed00fe51d8533052610fc120875705b6170c17080c5217e139474d85ff061a0c2451b90cb09b2440438388bd257600fc879811b0af615ba2e1c43f24e91196349874f0eaa28ec17c930e8043192c47c40078042001c55e429589821bd44fe41cd8fee2542003c007118a07343ad85d50c420e220e6c007118a073445b87a11cd21d3c3aa869305f24c3c23a8236839b175434c81cd022621442da88d8839b1a540fa80070b8623144a582951cd219dc3a787551e92197417c80a903990a5634c80211296231421f881727ea03943dd8f49271e0d3c14a4403987e13746234265889e114466140078042175448d800717aa1984a8d8b5c800f09944628699080611a414981f5087e252c4868e610216042411a800701ae0b64170830f0eb2161a201c91b0d0a231401085d512ba2f54540890f115611f41ed83e508062972132c91b00421754705951b16ba246c2ea80211c161b0c462890f1156119434c859d004217544a585b5021638f4084800700ca11a4730823501ce10fc0fa82931c0e065c1328817100e0ca475285491ca1201e48788ab1212213c21f847d02860f6c0568e2684cb039418d830f234e09948e44465918a10fc01085d512ba11f41ed8965122611944038f0092cb0f9452e496191761e7c3cc891e92bf0ca4a5c495d866a2e0a4adc5a3178d255e3308bca92a719ec0a0495192d20be24a7c6850a4e16542c6493395022cea495c3352b5d24962ce8d36923f08dc14d48c58c52231248ec7bf07a9246e0108bce91ff2bf42cc8b00918b00844628abc91ef495c8fc48c58c460084462859d0b4a2ee2462c5d5004255945d988c511e719845ea48c596ba1a1ca8d84530d42243c45591f91719217e3328bb4903f19845d646f789d24402238c0eb199903ee06b80fa883b12fc06b8572872f195ca7d43958c2a183a1c4c2cf0d3216dc1cb403b852600ea167c59d1de236c20dec047262d06363c98aae8317062c0c684e92abd063687b84f71e79062e87490ed09e23cea07dc85f018a00aa010c623037a1b5c0e4846721661efc3498eb9031611140f985d50d32205c33f81d10c523ecc2db818d11fe0084167877505264c0c07d85491dbe1bdc462912907121b92167c1c90e2a0f540f3847e85872bb49278b1a837b06f41928629103d0a5605a93f1052e0b7a0dec6292aca062c2ea8fb308e21a8c483890f105222ac47b81bd0f5a1edc3dd85491dbe1e243e683e5164106f60f985d50316559423881d10d2619fc34c85b7031a23fc0108fb3037a111414a865d0b920d8448681130586203420e8395059e23ca486c293280d0b0e0e8844503e61dd4a758edf0e061ffc16142958a620a54054839491ff03643ac857291ef2c2c57c8ac710f3114c8fc447190ca11c4343869f10ca2414487925b115621e422988f723f22c2247bd36f1d7523ce222802b0dca0644102481f8d32494491c85d5102e207a238cac908e22b5a478cf7b232e09bc8da48e5966e165459948d58d7a1b0435f836126892326222847e91671a1ca0d460f93de4594991418b8c4623240c581bd838e06f4459418b919217540c581d12556036433f844514c21a642da885103e61a4c01086e5018214c41c4c65d059f47d434990eb0c52079c308860f03ca437487a8f3f09d6341475c85f926fa0f520e8c74f21f63b7a0c5c8c90316494442888d4831747d40c581d1255607cc149846b24de0e2476f82cf0eaa28ec28048d58baa235434c92510b6a044c46cc4df202923563b588c88e771cec0548530919b0cd460147c78f8e440a40fc81f2219232692888b78baa1a6442888b687b3019c1ec48c1a752347c3c78d16916f205c65348b38dca4aaa238cad1158e11c45624879963a2c8c9de8afa90eb2b4456484dd15ad0f661ab83d88ea31d5c3a880fa90bf217c01548658cca198459e47498e9212c226bc57109ae15d22eec78f0bb921462ce85a31b81200690389f31f0e47ea26ac46909a9051e3518851028d129e253880090bf27ec9e645cba7aa459494d40218042172c9734559867a1562420c90f115647e231ac1c70c691b9606086e4907f107459289fa907b16742d18d80906b19843318c3488e30f743ca84708bab20ac2ea8abc90630f9c9f0482da88a53342bb482b8baa55941118b5c903f18a42dc48158f1e1e4460747cb8b3e4c9231ac1bd0055175640a863524a2111434c872b0d762cbc40f9269064a064c1fb812d192e192c32480c1005618a40e381eb00d601c430e87ad2782106c92982c70b5e48e424080650f12175434d890710521f2a2eac6870d0a17523e5c7cd05021f2a40fc635281a18d440a872b167620545a28815160e2054928881f104735b4598481fa77a251c4739565102a2b543439324902b18d440a873f0a86494422295650d3249a4192819307ee04b464b864b0c920304314802b01e6071c2d281eb00de01c430e93c10836494c163872d0b721c8c03291a304ce479240ac635281a088cab28c5b04464944ab28c3b0c6a1cac1119565189a088cab28c15044655949de894711ce1df4622478793f6109a3bec6850b2a4c9231ad5650c6a1df41128ad48f071a142ca91828efb) (ReplayFast.packedGroup 6 0x351c6f581ef0d1a03d402b86670f2628346ba855506aa21fc442889524aa21ec04f88d10c8a1f543eb821505f6177c0d487690959283633f92691a8e52146f5879307d647d40bd92ab015a32dc67f832d0f0e51cc45187410bee3b7c92592c529d61dd447c8df0830f061c0cb802a940f19fc934948524ca51dc3814a05873e1f9446d49f19dde27c439344a78e5a129a2eec5bd0bb915f62de857c93ff08fc01549fd89ba4acc93b49fb866e0fbc23b43818d120e024fcc32902cd27de335878f1d2e4bdc3ed453583de1a2c2de853485c7199c293859305c51cde22981ef06aa264a1c8c81107211cd63b5836686430c8426d45518aa241ac9f288068c230d04947450d8ce207cc224868f0a1a203c7e392650dde1d7c39a873709421974308902885c344dc17049f594d642ba4f8c4470eaa1ba43fa4321954e1c4c9ea8320911f07cc222890c8b0322ac2c042f7911e0bda4f5d4f511f524c63d9893093b30a7481089d888cb119457744d18cca4c6a267c6651bad083e2ce820e8303133c268818091d71a6c47592768acf115c3d9856693d316746df439188c20e441c649e788764cf24f2c93d28c2250a4f1c8770569277e19a8b4493630cdc5f945098a12385a44cc69708da359a29ac53511311ce6a43894711ce26c21c6c43b08c207cc408926523ea4aac9d28837071a4fc439c87c3084e4e84a5042b9857215b24edd2f113dd276681489ee849b2f04777824c89b3165426c49d78ee641aa0e5c1cb27d1275614c89c093a7108420b839c83b3117c066882f068a4dec32495a703b24c9a4e5c1071f2632124e3c42d085631c23b7c5a30edd270e75691049383118c9bb49bf8b2a31124dcc101020a00aa4dbc42d168d25361a18293129926ce2078c0c932f03344cb49b18cc61a7a44fd2ef11590bde22a825105ed153633188e7113e15324d6c251047a44ca4d5c5a315e926a62ca8bce929b10ec066894d1bfa4dea472c5a311c9269633f837e933f1a1438b45058cc614124cdc0b1168d266662d948717e51f1e3e390dc90b316bc88647058d0a2162289c8110a25175641e85d48af727ec2bd411b8446046a264c2230e090f8e1f184c890b3198c54b4659807a2162284c65902321422167c2cf1f650e5630b839490472144411439387263b7204dc223013520ae1108e9c8607001c18146e3823220aa25bc6e3096d265e8b7829308ba0cfc8d984391c11264e1f58b8a930710b479c498188a62eda4bfc2252a39200e110880292f70894a8d4261889209824bcc45108a62fe24bbc45108a6300a4b9c665085e25d24b7c0f52a2525ae6c485951b2525a633189678cc23722257c66316f112b625784ad030125963428bfa80bb114402e4961921e257645587e292a31a14622491b9ab2521c63f48d98d0a1a1c61244d988b21362282c76f290e1d1c32092d688f3141423c405d865a1d1c02e47e388a20cb478b46218c422c6a3c3c42d1f091d461f2837b885e0dea38ac4dd256a1df232cccd5065e3242310cd951b02531464445d58d722c62284c509067631a2126d02d0e4d013e126804f009638fa288d3d91df90d7e3498eb90f7e1442003c0070baa18a41af426f8fc61234137435f8d321cb47d985b716561c8c88142a988b6562201ac693216600d213dc283228109be88190c504e2434203ad3ab0f0d001e0038075267623620e6c28904de46b207dc28904f645f2030d2650cfe018206bc4bd0a4503162528faa80c301842a4408388b64c0a03ac00711b2020c06b86b3067e0a4c21c80c5133601d49c48695039a15da062c8d9000e020c06b831b0f1a1acc22e833f052610e434987f727ca201c062863501f6196431083f507a903ee30e86290b95035e9af855108ba0cfc21c80d707ea0954424835f06ba03ec15440d7867e11742a8935f0e2a0a4c06b87510b923bf4a1181c712a1035e19f855126be1e3422e829308724a9416d80d7018a18d477e94230496006c4a8865911a9020e46c8083130e001a041c00711b20cfc041878d0d66117414984390baa1a64310891b27ca201c9c780c120d64e2431a807712a31a4c3fb861c92370cfc2a8935f0e2a3b3c2da81248fd31fa43a792e68a230c6c1ea4083805e020c3a0851091b318a446c49138c924f7247cc6931d7123c6143828b1edd236600388d90d66044a46cc699000e16dc2ea82cf25122362462c8ad189d1bde07586f68de723c479182850de51d268c991cb04d64502134c0650e923dec13491968e9309fca8844b189621d247c18277233d22f603288bd0502099c8d148bda3ca09ac8cb48b788662e4a403c33f052610e4a1a92a48fc7440c86e827521891d5e35e900c8e0f196431046fb84fe019237bc0ed19e107de0fb92e88de709b47b0469585be1bcc16c4621a572109a2bdc02b0dca02aa238c6650cc633a2232c5a319cd0e2694e87e28237114c19a8df7054d00fe37b9114800f001c5908471023623142ea846507820e2474d8693007e51ea2b7ccd5054e30b226cc0f5116511962ea811b0d32001c41e8ca68237001c590811b08e2001c46285d50d32205c4b08e69107a119431085b91d15046e003811b16410a5634a81c309a9046e23888c50d32205c4b086290d321754003811b0b6e205c3498471118a0a5474590eb08ca136451d930f0e5e185488190f509d2)))) (q (q (ReplayFast.packedGroup 6 0x69c714873d08a22f3c52e8b7117b606841f287b3085a11dc45088d70a7618345ea87cd8c5e2ef23e1c68317b51cf61968b7083431a0c0d043d98b52040c43580cb1031074e2368f0111f21efc0e983d8855b10b419682ac84f349a464b80c7017609e21d2c73d074a2bd239ec3a5044e1cf42b486a28e7b16746774569921e22ac4ca43a58ad20e9437ec76b172515a61d2856916122abc5809565001a0e9434286971c524fa47a58af9034e32643d989fd1605179e3d990ac8ad30e9411383350ad2243c455933508fa0f947148d0e8ad30e942b485e70cca198437e8d3e8bcf089c2378f4d2aca04822b4c22708de15a41818c6d125622a447385e70cca2e522f3c2270d862e322b4c683066a089c228856917290e962f383a5064a2af22f3c227066a0e94192857f07de540a2bfc59d179d13964798b71066a089c228842d26561a145e7448792c21a8a1d2cea107490fc67a49396874b0e9455e43cb865a4caa1d2cea1066a089c22883a506061a0c2b48be0874b0cd41138451224e11ec45488e7074a199404c857f179611bc113833508a2449c23d88a911ce0e943328f4d0c4604821d2c6f917a10c662078af08577239c88340d38326325c45f80d301821924129821921be07aa157c86929ee325a133cbb129a6134c0c284151d7e099a02bc1f508da03949fa894b00ae4fa214ec35508aa4bec2f3428b8f221f34496892f11ae496c708426b86aa10c4451826b11023f8a141cd69204a4b2a140cc99032a090213ac43b074509ae3e988a11146225492d87dc84c73c0c157402384c6008ca488bde84c736946a3826305e637d2131c02304ea49441f782750682098c135842b065211dc450834127d2252c0d380e71c522e041f18ba084eb098cad0834884d738a470642678056040481f426380460ca413383ef24fa098a133c45318ad098e6f585a717bd097e334857c84bb3f5c157420b882a098a0f1c013001e07520a9c309063101a60a9894a80af37fc15d402385e6015c1a283430ec24be4011806914b205540a7815b03c60694105937525f21d847ec806522b614fc6e941e394b2415c63088f926ea000a0d2c1a503c60a0413391a883c745d413a912e834b47b48a5826b233501a602b834503c648ec01182f30ec24be40218343023247ac983870f141209747228019074a0694245872d27f6139435f86e90dd60a741e5800904be0a0c13f8fad1f2e01a47984283a3e24784034909a84bf3d548b19095139a456a0d2ced903d60694317872c83c7008c1798057068a4be43b0834303c6091c12286bd001e097c13bc277050609d41458f64850746a41398fa683c7078c141827f05023e9a141cf7f050647b20f1d14b22ea0a2c7aa402380ae0d0c246802308c23ba436086bd0d7e1dd43e194b107ea1f02011c2f300ae0d141a1848d090e4be43b0802302aa056c04a81e316b64dec1f8922a8047010c23080230e7a009c12382450d7a1afc0088775053a4e843e1473d878621743e1873d26f9008e0218ed300463f9c12382450d821afc0088013139d28467bf91e709de478213bd1ed1efe09dc8cd4a0da1c23d0c13f90b693772fc411e8c1292a70044716491fa0da47da0a5c14b129523be6d2833119fd193e3278655141a27b2170d40905c11e763aa879d1dbd1a363468de0909b16f44778efe8ea7232c171474d83d602543194731a8e21cc2393c3451099192e5ad95708b8f07845e0427984a6192c32493270432106c081886b04f205e22e2c8f90dae188ca7590fb0ee915d60b081ea83130d740c485c68ad72084445883088eb464ca6691d287e32f145e6859317750bce1798da507222f7a1cdc3f106ae0e6c39393fb0e1626ea211c56b12950bce5088dd329ba2f7a151c5730aea12fc297802a85370a6c3a68753123e0be43cc8474853719eca83892912a61e7c3b9829a80732e8c33d87710ee60bcc11b82a3027217149c587fd007217f421183b6942b1d4c4a94a1385221f8c5019088942311bc2998056941f0ff48924a0d85e62022027c4490cfe524c02749dd9dfe4c7493649cb88360c8e210835b064525b630c81ea91a3149c67648858a4e0e023ebc18703d51f562bd83b88ed30d041498e428ea30fcc2aa42fb87e60bea02bc0571ba515ee1a082930ea1147e066886b0a3e06fc2bd4501832207fa120c4fd03d5015e02b8da48283111c14982db251e11ac73082410a021dcc3b88a3b0c9e05022aec6290b5d0f3e3d983e7035e3bfc956878a86cb25b41e7405780ae0d942ae83410526390c5ef455d99fe11446fa833117be4b0c2fd8deb0aba351a3a8c9dd08d2272a1dcc81706f90dee217866b28a10d9602b92f9196e0d94ad08c5708a637d4335842d2636252445589fa86cb015c65b8cff06ca315c7148d750ea237d21b2ccb719fe015c6fa92f903de0a4419684510cd61f4c216837b2636043449e894517be225443b836516520ee46a345df811200aa2aac3570a950ee60568c9686fb1a5c236915c85f7150c1ab9269032611049e093b280af015c9f68bde83531ecc77f88d728c9015e02b8bdf0cfe49a4a428d471bd60fac3c98cb7066e19fc9348d4723ea05ecad08c5708a632dc2168477114622049ba837c80af2f7c65b8cff05220cb42288de10a4e10b454c867f0ed64aac8fa9269290a315c056817b0772) (q (ReplayFast.packedGroup 6 0x19845ab450393522f1a243c6650cc237ba0d0c01d01dd04ce3328661189d03be43493c880bb014c077805d0342089462981a1044a1a640998b5c83431a646d08bb302670c9440b86990882150c269812d192e031c16b862909860224079872d0b5e04ca02ec0ef08ca01745ed8465090e03bc02e8503034211643438be112e60f9436b8a5c8b5302445e841a188ca36a433281a08a07121c23280ef00ba140c5e785a901ea2f1c33183fe8b532f3c92780f524aa0ffc45086610fc62f543ad8b708a071194077805d1765068622c81a0890f014c23280ef16ba01762fd805c851319943308dda80bb0a241928da110d237cc659805d1b9d0a2634c8325102e04b464b82d70c5202247a383490e5a436414491148343544c07a8d9281df014c34c812101de4f241928869034103be0298465024203bc3118b5d000e121c55e40ef88ca0484003850901de04840038623090e2c8459d84590cc20ffc07a8687000e4cac2168ae2890f1a1c73392551142240c2438989150232b2243ca811b3503be0298465024203bc24341a1902e0682243c823000e121c61640ef80a6119409080ef040b35cc56a40ef8882064c33e8205015a001c284850301de121e2438bf28a072b242438ac081df03bca5c44bd885a200a232c059198102ce04a80b285eb26ac232429786ae11040c98c97029713f42ba405980a60bd402c814b052e132c634829717065244673840f19dd0a5e25d88690e560a5c1118af486332bbc18c8ad8852f2b0c5fc8bfd0b46542c5ff89650dc6242c5f1414b80b20bd40298c03029616a4265868709462d8421a84bc8297014c17a80591806052c14b872b086e0c0c3328f4d1206495447e890524b62ab45ba93db0f121f7c1fd885b16f50a5e18186651e9a240c92a88fd000e0fdc36686651e9a24142fb8687086e1f645be84bd052e17741fd835702f60adc9e085028d9b00cc162c19303e60fdc21b845b06ae1a0416282cc8297014c17a805918061a1c0a585a98e562e0a0a5cc69086a052a265c3452785016617a805300b2132c1128b490a8621a45fe8bf90e2a2fea265cbf704462ddc576844109a617ec6658c5d081e333202cc05305ea2e0c2658c030d0e1f6434c88170882064c2a195730bf601643b0842f22361484a8744cb98061a1c332869f121e22ac66a899515e912ee5a482231559128e1fb843708c2123c1a2926903264dec2aa8649268205543764297852e2dfa108c3f7086e084410981a701ce07ac2ba8089011e10849e68a50870f0f6c4ba42f59a060c945c1429796fa03a45ba40a387e60d5c22181f3032638fc69a83992126028c25d41a18d32001c284834d0c5216e491c91c88297148467b40d38cca198467c405997ee1a1c02c40918cca128a02ccccf19ae4e64290405381a606840298cc119aa117c929834505ea06fc0dc83f70d6610dc49381f50d32252c3c584230296016403480bd052e03fc4358427030e1f7439483870a4618cca1980911002336462f8cdb081e337a069c1a100a6330466a83f70fae034c5c144bd8a422df2029c1a100a61b3423693e9097a34741be8811099634dc6a58c7b081e34ba25ec6cd00a612f2265c3450872078424744bd85d62e4a1ecc69708da252c2d483d9097a132c29148bf98f634bca438d4a8d9b1b3402981a11a3a10e43e4ce2927d206e42368697164a252c0fa88991e92109c03a87c890bb1a5c236883f83ea05cc222800524c22c947a5883f00ea07f421389ef22aa45e2366c0530d9a2e4a418ce0513dd1b3634b846d00a606840fa926127d206e468e843b0f16109c36683608f0b1e141b048198f1e2e3a178c45f2b4d02d647f85a50b3a348a029c1f50d3211b434b82f104f2249ca71894b27d22c9407f8253030e023c05a843707ee494c41b814b00d20d143c58427017a1f741218053070e06ac2918633286652dc04888011b721a0c34d8d5b0f6620623eec39f1e3a17c47be40bd893a2c9c4f740b5a7d2252c07f825308da1a5c59281870372538c34c87dd087e02f411f80b510623a7c50247dd88da1a5c74f892708da252c48a93e901fe094c34b8b25030e023c1a4824c8f17252c34b846d152a37fc92489ee85e355943ee878b07ee034c55e846d297e38a41fb88370d3a252c07380d31af21a0c2bf869b12060bc452e4831887e205c05a48199206222441883531d3e0e72178c7b305e11f763c587d788da1f3e1a592528f17068434b846d1ca62eca14bc69708da230c14b89ee8dfb2f845b88a5d17aa0a4421a84550656094466e93648c9b2ed45d58b67133e2eb2323c7b307ce1e2c81287ce86672f542ee8be0852f3bbc9fe40b588da07d407293f5016a1c4414b861285eb117c92983f70c8e03fc081814f0fad0bc6444887b06660f9c52482f105e918361f382512339147e48d8d4e895f4e9c5b843fda5164d920d0c1a108de1a6437e83b8874b34a4155c3e50bcd09c6155882f02e60614326851e83430e940d0860d04f2249c2578b7916ea113c1f2956527d22dfc5bd81a70d061ecc2ca869b1206241c4878889105222ac1da83b30f9e0ff413884768c1b00745c143e3a2aa1cec77341a1874a559413c8e2912964fa407381a70c1a29745e381a10cc626a41f1959c8c1b4fa44a581b90d3211bc1dc95650c1a1d6473483d90c651836ab2827927d2) (ReplayFast.packedGroup 6 0x20e06b808301fa110c34c883706a206740e3872d0261071e0cb8699038e146c114954d27f6237441186fb1e7d071e9d88ee3122e1ca4a1188dd2a69067623581eb033a095c34981c7261e1bb43b993f684af11ac0f1827b1f6e40b49fd88b083bb188c0cd8e690f4207ac1cf81e3294d067623581eb12da0f340f18e0511623eda098c2cf0b6e067486e40fd8106035c34c80fd10d2064c64b8f0d2a0207ac0ea86190c52000439685b924721f1a07ec08301ae03f40cd86230c5e07ac396827a81fb0a1421b845d24a6020c06b80fd0d2615dc31486ed27ee1cb417f81c7276207ac24b839281fb1a6431980fd032e07749e5851b04525534184830727f63abc3878e0527ee2834987813112263f2475641dda7623b8c48b83850612381416840fd83d609ec0f18f5c81f30c2417f87fb13da381a041c3571d7e020c22181f9030e120c3cc883706ae3afc0fc81871e360b34231835101f2270407e82570f7a0772041c3571d7e118c142843724a60e6c0fc818703d6278478d80830f3608dc77183cd05a34ac432a930e81070d5c21b8f1b08c64f04596930105fa1b3c04183090caa0b42142c699102e0d447a390e7050a43620fcc1f913a909267db824928790a5664b88692a023c340ea427ba7623b8c03c81d527ee004c7ed426f8be209ea121c91b1645035ead081d301ad08362218109192a11a44cf816106a2294445880450f3e0e7a0e9c1df27d1035e34b80d708d21a644a58e9f03a60c9422082012aca49841578f531cbd074e714869901ae074c72f894b021604240c3869708d23a7c106839f0ada1dec12187c106a23a92121c94b133e1a6472f869708d23a7c31487bb12223bda106c69901ae074c72f869708d2083470281ab0d32035c0e9894b133e1a5c2348e9f102e12c2106c69901ae074c72f826f0f6e090c11b858683a7252c0858109030e1a5c2348e9f01ae110c0e9820d07320e7c1ad879f046e27bc1a88a16841b1a5c2348e9f088608341ab8310841b035c221894b021604240c3869708d23a7c4cf8351041a1e7c0d58bc0841b11a40fa89d3073a28dc12188b083a7110c4a5810b0212061c34b84691d3e074c14d86230c5209bc07083951ec60154121899f06a21cb4458820d0f761dcc38e4273896e4b0432c426f825a0a520cec8f1238a0a147cf40d788d20fdc9298561291a1acc23494bf0d3a10dc1fb925303ea1a5c160842312964fa4073830f06020c1c49589ef0c263814814870b0eba035c10092bf0339035e341925306520fdc34c80d7104616d4a5b90dd220a431475682730289035e0098011297e0fdc34c809304de1bb404685b681271644167809301ad0b7e2358e61087e0d0406882df2366243216fc43f05260d0406880ab12ca0b7c34a832300551c5658b8339190d04065f48715184d02ae14c81010a5e02fc0554323820a0c8a50acbdd11fa2e922f2c6830bc9282e18d83131da205922bbc7730f7615da46ec6bd0d7e28523fdc30914151bee37d90dc8a9f0c1c12a854e8e931d2446e87fb0e9109ee39485f3073d096678285fc834712fc0d18f51140103ee13d80fb04b109ee8e5827b1ee9073673c81cd270a472a50dc07927ed285e23481f508421b144584a059046329a18ac46903ea03949fa83150ee6184a4fed10717a922c6210835b046e0c7a106c46903ea22c4106839c933f0c6c7518e1892cb0d04149843f1db524ae03d80bc8c6f0a649e6456791fa06bc92a89031e9a18dc2b342a9886e0aa2265c43512c901762cc8d92802b017400a84cb06050056232805300ba0054629845903de10dc49583f7211632cc6f982910fa62f6c0c98c97015a267a495c05d002a373c5ed949102dd005602e846500a600544958a0513f928263e580f2940b14cc1fb895b08c21a4c36b883724a6455c1a2876116e229749a98a0493fb27f41118abd07ee20dc003845903de10dc0c98c97015a2d1457487d30522267a4fec9fd07ee256c5ae49fd96ba0c9400389fc933f521c21a8747056924ae23280150cc6267c493805d07ee118436b908b12562af49298345138714cc3b08be116e229743a383e721c124ae02e8015133e1194331908b0a660fdc495895b1385267e02e846500a60fdc23086930dae455c4cf49fd95aa2fcca628c5a936f14cc3b08699137e16d4882901509be3ab200ac05d08ca26dc00a822307ee27f4598895b178d281612883e7233527f61118869157a118492983450c4621a41fb88370dae1bf20b1c16502c6022406549cf957e27f455c401580ba26dc232801507ee10dc230848f068a1b5c41b895b0c461bf637e80f5179d256e0968193192e02ec06382d70c6a02240f54015936e11944e7801512b6188c705495b9662256c264401588ca01744db89cf002a11924fec7171555005634980150c4651f455e857f0991273e003926910d20c9432f89c38ec21a6441185b50992270a4e6c5910d3526de0298c3b10d22d724d5c08f0bbd267e7668c208da30c943958c3d0da2148461a49658a42313215ac93d128a225443b83531cb60ad24b0c3db03d524ae2fd8302924f168c264491b95be1c5c58e432b85220caca4d48ff8512216c43248c390be1164a8980f517551f5e6ca8d8d0e2e322237cc66516bd100e45188a924b6239c43a86f908051c5621a88d90a411b8e4db932a8d9b))) (q (ReplayFast.packedGroup 6 0x22ac1f794f080b700c422982890106150c02d95971142235c52e85eb17b5016e5b2805b16dd00c60418031291a150c5d9429b972e159c5d742898c46020a0d8c6a3023f18bc167410190461a8a041c11f006209fc0d8810108de020c06b828927f226c423e42898326534c451925b133230ea0a3cbf517da2f9c94041018106035c0d88031291a040461740f9a9ca07aa041c687023e064c34c808301f2114c0a3842d006249a432f8633056e25d404a81a712c1051e07c846f01061a1c08f86990362095c40b869f1206241492a925b05f604b447e8cab09ba32d2096cc8709ba320207cc687023e064c0a381b100625234a69896b1b12242c6d440838d0e047c36b828908a6020c216832501f249a44ad865f070d03e622988ff085a1a1c34f890f1156456401940838512114c23786930dae04b4235811f0326110434c81b104ae205c1ff82b72776202407381a70106325ca69895b05ae07a4314861500fe16bc07c8a0a8513047c0c98699036200c4a4694d3102e25ac314885884ff0fcc14b42578cca198465741b1864a047a0c3c56716c9047e08f8b70828f051c648411f81ae2d7408f8bd50cc202062168080828f5234018411f806252345d94081866e1e9a018c0310102047c0cd8e690f42210c0f4839e823f02041928abd01020c9408f414586761e9a08fc1470102110c0a28031023e29741fb86990afe0f9c14d8e70828f061c0a280310102110c08f81b105a22e5c22b885b1755051601880810886047c06b81870d0e095c1fb827b08ba051c0a2427b91e61a7a0a3c90324aa051a12bc121057606c61f783e7172d051634e8490823f0d5c1f9811e812f19945b94081810600c406b80810362025c2a18144812f064c434937b1e1a1d840208ead012e147441191048363020455e414584861a1c5644081828a150c0a2819b010600c406b8081086e0fdc0b08357030e06c45d2845710b62f420d8c687033610dc1fb816106ae199434f890324aa188c006814791fa2972040c19b0102217c5a78687176a1a7c482890924b6231c5b384350ede3f143f08ba90f121d04317808b174e280439185a509f505160418031036205140e3814704f635641f38256828f064c040845d24a621a49bd8329015a21440a3427b83621a1c332869f120a496c4819255006205140e3808304fe1f5a0e3c19308820d5c1f98160828b06c43438083006251f434f890324aa071c5da81450dae1a1ca3e869f120649541448ba4828b28541fb84370289071e0d8868728fa1a7c482925b010600c40e3827b28fa1a1c34f890324aa0a267af8bce84f70fdc21b868728fa1a7c482925b04f63f143c4828901fa554a144c78f173909ee0a28b64838f2d9c7e2878f175906c604180310102035c0c381c712a206c20e3c19317ea30bc19c886926f630f405685a3028d06c60c980d7033a1174929886926f60ca405684cb284a051a0cecc270e2e2fa20c3c0d716b905161ab811f81fa0582041c145010639cc08f41458106064c220846f0062035ca0b81450a8611bc0ce414587b64fe41ab81608107020c55e411f87de09ea041c11f01060034311846f01ae505c041800d03621b5c9fc40838d06020c08fc45310b60cf42d4408388de00c406b94170df21a7c482890f24b622ac23e83db27f22d7c268902f0e821e24041859d16a9020e1ab8ebf0102035c0a38145015a039c0418637030e0e7c022872900563a3c7bb408393363dc45f5403181060fdc0e3832505fa2acc04183f70062071c311832505fa207c14483f3172e115ca8980e7023e0a6c070411f86a2047a17ec2890062071c192808307e60f6c168cabd0d0e114c311885b12ae1a7c4ba890f085a22ac2ac8b64851300c40e38623064a020c1fb83db01ae505c17e828908fa2362144c0d7064a22a447386a3053616441a880e1026e2aa20e3c0310c46071c04183f307ee0f6c12b41c78062020c1fb83db01ae505c31181c7192e21a4056819d185e2fa45648c230b4614120e3c08307ee035ca0b83db05fa23640d8c0d7033900c604180d7038e0c941fb812107e60f6c15d933f1a1200c40d88567172d06c6341805b05122ac41858f37024e540a02dc8fd10c64abc2f54031a67e39a46848741005e066c2e783f702420fcc1b1941720ba3cdc0f0862f006241f40b5805b0306214c42b83bf116a06c43d980010ff240a4702872f0ebe434c6a690cf0bc60eda15dc68305fa0aec40f832285770b44144847d11520aec5ce42fda82e1b3434f890f115611f45a741c781060fdc1f983db01ae048434181c70a860bf4188885f06471a7c481925511fa2e5a188c683224e114c4c08973035e2e9217ed4170df21a7c48788ab1d1a2d3a168c4530d0623f40d79255056e26044508661085a1c945724289867a0cdc56e42858b3a03b4459425784ae1a1c34f8903120a495492d827b0fae090c13fc85b1ebe0fec6a993651ab109ee343869f121e22ac22989750e4a4eda0ebc1af1301071e0068683038e075c12bcf1f10ca272414441d78d06071c34f8903120a243c92a925b115623f40eb8d531ab2206c63f41d79d1a114c4b98714838f505c099869f120a243c92d88ab1d1a30bc6138f1317d10676201847c82631ca40eb839e818b04c40628f82826304c489d9152826309fc252917c81fb0d5c75f81f9030d) (q (ReplayFast.packedGroup 6 0x9bca1940d7802a197c934810501ad058e01880150cbe49a40828abd044e51f4378881e820b005432f92690cca0d8c0b18053020a061c0c7957b17c1063e00a865f24d22eca0c3d47d2116207a082c031020a00520b1c0150cbe49a4a468bb300620054ad081058cbe49a403dc22516b9005603d801506c65684029407b820a325c434832500f62fcc61d80ad18b6521c3a38947137e15320b0cc23044e2b32098c2271759043656780ef844e1752049c42d13f5020e5cb822715610056041807b00620d8c34c810d00a600541a68509279203bc34183250a86325c7258761102e40f48e8809302563ab2086c08300f600c434c846b01ae1104192854310d2205c3b088230b6a48dc7568227021a538c18a894a821b236404940d788d600c434c93c929c6252c1608e2906a2267c06b88171cbe03947028e65039a01143a440d7a792252c71482c1032e11ac34b8e9f133e0d4434b846b041a0932049c69b120a496c43a8227185e2fa40868c2681070d8c1fb808301ae117c0299253291a0d8c029856129c61f6434b894b05824fa418781a7125627bc9248e0528261d740498543257e0aba049c0930fb200343418b7102621a6c485890524b63f143c481a3178d04c63d686830d36240c46b853b17a9024e049882281af020c098810503264dec063948d04fe150c1b180150bfe01643ec83f7086e1a6406b9439049200cc702860c82630414041807b10d22fcc4a88ad50c4a30ea082c07b16b9020e1fb843706c604141928543032649a49bd86490106117c02994e305e209e4930821d1e0e17bc1a382af10624f12082c3f7106e2f82041c07b2116316a03dc031044a01ec08285431b3600c4112810500f6081c0d08687010632444b5810c825b4acc77f410d886a39ec34d40838062041403d8083044a088c591827f1ab2089410381a11b16150c6ce810d1dfe4abc483877d1b2904360d08d8b0a86367464b80ad1b463654314877d01e61d4c48241058062016c03dc461086e020c10383630d320fdc9298105291a00542ff810d0a86064c9bd8297068e035c09880c702aa05641ac81d5049201ec81685230c6504361b18105291a0164230925306520fdc21b8687025a05840b1835717aa066c0c793db059a15d41178789047607142f68b71086a0a447e2825d021a251c3a08bc711ce2734151416386c6523400a80590062081c5ea862f01e629740d787230c8d04b61b18105291a016400a84610106173c0b08163025a05ec5b8843507fa0cca0b1c5cf0df905860418be0825b0d5ca4683f7086e15d4aa993c1038a510448c41058062088c09681050a862cea096c3f7020a1554082886903264dec78680ad0062088c0418ead0ec207cc2e7846124a60ca41fb812d15d210d43f0894510ee0ac411d82b3073e510421b828f084e4f140a3d3f7205a0692096c0310106088c5a24105806203e61118abc812f02ac0b18105019651a40154083864a00c4845805b844a2eca018c0830a86016c1b1803100a62d7202dc0830a8603e4332805b025a0d8c018805910be025c3f188a124aa493c5e840f98106150c1b18031002a1a0c34f890f1156016422c951301ea016c0968b6b0fc6230a02dc36307ee10dc041872b025a066c01880150bfe03e4332805b06ae116c166862f0aea3d6c0b0872923160e6c0c540f986c60fdc21b80830e5604b4018805908b2066c00a86832a261a7c15b80f51206069c0d79255028e03e42ba841b06ae123c0aa89c3042235720a3c36300620054341869f120a496c02c84592a2603d476a843701061cac096828927b61e245558fc5166d04b615d83630106150c0968e690e82380c3d084430062016422c81ef033600542ff863b0536061c14887e3065a10b450988a1112a08ec1d0412daaf6020e1b18031002a1a0c029805905a2020c099869f121e22ac09681c7033a1144a0287e3284209fc0a341c786c600c402980150d060b44041812d09460d8c0188053002a1a0c1688083025a064c9bd88691c9626dc368412d96ae2d1c38b8b5e81070b4417d8083038e0d8c018805908b20b4400a86830d3e0adc482890f035e496c45582430326534c13f851f0fc604b2121c2430fc61932121cb7316da13745b34083838e0b441b18031002a1a0c02c808304ae3c7c25e886481070d8c0188059002a071c04183f306ae0b44341869f1daa243c4e78243115620e43f18789212e2baa0e3c1c706c60b4417d803100b2116400a86830d3e0adc48281a70bee1a641b180150bfe035c0c9817b05f60cca0e3c2d1038e0bee739947c838f0d8c1fb803100b2116416880150d06544c76a82b701ea273c0d7819301f2071c58742d186c600c400a868300a60164168908b064a1b345a78b4708a20cb437142d186c600c402c908b064a0aec330881f16da1f8c4509255249e2f2a15dc36300620054192908b00b2116434195130d3e03d448788ab05761f8c5d542bb86c600c4192805908b2544c07a8b6a855b1f8c50182ac81071a0c04186610576159c58884bd1aa50aee2b38c808107116434182b70d3e3b5404181af121e2574585428988b20adc76a81af156106760ce8c2e81af0fdc3a6408388b23b5415b81af15b900c6018808301ae150c5ae405b974a159c5ee40318106150c02d8e031af2020c02d80310a86380c343869f121e) (ReplayFast.packedGroup 6 0x1a642db82cf13de0c6c18786f2807300b406a869708da02d43118038816b32643708e468073005401680d5038e00e408f81c10b4a167431780b5291621146d9411f823e00e406a802d0d3218bc0e6c34d0a1216dc40b91c8823f005401c81c101aa071c341802d0d32252c084810b1cbe08b40e6811f1205073634d86a3044e217a0e0c0d51579047e46b93e90f5a19d40d381c104a6182c70284bf0b764e8c2fe40a78382451201cc0d5005a047c9f480d50072127401680150d3207041e490291c0a073433a846d0d2e07d47248df9054a1c4405380e4839b07040e682c1097e087623686970d32074c3178e9f0b6e437439788011a09073616084bf03331a640e9862f291616dc3978800807300b406a80150d324fd44f7846d0d2e4fa471481b9007237e48aa8361014d00e69fa89ef0cea0b043b98771033212fc09c80390c5e17f43f585b7072d06364928b06814f14bc0fa925d1c8e029c9eb84b8830f00545c941818696124a06ac02d01aa188c1468bda82c71a0cac98ba481ab38a452e95a100a6068406a40ef88aa0d5434183e10f660a741d986451f5d0356016828d2b424fa40d3805301aa2ecc2118be081ab2dc41ee8b830f0e027ea2d88a081074f1c448402d843a020cab2818d02de1a6406a80ef1c5200b404f81630399027e9f481a70ed6061a016c21d010655940c6816f0d061dac34c80d5280203bc9f481a71296039c71482c1005a027c4119592813f1a0ca008b3d151632bc6ed8dcb1ade09fc058852706aa1ecc1f0869b12062414469888911ae232c4a783b30c16211c20385bf0b821d0c3a2809f030108760c680ef0d32020c06a876b002a08720c6c08327d206e44a5886b032211b434b8b2505ae4dec0c686990ed60ee20b1c1a102c507360d08d5e830f500412e8dca82c735942078c8081df1a6404180d51c525594077878b039a05bc9f481a71296039c236876b0d2e07d400a8e4702c610ec9bd842722f20f24365416382c6061a0e6c69901de020c3b593e90372252c435819108da1a5c59282d726f60ee20b1c68300a6198400a81cd02c618849da8227066a099499541638d0619842ce824302c5073634181cd19c2318c3128cf0839b1a0c02986610b3a090c8c18ce8830f1a0c0298661045e07341448243166e2b8c0c38b0e85132ccc58694632725073618c8af682c7198434d9183121e328c6c58d631156058a077c6610d32020c06a93e9034e252cab2876b002a56840b786830ec6073407788230d36240c46b853b0f5a27bc18781e105e103be34186610d32397c3d6853b255e241c88380ef0d35073634c81cd0f261d842da88231d5a48ca06ad3e9037211b434b8b252aca1dac0fa82eb0cfa1b8472480d50cba4a9c3c08e5e81a733e4069959284ff168c4f442399cba363210ecb0318ea34cc6948e5d1a7d0836370846903ea47d433f82390892385414c8733084d073600a8adb16022bfc2078b08833b067434d41c382f6263a0cec8e1258906362b28c85020e192432981bf03720b5c1de85010055020e0418bd481af005463d4083833a1acc5d980830386014c06b819d0d66252c073818d1ed619842cd86c309ca2dea0c6c053002a2aac55684510fc60cb4450887b274e1d944f7818d0f5a0fac7b341c381ae2af40e1833b16e1070e04180d70cc206744a581c3157a07342bf8990839b00545b18b8d041a0cec21686850d864cb4487844f11562e1c23e83db06bd071e0908423001906760ce8bb30cc211b434b80d7084638a4993800d034e071a0d1c7930399067604180d708de0484883890f1156265455e80d797aa035c211894b01ce56840298e29033a2e0a041c21d01062db40d18bc315722f2c0988e5d08462f5a117c6831632090c58d4083a7d2069cab28e29043a068c705808308460034281822e810755943e18e29010604849f481a70f66140c475426f8baa1a6a12ec6831bb635bc67c859506aa11541f087b3049b1a6c43383b2843b2f54ad095650346382c5ed87c327d2069c4a580e700a638a410e824d04862eac5cd842303422f42126ce2917522e6421181a1179108769f481a71296039c10e8bcf04871654293869b1206234c46b858f070614ea10ec05308de2da410e88a911ce140c34d421d88622de45d48b99065a0f7449f41a391e62f540d193e9034e5594714821d001a071e0e3822f8d06005434d890311ae14ec5c991830f662e9210ed3e9034e005437881dd0242020c3d9853b11ea224c47d8bb2811b0234319421197a2167455f420d955e16745c641dd955e089c5c441d5976a089c55f41cd87c24b2a0e3c57f1579068e06b93e9129603fc129808f0d6624ac0dc869907b218ca0d0c3e1126106765b88be1277a24f443d8a5d08aa0caa071d3bd08aa0d54071418f865a018a0c3c32d2725058e1ee8786820b27bc8aa916a81af56844a580e71766014c5c1873d085611441f58477114a20a4450887b17aa4f8c3d689ef0eca12ba00ac0150cc2199432f803106c649a40828abd0446035c02993c916be55ec5ab40d78062005432f9269020a2af411186630cc2199406b93c916a62d7c5ab83f711ba1e84701819b03ba46bc1cf40d78062005432f9269020a2af4113866301ae382ca5b957b1751035e08280150cbe49a4332869902c6035c1fb8be103361e8431790790b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x35840c484fd05ae26e40448255041601fc317882482c30654a298c0b187a21140d08eab02c2306c3d6820125ea062427e82d704aa082a0ddc055290a02da0b1c81d1ba102de0dd8663016e058c331842d0333114c112819882c710b400a81630f4d06ee05b81b18056259c04041439676200c67b40b7805a00ac61d8c53016e00ac01680150d321d8c3b08c5b102e31343c78ed6816f00ac016883500aa00544df91f502f61a0c34d8905016e1a0c34d89050bee4b1462640b78bee232c95580ad23ea05ec60792790f123b7c3a08847181902ce22794d0815708f460b402b805602cc648402b815602cc0a1802b016e2c82042c3390109050e48180b3015600b40a181b10376495434c8d93185a3d7c4c28d56837706c40a180b301560154484884f061a18a49558d7d015a52a20a1c0ab016600ac0908143002a34744228da8828702ac0dd81b100aa242442780b3061a071c0ca8e3f015a364c0768142838f00ac05981b1061a048405581bb002a0154484884f120a17dc68e8d931b3603b433092c502f638fc05681438672050a0ddc0b3038d06c601580b31641045e1f68376810b0fb404240b7861a1a8a059c0ab016602dc08b8205037600ac0d841bb88a60054481890f24aa22ac0dd42058166087208bc0b300562ba205bc0b3015600b405b8205022e2fca102c0151206243c92a88ab17e6114c0ddc82b01a9045e3438117114249544158a811949045e343887901e300540dd40d5a3f231ca05bc0b3015600ac0168ac115ca1a1c2298a81002a210456d40b3815600ac05980b7131222a447381b1015602cc34380b7131222a447388a124aa20ac5408dd8816f035405980ab005602dc0d840d5816602ac01580b70d0e24ca05bc453002a243c45591f9160d02ce016802b01562b5419d820513220352055c0ab005602cc1118b20816700b461680ab805600b402ec225044e2b52015c02b00aa53742d380ab1e3e00b446c80151b3636a468e88272779012e3ca93bd25161782015c05529ba169c0558f1f005a2364a69818502f62ec4067867d002a02cc6d48d9b009634743ca93bd1286238c05b85e109524de42b8852f0a5a00ac3ae808900ee1b9c291805d01e502de02a85a70156366c01688d92305012e2c89183009502ce055802d00aa2364269841729a606145d894dd019e169c1178591009636a48c18d9a8157015426984170852534c0c28bb129ba033c2d3867d005a03c405b868708a602ac12b822d01ce26e410988b324aa1644450847b065202cc0b3808928be045a055c4d3082e10a4a6981851762537406785a708a61a1c0558665045a039c4dc821310c2495492d88a10fbe1f8c67b879508c902ae22986870156121c11680e70426495445087e31a0508b69e6822f00561644044932d06520572055c0ab137200ac11780890b220574194848712fd04ce39690b4816f03c402a94d302f653742d3802d002a04cc05b8be512b22fd205bc02d00aa169ca6e813301e2134c20b842929a606140bd8bb1019e02dc8c78c5b002a313460a879512ee3c2a05bc02d015626e4015822f011216440ae8329016d03c602a802d0b4e5374112813309a6105c21494d3030a05ec5d880cf002a090c4dc918f04b208b46268c150f2a0fac0784259844a316a121c02d044a04cc00a822f0b22090c62d40b78266005405b8243845a251c4738c4d264a18fc342898f181902de6238c17189e1a14992823d07d224144878881115602dc1ba422fa79a177c0af422d802a20543ef422b8cc6249a077c1ef035e03ba10ec02d17e506ee5408c74831306ec0c441d78cc613620e6cc0b0e0a303202ac0551765071e0168c2c823f42a45f040bd8cc62f1a02ac0bd00aa00545b88b93023e1a8c3e68599179d07061f4958283331a1c736418b87ba075a0b1c33718f5047e487810b9156007a02acbb3017a061c06f88f300a9037e0168b5c81ab00b400a8c14817b00b403d405588a61a1c2158e6c8097005468e403980aa48ec0c5402d83ea00b406a86970072012c39584230d66071c4a5846d017a37e405486990b6a208c71493e900a62af4a5b80e103a63a7c0ed933701be442482f837121b9037e79083e102c502f602593e90372035401c802d0e56038471480150d3216d405e8abd03a604da05ec94b08da07d4939848b061e0c049ca89ee8097035401c802d0c5e1a5c2368e9f017a074c4a586990b621a5c0fa801510461d8440b81cd246e03940848ead0daa45cc39d8f25266e037c025836e817b02f4029869901aa00e4016862f0b621a5c2368e9f002a208c1a68509236a042c37f85f10be60db4032410b805a188c34c801501aa00e431785b1038e1dac0708823017a0d34284810b093a0662085c69708da3a7c8da862f1296074c4f791651c5204dc8e08d05099a08aa05ec02d01aa00e40e9894b0c5e1a5c2368e9f0ed6047c41181090cee1a642d881f5002a02f437f85e30cba14c435f872f06a23ac205ec02d0c46252c08580bd0072035441180150333188c7148e050332087208fc8230d3216c44f7831b22e61bca01cd3e9005a19d4236869701aa07d434c862f03b600e47248e470cba4cdc2f185b7286500e601c93e903b61a5c2368e9f005a18bc0e986b301aa252c71484230cea005434c82c10b6e12fc08f92491c0a4e8c3ae8258823f) (q (ReplayFast.packedGroup 6 0x3054343869b1a5e167c3148d248483066400f80b7002a2e4c10ed4c9128601fe4418791086a08f41f6807f06ee29741a983f51091066600a802d003e02dc0a28d4b04825244a008c5b0d0e37bc314801f005a0874019868107ea072447c87bf07aa415c6de81eb02f6066210ec7931bae0874504869e843b08744824241828a2f82117c7931bdd0876440807e828b007c21e80b7002a0e44230943710224e949b88ed3172629744d68b82816f051405b8533003e00543b0821d045e09043b1827504ae1d1c3c88259847a45fa12bcdf31bde1e4c11683ed047a00cc1fa914e8483051405b802d04821a0c6294241802a1d8c29987610cc6266462d8c53127a250c3a3890b11c631343e9878f0b7a3c54749422f828a02dc3318533005a005460a86871a9622fc6a1890b1286251c4718d3d0fa61e3c29a421d828a02dc016801517262d740f7868717aa198c5f0890b036216f45ed41b1a90e24f43e98fd30425051600f8015071a051205bc01f0362524410e80b71b9e007ca488015045e372400f9491045a00cc34083f51bae268c0bd937b02aa0902117d4911a5d02de00f81b1292202da10ec01f0362073600a838c83632f545ed802d003e051400a8b9316ba1d8ca3e822d14ba0fd43c98687178e00545f0959307da08f42c8883b229d051606f8145003e22bc0d88b9d17a603bca478b7c836310c423088371022531c1ed93a51da60ca452e8355045a2dfc38d8291218e3b1c2084145803e00b400a8c15115e2e445c78b87102227749d28b8d01ea1192015c7930cc61f4ca6489e52305007e00f802b192101561f6823d06721a92015c1b10c460054016802b003e051402a81b1290a0734a23819525ea035434f890524b6521c68f862f1afe1eac099c723047a04ca0e6d4471846344c2c58d8a8363051400f80150d3206c43b188c1102e44820d8c22f003e01548fa92ab02f602b40e686291b3606c46be41cd839a08ba0b1cc2304462c620a2c01f0056005434c81450fb208bc3a381630c461d8c460825682c700b400f8145045e058c3ec802b002a1d843ec8699102e1d1c68e862f0f221d8c922416381aa512c0794145803e058c11781450056005434c8761102e0204311821c82c708bc0a2801f00aa00b4a4291f5255618a40bd80ad02c603ca117c01f005636220ccc79307da1c8c39894ae828b05140cc422d8f260f841414145802a0154015801f028a1a640e68761102e0204317821d8ec6230492241cd803e0154a428d9b002a00b400f805523ea05ec01580d51a3a25ac331869b120a17dc9628da0833300b40cc80f283771e4c97e4199803e005402a802b028a167c34c81990ec2205c040887c8333007c02a948523ea4aac0bd80ad02c706c46cd41459a26362c6c2948523ea52646c1817b0f264b144748887295d042e58e8223184d03c66178223164503563418687185102063a38da880ff10c411e9494803f042c03f8081044a1a1c00f866301aa03c4229822510810356331807f0102007c06a410b80fe02042298225003e00ac00a8ae118e247e4450925514c6326a078c7050d42168c57140d5802a2b6c4bd8c7280ff020400f802b00aa005406a80f10cc60894343906f00fe00549da8453044a1a1c63e852118ea065497a862318ee159c635897303120f6c16b8089050103c663890a91945035602a8081003e00aca4281450cc60354215819881ab00ac00f808100aa52140a2866323ea4aac056817b08a60894343801501e231d40858905121e18a446585f7115631dc93c87891dbe1d0442380d4828b00544e38c71193a19840cc410b802a31d40d88c6e8103007c10e407f88a608948fc401f828a0054040801f0d0e01fc0b1842d044a0faca8288a911ce1c146f2407f8d0e058c6a5401f81020514015802d002a01fc0e6801f290e042c4a4407f80fe00b40dd822f0c46096411680db187d0966040801500fe188c3b18145045e1d1c01586990f1e095e3b088172489090e0168c5a845f00b40408c5a8377020402a814500fe00b400a8c17290e1d1c4a28947119e06ec116c62901e506ee473859f0376303c176854c803f007c45488e70e0a311a0e6cc17290e251c47381cc84271c84a4341bb8b3e198c25587cb0c82151a040c1450376198c04041bb80aa47d4955807f015a05eca428145005a18a46268c330363198c2cf84ab0362241434d86410c7e1d9a0d8c8cb0bee190a0a2c07f0c4606c401580b7805a30ea03fc42d005601540168015016e065403f86630376051497a80ad04261a1c112845302c639b46a2421398aa2fbca438945119e211c6204145837601fc00a81450cc610b422982250d06058c6a581c78d0639b20b1c2250e7105862288c04828b0054016807f03760514341866318b626fcac941459366305a03fc02b005a00540dd807f02c630da03fc1bb016e10b40158055005a0054341807f12f2051411281610316071c10990a91666200c67442138312065421692f5015a0b5c044828107b625d4238823d05590586341842d1a62119433283ca828b25e4a298c0b187a063c5fc407f8376015405b802b005a00540b0807f028a42a4102c4531666216c6e141c7a152358a0a2c42d1a622bfc332814480ff015405b819525ea031c1008015005a00ac0dd8161044a1a0c21686990ec2205c88d86d50316) (ReplayFast.packedGroup 6 0x47cc03b821683633544aae8d1482bb2d9c11e8b88829b50a4972811f80ee0572064c7950e8e0e2202cc0f500b102463318453038d01fe12982ca80971a1c229804a80f71fa43fa40698d06564a02ccd8d1b06354c6cb85271171012e1f58225281d00b600f802d068a10e402c801f005a06c452e804b08720d145f087d308c2494c5c988b706aa06843c894c917b624f44a189450d66220c4678b5d292a07bc22b823b112a0a3c16c82db015a03443a08bc7108e2f3a02cc0cd03fa11840f395a68097007c289802d803e00b402582710bf64fb496a8059185a1a1c6cd8d1d039a36a202cc04b003e0334417865f24a24b549f687690bf60534016805900d2114c03f809103ae37946ec807b0f2a16444fc8f0a812333bc6818cf72a921c1203fcce71bae37246e0876d277901a62328d2f03ae34da02cc04b003e033422281fd02f620bc32f93ed0bf609c40168c1512b2316a025cbb3009601645ae8069023d01ee33287d308a61a1c0f7842b13a225fc35082e7120a243c410925b11563aec1b4950480d301645ae804b005a007c22380690cc62f1c06887590c2201ea034c01f00d201ee5c18453179e23dc9274059809601fc02c80bd00f501fe14c801e80f7007c2bd8b8308a2012c215802d2aca071c5ed406988a61a1c2158341052625541f5850308f101661b18068809701645e3802d00f6114c0258be10cca1a1c4d486a1121e0fbc2c04059805a01ec229804b17c22e4c00f82df08ca0cc4048404b9726007c02c8bc7009611940eb8bce80b310fc06887590eb6184402c88f312de2f3a03dc01f00fe2d72025c0c9003d00b600f802d00f64fb406685fb088a07f496a817b0096347413f86871b3636a46c493bd1346251c6d088e70f9618a46be427f853630b4025c07b003e033422281fd02f64b542fd93ed053600b434c8225053a316c6268c3b0f2a205c3b1804b04fe14fc802429d844a305203dcbb3053601ea064c34108d60324730814113721d043aa89cb005e49ba14dc01f04e22ecc016801f04e2140c03f93e92aca38a40d387c3178e2f6c52e866301071ecc04188fa805b007c9288bb3005a007c928807a805b14cc00f9251005a1f6414cc6990fa9012e334804a816b0bac05a4085847a021207ec3f301f90a161118284852f44fc1704289884227d2140c6690bb90996334945484bb14cc4724061888a018207cc0f917bd02ce21580b284af265c4a6424384422622064c0c912c9090621d94ac841f106432741b188721c9a01dc1f50075061e2328cbe82ef05dc3c2405986c60162099c4210a2101860f980608207111476440ef88421b1205bc50f0759023e341820e80b7143c2af402d805a2f1c5f0805b16ba01a600f875901a219ec2238611117602dc714894b27d2245407f81030372094c151808f00d224ec2e340b7a1f611b4a7595651c521a5c3ba92f1101900b600f836300fe50ac0168bb5044a2d7a03fc57b00a500b6068843f06c61d64308805300b62d7200fc02d003e01fc3958b7080732114006402d80fe18bc00f807f0e562ef4016807f002a00e4099801f00fe1cac0c3402d805a007c03f872b051100e63d5923f0dfe09141238a590072003c35e8582805b00b400f807f0e5600545c98be1177a19941f687230f22227a016c01f005a01fc3958015087a19dc40891cf267a0dfc5c98a5d17b603bc5c1402d805a007c03f872b16b901fe03f80b71959035e1118ed4816f02dc343807f002a035c0d88ae9197631ec11181cd886614820d8c01f04ba06c206bc1b100fe007ca4880d7039a32ec6508783195107360d881cd003d06c603f8b7081af01fc06b40db87da50b205bc02d17e601fe0d8801f01b602dc0168015048231341118d3d090e37bc4568845128601fc0064241803e097406d8bd4836302dc06d8b3a81bf08f469f40db84861a1c120843501b6088c29040db84820a0400a82430d0e07bc00f80df01b602dc314800d03622c1a120c0db0c52090c14080150ec6007c06f843b1a960e8c12b41b18cc216f44d1918302f606c41204243803e037c14080db016e00b400a8243182a2b5413286290019099634189a3230605ec2d186b70cfa30ea121c2810485037e14080df0d0e09941118187086214845f04289805a03e2140c01f04ba0a0405b802d002a2e4c21880f916ba1a1c3c98a81120a22045e7885b047a0fb4a41418188c220440c04281803e099412ed1f501c3079c41b40db805a005406d80e101e630cc3438d25086214846de40db84ba02dc00a80e10ec6036c34382230b4a1a64140879322c10a062d286610d36241492d8f13002a352a06dc01501c21d8c12e85a5003e036c05b802d0d3230543c9828102f61adc9bd867d227e16e490584ab18750a062d28c5b04ff181c8c1419d8cc21a0c0ce425d802a038405b802d15aa2c1c343825d1689038600f80db0d32269431940db805a038406d80f329562d443438521177d036e06d80e10b4a00b400a8b5d0d0e2e4c8c18be081b7038405b8ab5002a2abc55f80db156d03865de80b7003e00b434c82650b4a2044319837f0cf616e40708ff912c63dc2132c0b71579097616791828483296c598421d96be088c55f40f981f22d720cccb4b04462aba0a2c1e303d502de0cc8145003e02dc1209491043a10d43328015005a1b543f0894711ce))) (q (ReplayFast.packedGroup 6 0x67c153403b807600ac0538bb280634944018403b800a014c015896b0d46240c92a856f00bd001601680610096001401cc22715790016015804b00c21a6455d956502421a0c9f481b9034e001400f8447129611b434b8e2906c62e5c1aa87b307c2019403a8677137a01ec45d877f007600e203dcb97003e111c34c8abb0fce020c084803b0efe05dc03d408395662ea45bb85a30cc61154126407582622ae2032c7b324ee24d40d14061800a012c016876b089219fc23f819500ba0014224867f009611fc0bd92ab0ed600ac085801f000e03640908163033a20f435c404b805a018403a804b000a0194048801f0eb22af40418591059e10744d3852f1095020e1f580828123007c0328061000a01d433b804b0186208c1f583632a061a8c1948335121e22ac10f80911705030e0308abc812329741498ea5088e11b40fa93030a9242bc3fa408f96760cec6564075805a09c4341806104f601941f58903120a243c44088ab08fa0ca40328061003e47e4228840507d610ac002844700ea1d6445d878906ee08ec16d8293170501d68fc840b0812382c034cbd5179e22145e3406580562ecc030c04b0ed60012025c02d0096029c0158061024201941f5806900ea094c041c33d2a0501d62158453038e216c3318dc080d3019456a88791152239c0804065803e020c002804b00ea01a40158363185a00ac0308121107a1a8c482890311a6159c92a80d51cce023c3ce8449012206c46a7866300c902467f280ad03e62434149846b03124c0c372823704aa0e3c83580e712bd023e0158ccb0cc601946664083805630b403a80690056018409094991e9a240c46989051b1201946c94075814e012e015807500960184090842b16ba02445e3404b80c201d4025842b0056048447981c708a62d72025c0610056001403a8abd08560484341808308d6007c22382930eb222ec5d18b5d12521e5c11b804b031604e4073926714b9020e1f5842b16ba046c5c1407580562eca034c02b16410186003801e80bf0b0c564405788a60582002c02b005a007c00380050242015c02f844504020d8c2198061044e08949288069034201d47148b11161a1e0c587407580560432030d251088a0804016800702421a0c33288c10fbe251c473826e80bf00ac0168699157638a402f822703422ac202fc1a1172d015e015802d003e001c0908845000b007c002802b005a017c07880570bb6075202fc02b005a001c0908683044a089c56b81d527d238a492881a7162e07fca4b808280af0014015802d06c603c42368e2900be0752002c057000a176c5f0400580ae11b434b802d06c620fc002405f888a00e2002c02d000a2af45c283350422264202bc005005a015c3318be124a20814a2940578056001c090842b038e114c62d40058056001466b80570bb62ed202bc02b005a001c09080571e9a24142fb890311a62c8c617806100be362c6ca806583de1a0c0768285011e149c4a7840b0c02225a02fce31131a05ec9628d9c800b00ac02b802d000e0484591836301ae30bc34b846d00c24984002805f1ab101860158bb480af511c78f898d10bd00ae016802b003e1e3400f8057005601842ed8b9280c3007c015833f0f1a531c00f8007001a015c0c68061033249445838223182e302c395950b181d018602b801f000e0034015806100ca015c0c6802b003e0cfc00384610d324944ad392c90b6a034c3b987f703c207a40009081024a1814a1790f480cb015c5c94061800e003419f8ac50ace2be43408abc80af00ac02b93e900c2007a02bc02b00ae204499d801e80af015c0158065003e261c003800d1046179403a822328a6030c96a869b120a241c610925b1052068c46240c3ab26087203ac01f000e01d4006406580ae1a6400f925101f101264a5867d00924fa202bc01f00ae00ac9f4806183c245ba02bc02b08c2015c0328811003e0cfc14980610935019600f81f100ae00ac4478293067e10ec0f9836308c21a6435d92c90d02030c403817720d644a441185b50ffa442432e81fb20be0dcc032824b02664d8446a41f180ae029e928801e80af1a6402b8811014e2812069c293067e154202bc01f060621145f0402b805a015c029802b1022034c84594c7033207c41a540d38056204434c80d31409015e015881108c2083c21e836300ae00b412e42718606007a12ec0d30056007ca06822b978e2af45c1822b16b9015e2c493f5005a1c4441b94c727d2252c02b83c50792001c97892db057a1fba069c02b014f20441e0801e80d31994034409981323112015c02b00a60d8c00f843908c200b4714803880eb2d140d08b1480734fa40dc8697164a252c0fa88991e92109c03a86cb014d00ae00f802d000e003434180390e564944015846505ea034c8c18d0280571cac9289401005a001c006825d04e200b4003800d24a21cac341802d15aa2cc459d81ef0b7a0f3c0158033058a2c1a138c0d7189a30ec129950a84bb494412e8c5b0456375a12ec02d168900e6016801f17c2097425d8465005a001c01c425d97c2199412e857f09922d7212ec02d157903be077838e800b07d42228b2502e6001403a406193ae0182129c5a31875085e17b8216836306c461242138956084a10bc3df0c5507fe12e8dd683af1eac91f81fe839b53749f68a06819310c40644077a5ca) (q (ReplayFast.packedGroup 6 0x27849e083d12882391427f40d9800a114458283351c35020e002801f010650346a48b43058a014a041c005003e020c05380d78152030c1928c5901ab08845a140c3800a02bc56980e9162502a60028d0b1826028c07440a7800a30ac58f804b1aa9020e00f807d806201f4928808280fb11140f980a30326325c03e83f3057e0b32051c005180e2c12041c0051a8e001405184b2809300146a3401f8bfe007c04f804880eb01ac0f540498106029c00280830fb2007c1b181f31c524fa423681b900ea02f4024843b00661f243c592f90ec2109c9d587b3001101d60028e29163e2c4c3d980490e560f8403a93311671020e0418d030ed6007a041c01f010617fc04fd3e9037211b44a586730d2207cc7238df9193202a432e87810d961732041c083003e027c002842b08de0d8c714876b27d235dc85c81a70f6623ec44688a50da502f60028734813f007c0028e290ed64fa44a58da71aee069c0df82d308aa0d541f087b3076637b4444892d0345020e00f80830ed62bda041c0bd0106007c9dc876b27d22c5c4ef81a7013e02ca05ec01f01060b743b58b228107001400f876b1685007e05e862d01aa02f43398083003e31344bb80c281ab02f431680bd0ce6020c229868b003e10cc0a180c387d611bc4d1927d02f6232428440bd8106007c053c00508de026e3ec8817012305b45a040838106530466a8083298230b404194c1010618b404880eb0106007c3ec836311821d8c04d8509069a40ea04dcd9b0ce6111423f817b1345024604194c11641020e002801f0fa6020c6698c010e5607bc3458cf50b7a4ef433489a3127a226c0bd86b70cfa23446724083800a019462b8005003e1f640b688170e56118407580830136024433e86b702f6268c6f5409b800a007c3ec816d102e03ac230808301330d2c3404091800a0d8c00f87d9102e1cac3b1843b0f224be403a8761127a250c828925511c6384c725926d0cbe4dec79a8d6a8107116434581ef0e56494403a893d1286252492a887b110649b410a81a7011a1a041948082811b00146ba408388761e4421987d30bfe07cc1fa8a35113a0a3c213835d00f605ec1f6837880f71cac9bd81eb0182023203ac005115a4ef43358dc680cb00145a0405d866a11441108df71271015e33389a0803f007c02e8d02803f017462d8065003e10ac02e89df00ae088449c925511424962032c05d16890186345880280bb0d8c02e802d00bf001467f405d80ba0d8c016c80f00590176002801f18ae0014215868b10062d0200fc01f00ba0014928843b298206046fa405d800a007c1b1805d1b4e30bc5918cd701d64944284834d0c5a23043b1903a80bb007c00286d91b49014e002872b298231646808ded1aee012e07589dc80770d541f0949c805b4aaca42870324ca1bbc33f81f30d1e536ca7590fb0f5209849a185f50941007e1b1802d007600e400f80050e56044ca608dd518b216d483687630b2e1bdc8244039a81a00e201dcda9006208cca6d4031800a3692016c02d00620d8c01c801f000a1d8439594c125f2375462c8d0119721d8c83680eb01623ffc7259050807320445034031805a14241a68031007230bc5918d9d19ae1d846c58c93193203ac0408e4b207100e600294850a1a3662018c02d069a14241b185cf00621d846c58c93010223043b191cc806314340028d90805b00146c9940d2982378a015c0051aee08b462c401f800a53045a140158a721f6a003c1f313810016018801f002a001c236800500a63984ad0802b129608d439f80391765001e0168031003e005421f802b0d32001c55d820102424944192805d01e2042c0b188232a15007e01680050056077401d801f000a176c029403b800a00ac01d8afb0446302201dc225044e2b12018c02b0d3200c4235803b002a398421f8293005a001c025806100be00ac018803b002a11ac730802d060601840258a5d00ea04049288abd0ace026462d4061806200ec00a846b1cc2012c015802d060601842ed806500f6243c4558a5d1766156455e406180760054018846b1cc2012c015802d0606297403a810124a2018203dc0bd1e9901d648788ab1206495447e8c2d0ab22b5202fc1f51c0e017a032c293087e11ac0fa8e070d2e398433d875911ba24a42e181410462054c26a40618eb627f202fc8171cbe46e4072404b887e0fcc0fc80fd06ae0b3475f89fe807700b400f800506061a0c0258d4b0cca2c1c01d818d0ad21a82025c02d009600145c9404b809600ac4ce801e809700ec0028d2f160e198c5c9876b182a25ec69b403b800a00ac68e4031805a0014232803b08a2014c018801f00962b54466806100be094a030c01f06064cbc62d404b800a00c400f80530096017e9288b5c8097012c00280310076014c02f88cd04a61a8c48788ab08fa08ac1f280a30065017e002803100a62b52025c0050062014c60a4031800a119401d801f0062012c9288abd01362f82025c01f0606012c7a68663099d012e232801f0606012c029890324aa24e447e8b45162a425c1f983571cd608aa025c0610cc619946984031803e017c0028465006249445c940318d0e00c43ad8abd009609ea030c0d7160d017e0028053003e0c0c02f86631a5e25a41158e030ace00ca02fc00508ca007c1818f4d1206495449c924f166900ee016803a8097) (ReplayFast.packedGroup 6 0x34dc4158861119634bc69e82e31a49002600487b30065026660b8be5181a3974605408f8c62007a042c0b5182d02065848b01158a2bfc581842f00c3149c04340578cd2084a02ac3392279006600c94c1003d00e61aa83e11fa235a200cc01f0c5a007c016801900aa015c00a83eb0f22018401c8081011e2974656844f0109020617780a680732c443d9803880c30aac0194057803e00640168055002a015c0308c27163a176c3708c8b0472360a030c4330ce600544d1936502f6250c23f8829088a068c63f8b0b18321b846a78e5d1aa1015e02b8d9a80ab01540308def002a297462d8b450102176c19d8cba8103068ca1d80b280c310ac34580571ade026459e4057845a00ca02ac0151ab22c8c6ce81a3045a24bc61788cb0bb61b846498d8b1b2a02c4040805680571e4c0f391f68033007c3168055003200ac00f802d0ec600549dc83eb0f22029c055833b01a6088431880611865034e3c8835121a902ae5f98cad04421002053c79107d619cc0f9844524a2243423f835302f6268c9a7941910fe19ac92a8dbf105630d202ac0190056007c3168791086619cc6cd89a326ca05ec4a18945253e11fc4418877015a111402a8c90810f1a2c0f787d304bd006600f862d010e00ac00f93b9005a17fc00a80190ec632ec19d8673014e313c3c9835103ae02ac89e40a7810e00ac00f802d0bfe005400c876319760cec339822106a2075c86a90ab0f26037a00cc68f08c619cc0f98445052604ec8a3925125aa24349818019003609542e6865d225214c494d930f071e1afc16381b700d606ac77b4087803e00b46d4402b803e4ee40158ad480730fac8568b3a805700ac590803915d2114c1f587912a3e024c11e927d11462cec43988810c06326201cc01f005a2d12015c01f0d1e005423186730bfe07cc22282930276451c92892d502e6243423f93030032006c12a85cd230214c489486bf25364c3c1c781ab049606dc0358ef6803f00146a3800500561f6400f872b0ec641b400a843b01a60e8c05380c301aa1b8401c816d067208f489e848d010d035600287d920da1d8c3b092f926ea45fa01cc00516262ce41168ad28057034c0538015003e00e4370867d0d6e0384002872b005500e6002843b07461cac01c8cb90ec24be4836876304b1034e00280a7002a007c21d845d0e5607cc14992510d76176c8b7933b067e201c1ed842706a605dca0680d501a641b421987710ffa44a432e865f0fbe250c441837704760b6c4b888d500364d8477e40d5800a1caca06802b805637b2053c015003e019405380050fb210ec8e78681130e0e8c1fa845d0e5617fc0f9906d0ec6030c06a867d25522ec435b81850f72153c75f85f90fee1fe43c080ef0cba01ac2ab823d0dda09a409e8f5681ab001406187d920b61d8412c40c3800a32da053c09f115e007a04fc0051be9026e9369247075d0266110818a810b10cc23b94590c7a09aa00fc01f000a026a030c08501b621bc49b401f800a005400f85db041a369c5a18e5f197238a49f487ad067635dc0d389eb0165007e032801f00c101b60028c5680c300140188c57000a1a2c1108cb71bc20fac19d8718803f0194002801f18b2369c229822108560fac96e8de2803f00544ce8031290a00144478353003e312c61c83eb0f26199c8fa817b258a515c9a7401f800a088421583eb25d9005600f801500c2537c6604061802a530400a85ff013e0054a6f801f00da0264053842f00c2305205acc0f00ba1372053c01529be007c68e40a3a9be347204cc015003e537c0168d4a80db0054a6f801f160d017694582808097001462c84b301aa01ea00ac005003e012c0c38af3064a325c93485431a02192467a80151802498466382ab1242334a00ac005015e0c94680854319ea1e3c3e992690cbe21a46728c97015a07bc345822119a6017466389dd109a3bfc09588ed1e1e496c00a405d858a1d42029c005163e039c59c404b803e012c9f4894b08da014c02492530a8a0d2a029c04b12964fa40298869192e15141f84053800a012c236869700a6007c7148b051a16217485c8d1b0f6631e485694c51a7602d46964053800a007c025876b0d2e11b47298d488097001400f804b00a60264002806d000a01743958d3b064a37b202ec00500f601740518005015e08841928c5881470c945a1405d800a2c146858c132172028c3d98a0f00b9014e002804b00a602663958dea80a70014029804b003e01b6036844100fa020c05782210402312a041c0050a862ce203ec0051c6501b60028d1b000a10bc58280611825014e025801f0106001403e872b058a34ea025c01f00da026402580530152029c23087ce80a7001400f80990096030c053832500a62d0a025c005160a342c0258c128187001406b409980da007c04180d90132030a06cc7d90b9e07cc06c844103260d5c69a83f3165a1b3c80f8c9681b3028c06c40c3800a323c58f8d1b065e0a443c78e628107007c04c807b0ea2001463c8b05182610b4030407b800a369c1928d1a80db173c00f85ff01061f6407280a9014e118435d80c303260fdc9298c972682040c16380c106b20d6c528848100f61e8c03686e91ded030e0028d0b079e304a054c0050152030c0738221183e28642f340e7800a0aac58940e5800a1f642e784671a8e11140c9835707e6)))) (q (q (ReplayFast.packedGroup 6 0xa2a077c33f01de0374434807a81df035c0258015091603f41a1833f08ba03bc07c854310d2325c24081930a9651049e293091e1a051a077c2c12a7a1a5c9f4894b032e054c187839f101a4bc443680ef0349040e07881018202017a07ec0fd0599012e1a1804a81af0d0c06b804b891a012a06bc33f01ae040400a848b074601ea080c34300c9035e1a1806502020d0c19f8329015e005c08180f90476030c056809f0a863c44434843501ba035c15886692945040e00b8343192e03e40574017802e01ea080c45d086e52d2063c345192e0fdc0c9875102aa031c9a091eb045209da078c811002903be35e81ce81db2dc49a98bc681d327040f18a36802f1acc00b80e7800e05ba00bc43b002e03a4101864924c1005e4a5801703b2041c06380bb10d62764073401788be10ec0fe82030c923c1c99380ff0322005a074c0c70176072a073c45f087607cc10d845f087619240fb86b6819319a406440e586ae325c0c985fb0882052a05ac357000e064c2208543064a05bc16693c103920f540f58629204d02c621794508157146402384c68127199c36f407d8a4e199c25585930dbd01260248093182a01f46a580ab0cb63472055c46f00fa352c5c980250156073203ec093182a01f4ab28d4280fb01240498c15016201f468e40b1816a01240498c1527721a440588d1d0d66117c74f84951f7a18e493984e2816301240588049012601f460a409381262e4a002c00511dd008e002802281c3001417940df800a4dd206ec00525f102be00280ae81b7001408e40d9800a2a6206bc0051b8d03560028df081a700146f040bd800a374a05bc0051bd5024e0028d472982024a058c6271a8502ae0028d47016202ac60a40b1800a351c0588d3d0c620c5c09482eb1a4a19e49728d431a6e34bc25584cd0b261abc8fd40b5800a204c6a340b1800a18b46a340ab902600146a380b1012700b400280ab1a8e02c468e862d000a352c6a38673105e31ec2298d3d1e2625244558092816302ac0028d1d1a8e189c03040ab804a2e4a050c0a102920372054c67324d20092053c7bb1d6d028e2359166813701c427040998702237a048d5a1000a0bcc1dc408f835e4954444809a810b0cb4438406197b6018403dc00517bd0186030829f00d24ee491493e90f1606e403d849f089501ee4a5846d03ea109c9d5810480d301845c9807b16ba2f840f7868b0ce2536c40785910b5616b431680b7179e2f1c5de8bd5099a149c33384ab037616f446f88d311ae01a42c6860904123a0a03dcb9307d62d74229862d17aa0cdc93e406197b6018403d8be080c301845c94083ab420ee2030c00517be01849dc80818c5a2f541558a5c80c310ac31680810b562f1c5ae8bcf00c22f52040cb7116ba1e4421581ef0fa62f5433485bd09ba021c49e89430a4a238c2ec84a900d219bc4da407da7723434155862d1a7901ee5b8800505e618b4002844705e60ba42238671101e1fcc3f8874f29d6043c9f884a0809f001424f82f2804b001c0b786270096009440b404183922472012d1f503ce001c0b795650012013c0128351006201ec19e90cd226a0884020407b800a2c140e08ae680ef158c89f4053800a1d8c48f404b800a0242020c0051375009600283ef07da346a004c00702de189c00486bb24a2001c0b786b30e5618a400289a50ec641b400284c30b722d6c3969111245a484407984e709ea48948338fa8803f001c313816e8013001c0b786270012006601980648013019400a803100122674003816f03e61a4ca4281d1003e3b7c3aa8018803f176c1f7806d000a08840f98445121a00543f2878905120ca423e86290c95006617c930f046e4aac2e480c10fd100260048033000a11141008009160a2bcc58f8b39168611441f5833124f900260028cff000a001c0b79565006201946d7800500ca00c419a800702de1a4cab292ab015a494400c90b908fa00244538c390d6a310a00cc0050cfe001c0b784670c5227c45ad834f21a50056002816c8013001419a80eb0d1a0c2a003c019002a001c1fb92690c921174929878d0ea20c9439585ff00124974157830f2882276a004c0050032537c003872b002a1104434832507ee1e343a8876125f2064c9bd85ff052a07ac02082491c0a0022003c0250032537c00387510882080400f80bd00a5007e00280250032005423492690222069c00387510882080400f94df06c601ec5a18d771972378c6f687b3089e0f94216833b0d1249dc36e8476804b0014003801f0032537c1b1804b004a02bc43485430ea201dc110807d1b0e323c226878f025a20ca03bc005185602a4625402580320d8ca6f801f0096001c3a88024800f007c00c94df08820d8c00a82930bb6001c0258025006700141b34025800a0d8c58f80a90105007e1928019803e5304012803324a20054370801900ee305463d8243114249544158d3680ef0064583403380323472012c033011e006400f80150bfe00b4347846b0ec21b5468e8b070b6618b433c8763004a02649dc82c100ee074c74f8191253e02b40408085074a341a042c66b2636251446789a11a6627dc69140819a4e343c1f28a10804b114c1108d3d220a43bc88b80250ba641840f28f43027e13d48298d268067007c339844508fe05ec8a380ad25aa0054177808f003200b405180850102) (q (ReplayFast.packedGroup 6 0x104003806504a2008c1f3809301860a4422a843708c20d0c07e84350fa607d4ab2878b04b603542138eb50f660d4c2b54007811e00cc00b808f0066005401c8041013e02bc02b94c5018600ac04683e70166094417284850fa6046403680f903de03ac00380970326325c39f869d05724d040608635148e01d481a40af8072023c0198041013e1f4c08c80c700da02d40f780af012e01ea063c08f002e00ca05ac7d300da03e40f78869012d02ce015808d04a20b948618e5704b603ac036408f802a046440880248073038c01c81190066009605a80248073019403d808f00920384071803112b609e406a803900d9023e071803101fa10bc3e9802b011a113c1aa83dd00f6033406180c7127a250c4a48883115602cc3c3805f08d6568403681ef112a0a3c150808f0f2a035431180b6819b03f4015808d019a4b0c22281fd020a02da071c4610221031e07e9487277a015c2d380b6816b0c9403d4097809210cc015808d0e56002405b80e3018500ae05a804901ca025c0328e2901f200240618431004a00ac22d95a700820a4439580b70f2601b422c80eb05ca0ca400a80070d3a07bc089884911f217141a987651cb245da05ac097005602d4079409780f600ac04b845b0202043407094912b4e03743b080c70045025e0708031102e03dc0368039012d03de01894ed009e0352079c10701cb03940248e2900da03cc01880f700ca034c4159255114221e207bc07b01e638a403680e5009200ac07e80e10062205c1f58103075103ce07280f30056116c011811081e738a403681ef01ca01240158065002a01ec340800700120ca4020869d018603ac22c84310522204442488f9013e0d4c3b287d322ed03c6078806481cb02bc032802b01ca01ea015c02b07ea00c2015c02b08de0fcc012c02500f500ae079806d01c211bc1f9881721660354015806081e74fa4070846f078a397a04bd0b301a9011640989010686125422e8493082a025ca978ec32452043402286270c5a18c40f4832102ca059c89f80f70e5a0e9c06b80f32691025e2d58a77012e19440f081e702f1046e3c98bd6822f1e441174111ab4e01ea087c67101c104361fa810c808b09143d5804502cd04361a184632b4e1254409807a8217037c08b410981260d22080c093252d019e1e68067101903fe285942881af035c40089f31389021e0438c2481b31bd41e34093868a024c9b3808081af200406b84f509ce3e5206bcf8909de47f205ec02d1b71026641292eb0941024e01185fb00f5021e6a88ccd1b1a0f3c6c7408381fa1f4c0708057192e064c2fd80ad01ba030c1489487086a0ad2040c62700ff2ecc0278bda80d32f543c78be080af015c05e8d8929822f1a02bc0bd00ae013c3138dce80af02f423780a9178d013e016804f00ae01ec146806c80af18b4016404f805a18b4029402d80d200b402b85ff0d2248a4237837d129603fc3568631009e035a016c02d16b9015e2378080805b11bc034808100d211bc318802d00fe3132016d4df005a16f4a6f804926ce11bc041807f17e630cc62d80571875020e17594d30386316a040c0e1010601b2034c053007219c410385ff0102164435785ad0b5607345ea8069177a2f1c5e785bd0886040425585270fe61e243a08092810300e4a6d80528073014c34581ef040e00e45f094df03e619cc9b3804907d618b46f787630f261a3c3188dbd01020a0c52e8467010e375c26980cf29a6105426b81e503ce076c297815f04ce0d92043c7930b7a14cc33384ab0ec219e40dd8ef5242a482c29b88de810336f46f787930b56375c33c8de50cce12ac29381bb1dea026201cc05300720fbc23785ff00c210bc345845301020fcc1ab862d17aa16f426e8087215a24f43d6925511ae119c1e981a7042a18242c28bce8073014ca6f862d26ce10bc02483eb00721d843c884530ec603642de927d134619a426e808702f6250c94f88e3105217643e887ab066e328429c827d22fd03662298cad2a1e0cdc3bc403980921e442d584d30b4e534c20a84130ec605ec0f2863103ce076c4d180391f0236dc8f48a5d09de0f4c41291e280a71a2c0f7807b01c2027c3e9842f005649a443485430cbe02f405b857d0a4e034a015c0e1013e10bc237881701b201241f58791020602dc02987630b7a268c856866909ba05f4043802b0f5e1ec44a194d303c2238c05e90a70bb214ac29481ad0959040e070809f085e114c0f785a72586065464c80bd01ba1d84061907b015a521c4c98945081a0dac4f140fd81c2027a032c065020603f41b180251579040ea608abc81fb03f402441018ce23b2a07ec06529be2af2077c151129501fe027894b01fe5594914869106fa18b4077404f929603fc9f481b9135648a403f804f2aca11b418b869103ea16ac17580cb0c5a3a7c0ed806102ce03f42b990b111b60d2207ec2bd069210fc11f87dd084d03be35680d7a7d206e44a5846d03ea035c1f189ee81af07d4924878125cd012e31c93631f79010602f833f0202040c0618041015e0124020804b01ae4a62020c0ef00960d0c19f832901be012404f8f11017a03f40468041020f38a407c4041802a122c1a180070eee19f400686b7030a153c02040fd813e0f7c07e872b0cfa02dc35b810582f6099207ec09f002a03e4a9e869d01a61a249f481a70f66) (ReplayFast.packedGroup 6 0x10435784b081d3001431880351dc2001401a86310e021cb404984db0d7a55da072c4c322e20512069c0d3240202447c640d3814e034a071c0692b4201b2070c0971e7d035606a8f3e81bf44fc4be816681b3036406f90ed010a43da06fc09f011e43a206ed1e523ae021c8ee40d9a1ea43ac043910281af013c90d40c99f1e02147cd40a5814a032206ad103004643aa069cf99010a3e8a066cb5504422eaa060c3d7018102be0578b5c8193155c29840c78d5e0012060c70107a902ee3188004815b003c2634075a8522a9c0b2406980d2030400240698032015c05d800506521f6406382910e8e10d4a43894510ee0acc05692351026527c03a866d00d1031e002809329822dc2061cfa9245a024491240c1a82a53045f040758cd61d1c148883300ea24f443d8889047a3ef431c80490f5a1d941548a4914b902f67b6815e81770d0c00294c1170502de3898daa80bb01749b240b58d1e0012059c08f010e482a057c2211765008e27b80228157168401140a98b26008a053c4f50045027e2798022812f13c4011409189de008a047c4ed004502362758022810f13a4011408589ce008a041c4f9004501f6391802280b3145402c406188de018203dc6eb015501d621a826280db0d24049834e80bf017c7a09103024e405a02fc05f208a048c7cf405f827a3ca2006c69d0242530c00640598c5a45b2029c66f0009001e070805f0b5a008c391809301c24d9c02f85ad0a26001c0a884470b56014c357806d03d218b40f281df127647bc88a805900f601f403a90a120b217445d6407d8366038202cc44701c20ba4049805f01c21abc223810f0fe2001c49d85ab0b5a144c3f9862d03be445403d87890e82189c036802303ca05440ab8591036601d404380591f7e402c82c807d01b501ee23991ca80eb4fe4104904e80db017c077800680b3333c61380591b19014e0238052800f03840878447289a038402f86af0b561b6c2d680230c4e001a02fd4db01c10156396804080a74c5c06c84c4807f008c01f90f2809f133401140418a46035c01140198032001201cd415000900d631380048047008c5de403390260012011c0231afa5304002402388de001401180050c4e001431680bc8063536c002402b8c3e0012012c62d0009008e0548bbc803b02a400240198cde16ac8b44017826e019200ac07912460f34a5d94388013045c02440078132129a002c00500ca0054003801707ee123424480490032027c3c8807b00121cac1d180c301be1d8c02a4019802e00140784017800a009400c800580f603f4070800707b6001402483f70bf6150c00e8c970062030c05b80dd015a137419b8982800b001400b80fd0fa60384015808d06c60d542198023006602dc395828d258608042d38c99006201b40618413082e0374056844f03de0c7c042805e8067001c1ed8035019a00ca01ac03500be001c1ed80cd006200ac046845501fa19a40c780c2806b0d8c0118005002e03843b4838b00da00cc018881700a64eec06a403381fa1e543348433005602341aa836301c2001c1ed949101be03741c4400581fa001c1ed802b011a001401a804906aa00cc018807b29221cac12b8057016e030c06f80c8806701ec070846f102e00d40248005006654f403680fd000e0f6c015808d0ed2040c06180b70e6e09943f68056806b0014019846b0d2603f4070800707b60fdc018881710121eb485680b70a8601ea019c00701aa00cc1fb8038806701ec07e80d5009e00c40248791005602343d9800501c21cac4f3825704ea1d8c3fb80df230d001602f8765000e00ac04680330f5a1fdc01a804907ee0014128810908e900d61b18023000e00ac04683f9042e4e4406140338066017c00b80fd01c2001c015808d102e0fdc024879104a200d4ab280d51c8245543d987a5236100d6015808d00be001c070881704a203f41fb80490f22123400b806d01a61ff43ff80f51c8245543d281ab232240dc8d5895304fa092c898403380be001c1ed802b011a4fd403680330d26034c06a80f5009e512401883f7009100ce404846100be005c015808d000a09440849192802f005c070800700560f0ca22803301aa1a4c2bc8034806700cc01cc04f006100ce0158017122a01b4127808d105a03540d78032802f00ac0038017011a56840368457049e03841ed80390f5a01d41fb804906aa0ec44458881008101d600b802b000e038401c87b70d26029c70c8ecf102e0fe43fd816500f600742ae404181fa00ac046804906aa10cc3c8810b0ed201ea01cc693014e457ca11846b10124c3c30e881709120c4c1fb8706802f093c06a8017006703f400383db005602343d9804f076a00c444583f724b601249de807b0e5602da00bc02b011a069c0d78c8500d9001e01c801700be010401982ff000e0194ad0846b004601ec0f981930882325c4ad81eb017601e407440418072001c032802302aa325c03d40338072001c032807b0126008c070801d192e03743b091eb1c4a09da00bc02b011a005c018844f000e019401c8023012201b40f7807b0882007404140178072001c0328023005602340208343002e01b4019882d268203540cd83cf016d00ce00b806d0056023401c8041000e0194128802307ce024c061829101fa10d43e98329218610441a9854b00f5005e015808d0072))) (q (ReplayFast.packedGroup 6 0x27c0429226808702ec02c86e70f6a1cbc099402b8006004401a80bb004f02ac011c0bb0e5900360068023004e3e5c7d0808f1f4d009e01380830122488a013d22b012e4872006c0230022009c39680710b66010c028802b020e00442b1817f006a00340278ff1025e0192027c097009e3fec0978ab680a3041c08890a500a217cc2a9805b0cba1b040b880350b9900ae87c8097221d009e0638fb08047009c396802b018e3ec401180e880571cb401380e501e1009e05680270e5a483a013c0871f16018c01590b10e3e4f54013406380c617c407b8fac810f02b404340f7904a3442056c035004a018e03192e50d7a02b2043c08301ee4822038c071241e3e2c04b91fe80e301c401180871f2d042628b897c820b004407d40fd81fa023c04f907081fb41d4042907281c7038c39680fc8193032405380912405038e0088003004a038a07ec011000600d403a802501fa073404040fd80220294093808081c7037c05a812c8143004400180a1238902963b1800900d101c6911808d1f4d004e9ea8104802301c405280fd01c6000c01280350982130c36086bf0026173400840718212050c08f80a501c601c4063813480e302940718070821302940718003021200d40a64109820e03f4063800301c6029408f81110212050c09ac005006a0794089c11b00fd004608881070021042636386bd098213142f180118022003c2989148814b04440838109014a1b1c0318112823b445408e8f468227031c0ab811301c6050c0024109828604d4089815701c6031c08486c900c60012084c035004a031c089815701c6173400d92e5000b00140848087012e3e420a1c0e30e5904fe0278004826b197406380350832000c20f849303e601fa08ec02321e5044e07e80e300060eac89f9091009a0eec35f810f014a04442f1865d03e6106421284b505b63db2084cfab011a484a02cc059018e00940ef94092a4a0152034c0690212027c0429224821348040479210816746f48df808f237502ae03a80408143470404391bc80d348b4059921e80b3050c06380590e5a0104012940880b3031c0a3811d00b21cb40f280ab0212031c46493eb00d20c1c16481e9117901a602c80a1037a050c08e872d00ba02ac063806924363fd48e28135156e00d4027869c80d3044c04391c100d23fba089cfeb237a01a609a806480b304740558143018e044c02c81bd0e5a036202cd0f500d23cfc875809700b2440a089c11d0226086401a80e70066024a08ec035018e1cb40a1813f0082079408e8144828f00c43b04145806601fa08ec11d23ea1d820a1c0c7006a136c0188756828354fc8ea413f808e4c5a066c0cd156d04f626f8064827700cc24a4077803a024a002c0770009040e081800480bb0174002401f803e001202cc059000904e695e8004808b0114002408181020012025c04b0009028e0518004826f19e4002413389420012098cfbd000904b653b800482574c540024129a13a0012093d4df00090496a678004824745a4002411f9202001208ed3670009046e94f800482334ebc00241178c720012089c6a9000904463538004821f19b4002410d8d220012085c6b1000904263568004820f1aac00240a980ae02a46c94007a862001c3ab4071a5c6000c038811e81f7000c03a40478006011c07d40ab8156019207dc04d02cd01de7ce80772442040404192270dd621543978709094101de3168f9d220203ec083920500ee01940978ff281f7000c3538a770c5a3e740839205216245b407d410780461cb491341058526172c18e410390263caa07ec5ab000903de063921881d30014357923c81c716b400240b18006059a057c0af0162488c042922a8163027c043921c815f483c8ff808f241102ae0558056812702bc03240699e7e023487a40639c9e001202ec6af01b1012679d809f1e8100b605390ec8007012400280030b56536c316862700d2024c0168d9b192236a421a805d02f6534c03f4049800a000c2d594db0c5a189c0718069065236846298de91be6114c33480630102537c024400381fa001404986310006056c0ac86af0d561cb407481d7253e079c06240038162000c00280f701d102f61238ef6800702c407e8003000a18b431880bd0e5a010433c80e981d20012080c101010a02447c841019f3a029c90240d381a6487c7d1808d241502f600280bd0ce618c431387010202079c23f937f0415040600286310c4e1c049bf83d4817b00143188627017a000e002815503ca4a7c313814f01262964001806900c2057207ec00529be03a207cc4630e02462c9cf40bd812602f207bc1db09fa4a7a078d22b014e3e9a072c09f00463e82058c0e5016201a41fc8443000a01a4174806c816303dc07280f1000a189c316863100d203e45d983db01622f745eb8ba500fa06a2058c453065202c41bd8bc28163114c1948669016103e600286270c5a038c62680f916b22d7c1558b4c81f3038c0348b4e81ef0394002806929be0fe207ad2eb26fe2032079c11b172903c604980ec817b4b9455380bc8133026400240eb901e001201dcda1185a364c6ab8cd500760122072c0e502aa079407540ef81fe0362075c005253e03a6034808081cb00d407480050c621cb4071862d01ca010435786a700d201b407583050612202a075c0050c621cb4071862d01ca) (q (ReplayFast.packedGroup 6 0x1c0008004800f000c05d95248007008c00080bb0006031c0038009023a02ec0564009800e000c06380010176002c7a340078006004400080bb27d2003a001c001006a003400a80130082001c004800302ce033c03f400980120052003c0bb004a003409b84c3008e001a009c015017600d400940158176000400c4013904a03ec05d860f004d00060ef8000801f031c006801d006a04840668099027d002e88a809722010026006801d000f4fa40494001800e4fa4007800d006a02ec063801d285200043968028800300d405d9429001a001c090801d001e031c0f481e5004a4fa403d85e9279e42c4049839f0062002c035806f0026000470287f708ce03ac016902b001204f480c40138c0a26ba003c00d03d20254396803b006a001c0088003001e01d4050805d004211cc0068d931b420a1c06b400f8026003c0869530801f02ec00a801b006a007c029802b004a07a40888027005e17a47028fcf00de5464007402f806a1cb4a14803e8057028c009401f802a006c2d94015806a006c01280bb002a042407f872d0176007c014c00d01260362009c0130037003404a80e2802700349f4801f0126006c01a8053021e02ec08381090025006e9f48035016a046408581b5004a009c00d880500520f5c70285e90055006e0128507003500ae05d803e804f003403b401b807e39042f4401580a602d4085401380261cb407740138e5a00aa006c015002600340198103092a10e41a54019806e006a00ac00d07ea00d40254013807a07a400c802e801b00d400680e70256079c120400d8072008c22e80bb004a00d400685330026011406394bf0ec6005471483f5008603e475f8027017207940264015808a031c012845d297e1d8c99d800d002614cc01180bb002a04a402481e5011601369428009224202ec237807d1ffa41dc06d904c8093009406380bb006a0264013c763018e01242b18027009a01f47fe8065025e3ea2026d11121fa025c7a340498ec6009c024401588ba011406394bf2676008c01a81df03c204c400a8e050179012603e9225242202347d44045801a014c091401380320036022845d017600942d9800d08720cfc8b78293052e004c0f48054801b1d8405d85b308ba009401a80b50e5a03d4076800d021202ba021c4151c01009e07987911031001605d80048037009c00d4037817600d4056870d0055009e0138091010643da015c0d50056012200dd0f501c2440a007c01b001e131c26186c10aa63b9a018d07f2106023c840402d86a20c9c0364017806e02d423380170c2e186c05b880c802f00dc23380b5008600b40ef8025216207840ed81c5006201343a586f50f4607b424c8941002d013601880b5073e01f4061936f00be019c77b4037806a00b40ef80252162078401b84c70d7a014201bc025005a42c40f080370086077c0f18ef7287238d41838016806f00b4012804d227e131c3608175009e00da028ca1b1ded013e01284c703be42c425a807903c23bda021c02d03be0094058804d098e1b040ba913f0006059403984b5006f02d42ad402d83be5494020402b81aa020c01640279e82023c79e402181ba013c042809f23bd001e05d872d0056009c01280bb000601440448007216217a435e93f7006d001e02881df03ca00ac0138021006a02ec0088007008605242b98059015e015c2a08fed011e3fa202cc0bb006a0412021c0bb006a00940108027005601440ef8011000601d49918011000602cc06c804f008600c4052812500b5001e008800300b24c8c00381050166036402780430032016e9aa93f92086082485040078022000c00340598022000c0a4805b000f01640038495013602cc06c80430151016e08d8011000604e432b852f135605e420a841b091e01fa028c011017600d400180ab01760094013802b0022000c0b280510d7a38645e040518022011c263404fa3b2023c8ea4043828211cc04791d8805702ec3968027005600f6001813a8057009c01280bb0022000c01580df007602c406780808077009405d8011008e045400180df216200d40f294d3073e01845d9402b9c52009c010803501760044001802b03ca077c06080b301b200ec0a48112807700ec0479313213e0824820403ba3b242848218473041230b2015c0350176004400180410e02262a013c025000602ec008802b01be07a4013402f804a000c05d801101be0594396804122ca045a015c01903ce534c0404027806a009a010c4a9004207a40154021802212a4017803d0ae602fc0109379005600d4001808903ca077c0a489ab264605e4a36809d082a106c2108061091e3bf401d403d80ae02ec01a802f020a027c042853d0e5a488a017c0bb002200d40018075002200bc05880430a6602ec05380850952013c06980511e5a00f425b85d7116a215c02d81e11e5e05ac0c1836306e60b547a7405b9e5a000c0088165016214cc0f58f7900e609cc0b480ca80a3004405d802f0952013c06980a7010a079c7bc84a900220104373872f0f8a0322027c02f017612a40088043016203440129309020100be02185330176027c04284a9004a00d400881e9011207940ef81050e5a03f485191df02d609cc034809f010a1cb400191c323be1d040178011009e00c498487632882453413691a0808702ec02c80350022000c0218075009f) (ReplayFast.packedGroup 1 0x1018e000c05d872d002d000601280bb000a42c4011800303c2000406240058046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40772 : (runProg 6 (evenMask 217) (s40772,get4 s40772 0) p40772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h20 h56 h60 h64 h76 h80 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3254 127),Z7029,(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4382,Z7738,(R Z720 u80 80)⟩,⟨(R u29 Z1471 29),Z5230,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2204,(R Z5970 u80 80),Z2204,Z2204⟩⟩,⟨⟨Z141,Z3564,(R Z7299 u80 80),Z141⟩,⟨(R u20 Z1004 20),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1637,Z5447,Z1637,Z1637⟩,⟨Z2382,(R Z6310 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z329,Z3756,(R (R Z7460 u64 64) u80 80),Z329⟩,⟨Z1177,(R Z4830 u103 103),Z1177,Z1177⟩,⟨Z1848,Z5579,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6610,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4044,Z7559,(R (R Z481 u12 12) u14 14)⟩,⟨Z1336,(R Z5110 u14 14),Z1336,Z1336⟩,⟨Z1987,(R Z5717 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2933 113),Z6836,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,Z7083,(R u65 Z28 65)⟩,⟨Z785,Z4444,(R Z7775 u64 64),Z785⟩,⟨(R u93 Z1493 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2270 108),(R Z6042 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7356,(R u65 Z221 65)⟩,⟨Z1096,Z4703,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5477 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2459 u64 64),Z6358,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z357,Z3821,(R (R Z7487 u64 64) u80 80),Z357⟩,⟨Z1197,(R (R Z4855 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u108 Z1864 108),Z5608,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6720,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨Z504,(R (R Z4160 u14 14) u103 103),Z7599,Z504⟩,⟨Z1358,(R Z5133 u14 14),Z1358,Z1358⟩,⟨Z2043,(R (R Z5739 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2991,Z6858,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7128,(R u65 Z62 65)⟩,⟨Z927,Z4519,(R Z7845 u64 64),Z927⟩,⟨(R u93 Z1532 93),(R Z5286 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),Z6114,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z281,Z3647,(R Z7411 u80 80),Z281⟩,⟨Z1128,Z4769,Z1128,Z1128⟩,⟨Z1759,(R (R Z5517 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z373,Z3875,(R Z7511 u64 64),Z373⟩,⟨Z1230,(R (R Z4894 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1940,Z5638,Z1940,Z1940⟩,⟨Z2734,(R Z6787 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z544 76),Z4212,Z7652,(R u76 Z544 76)⟩,⟨Z1394,(R (R Z5157 u14 14) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2096 45),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3049 u124 124),(R Z6932 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R Z7197 u80 80),(R u1 Z99 1)⟩,⟨(R Z986 u84 84),(R (R Z4576 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5422,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2330 45),Z6210,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z297,Z3708,(R Z7439 u80 80),Z297⟩,⟨Z1146,Z4804,Z1146,Z1146⟩,⟨Z1815,(R Z5551 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z6502,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z402,Z4007,Z7533,Z402⟩,⟨Z1304,(R Z5088 u14 14),Z1304,Z1304⟩,⟨Z1962,(R (R Z5676 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6810,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4316,Z7700,(R u108 (R u76 Z601 76) 108)⟩,⟨(R u60 Z1417 60),(R (R (R Z5188 u14 14) u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2162 u44 44),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3182 u64 64),Z6979,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3260 u125 125) 127),Z7054,(R u1 Z12 1)⟩,⟨Z729,Z4396,Z7743,Z729⟩,⟨(R u29 Z1475 29),Z5236,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2211 u44 44),Z5986,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u76 Z172 76),Z3572,Z7308,(R u76 Z172 76)⟩,⟨(R u20 Z1008 20),(R (R Z4659 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1645,(R Z5456 u103 103),Z1645,Z1645⟩,⟨(R u45 Z2393 45),(R Z6315 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z340,Z3761,(R Z7465 u80 80),Z340⟩,⟨Z1181,Z4836,Z1181,Z1181⟩,⟨(R u108 Z1852 108),(R Z5590 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2602 113),Z6654,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4134 u14 14),Z7567,(R u76 Z489 76)⟩,⟨Z1343,(R Z5116 u14 14),Z1343,Z1343⟩,⟨Z1996,(R (R Z5721 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2946,Z6842,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,Z7087,(R u65 Z32 65)⟩,⟨(R (R Z798 u12 12) u14 14),(R (R Z4455 u56 56) u120 120),Z7789,(R (R Z798 u12 12) u14 14)⟩,⟨Z1500,Z5262,Z1500,Z1500⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6054,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3618,(R Z7398 u80 80),(R u65 Z233 65)⟩,⟨Z1111,(R Z4751 u14 14),Z1111,Z1111⟩,⟨Z1712,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1712,Z1712⟩,⟨(R u108 Z2467 108),Z6378,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z361,Z3855,Z7492,Z361⟩,⟨Z1201,Z4861,Z1201,Z1201⟩,⟨(R u45 Z1879 45),Z5618,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6742,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z524,(R Z4172 u14 14),Z7618,Z524⟩,⟨Z1369,(R Z5139 u14 14),Z1369,Z1369⟩,⟨Z2069,(R (R Z5748 u56 56) u120 120),Z2069,Z2069⟩,⟨(R Z2996 u124 124),Z6871,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7149,(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4534,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1536 93),Z5292,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2313 109),Z6126,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z285,Z3671,(R Z7421 u80 80),Z285⟩,⟨Z1134,Z4773,Z1134,Z1134⟩,⟨Z1763,(R (R Z5528 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2512 113),Z6450,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z380,Z3879,Z7516,Z380⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5059 u14 14),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1946,Z5645,Z1946,Z1946⟩,⟨(R Z2755 u56 56),Z6793,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4224 u103 103),(R Z7666 u64 64),(R u76 Z548 76)⟩,⟨Z1402,(R Z5163 u14 14),Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),(R Z6938 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3471,Z7207,(R u1 Z104 1)⟩,⟨(R u20 Z992 20),Z4595,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1593 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2335 45),Z6242,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z302,Z3715,(R Z7444 u80 80),Z302⟩,⟨Z1154,(R (R Z4809 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1821,Z5557,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z4014,Z7540,Z406⟩,⟨Z1311,(R Z5093 u14 14),Z1311,Z1311⟩,⟨Z1968,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1968,Z1968⟩,⟨Z2806,(R Z6817 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4327,Z7709,(R u108 (R u76 Z611 76) 108)⟩,⟨(R u20 Z1424 20),Z5211,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2170,(R (R Z5839 u56 56) u120 120),Z2170,Z2170⟩,⟨Z3198,Z6992,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3294 127),(R Z7070 u80 80),(R u65 Z20 65)⟩,⟨Z747,Z4422,Z7756,Z747⟩,⟨(R u29 Z1483 29),Z5241,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2218 108),Z6006,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z180,Z3578,Z7312,Z180⟩,⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1655 u80 80),(R (R Z5460 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2412 109),(R Z6331 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3765,(R Z7476 u80 80),(R Z349 u103 103)⟩,⟨Z1186,Z4842,Z1186,Z1186⟩,⟨Z1856,Z5598,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z6670 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4146 u14 14),Z7575,(R u76 Z496 76)⟩,⟨Z1349,(R Z5121 u14 14),Z1349,Z1349⟩,⟨Z2030,(R Z5727 u103 103),Z2030,Z2030⟩,⟨(R u60 Z2959 60),(R Z6847 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,Z7093,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4479,Z7808,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5269 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6070,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩⟩,⟨⟨Z263,Z3633,(R Z7402 u80 80),Z263⟩,⟨Z1118,(R Z4756 u14 14),Z1118,Z1118⟩,⟨Z1733,Z5494,Z1733,Z1733⟩,⟨(R Z2485 u80 80),(R Z6398 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z365,Z3860,Z7498,Z365⟩,⟨(R u20 Z1206 20),(R (R Z4872 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1920 u103 103),Z5623,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6774,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z533 u12 12),Z4194,Z7630,(R Z533 u12 12)⟩,⟨Z1382,(R Z5143 u14 14),Z1382,Z1382⟩,⟨(R Z2078 u103 103),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u60 Z3007 60),(R Z6877 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,Z7164,(R u65 Z70 65)⟩,⟨(R u20 Z941 20),(R (R Z4540 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z289,Z3677,(R Z7426 u80 80),Z289⟩,⟨Z1138,Z4777,Z1138,Z1138⟩,⟨Z1783,Z5536,Z1783,Z1783⟩,⟨(R u113 Z2516 113),Z6470,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z386,Z3982,Z7520,Z386⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5063 u14 14),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1950,(R Z5655 u103 103),Z1950,Z1950⟩,⟨Z2770,Z6798,Z2770,Z2770⟩⟩,⟨⟨Z556,Z4234,(R Z7681 u64 64),Z556⟩,⟨Z1408,(R (R Z5170 u14 14) u103 103),Z1408,Z1408⟩,⟨Z2145,Z5805,Z2145,Z2145⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6949,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,Z7248,(R u65 Z118 65)⟩,⟨(R u20 Z996 20),(R (R Z4607 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1612,Z5434,Z1612,Z1612⟩,⟨(R u109 Z2358 109),Z6270,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z315,Z3721,(R Z7451 u80 80),Z315⟩,⟨Z1161,(R Z4818 u103 103),Z1161,Z1161⟩,⟨Z1828,(R Z5564 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6550,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4020 u103 103),Z7544,(R u65 Z441 65)⟩,⟨Z1323,(R (R (R Z5098 u14 14) u56 56) u120 120),Z1323,Z1323⟩,⟨Z1972,Z5693,Z1972,Z1972⟩,⟨(R u127 Z2828 127),Z6823,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4336,Z7724,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1440,Z5217,Z1440,Z1440⟩,⟨(R u108 Z2176 108),(R (R Z5853 u56 56) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3207 u125 125),Z7004,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z7079 u80 80),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R Z4438 u103 103),(R Z7762 u64 64),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),Z5247,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2225 108),Z6022,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z194,Z3593,Z7318,Z194⟩,⟨(R u93 Z1082 93),(R (R Z4693 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5471,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,(R Z6342 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z353,Z3811,(R Z7481 u80 80),Z353⟩,⟨Z1192,Z4850,Z1192,Z1192⟩,⟨Z1860,Z5602,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6682,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4155 u14 14),Z7582,(R u76 Z500 76)⟩,⟨Z1354,(R Z5129 u14 14),Z1354,Z1354⟩,⟨Z2035,Z5733,Z2035,Z2035⟩,⟨Z2979,Z6853,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z7113,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4498 u56 56) u120 120),(R Z7816 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z5280,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),Z6090,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3641,(R Z7407 u80 80),(R Z273 u14 14)⟩,⟨Z1122,(R Z4761 u14 14),Z1122,Z1122⟩,⟨Z1749,Z5501,Z1749,Z1749⟩,⟨(R u49 Z2498 49),Z6410,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z369,Z3866,Z7504,Z369⟩,⟨(R u20 Z1213 20),Z4884,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1930,Z5632,Z1930,Z1930⟩,⟨(R u113 Z2714 113),(R Z6782 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4203,(R Z7642 u64 64),(R u76 Z539 76)⟩,⟨Z1388,(R (R Z5149 u14 14) u103 103),Z1388,Z1388⟩,⟨(R Z2082 u120 120),(R (R Z5775 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3038 127),Z6893,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3422,Z7182,(R u1 Z89 1)⟩,⟨Z981,(R Z4557 u103 103),Z981,Z981⟩,⟨(R u29 Z1567 29),Z5305,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2324 109),Z6159,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z293,Z3689,(R (R Z7433 u64 64) u80 80),Z293⟩,⟨Z1142,Z4799,Z1142,Z1142⟩,⟨Z1800,Z5542,Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z6486,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z395,Z3994,Z7525,Z395⟩,⟨(R u93 Z1286 93),(R Z5067 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z5661,Z1956,Z1956⟩,⟨Z2780,(R Z6805 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4240 u56 56) u120 120),Z7691,(R u76 Z594 76)⟩,⟨Z1412,(R Z5178 u14 14),Z1412,Z1412⟩,⟨(R Z2157 u44 44),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3158,Z6954,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,Z7285,(R u65 Z128 65)⟩,⟨(R u20 Z1000 20),(R Z4628 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1629 u64 64),Z5438,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 Z2362 109),(R Z6298 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z322,Z3735,(R Z7456 u80 80),Z322⟩,⟨Z1171,Z4826,Z1171,Z1171⟩,⟨Z1837,Z5570,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,(R (R Z4034 u56 56) u120 120),Z7554,Z455⟩,⟨Z1330,(R Z5106 u14 14),Z1330,Z1330⟩,⟨Z1976,(R (R Z5703 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u49 Z2895 49),Z6830,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4354 u56 56) u120 120),(R Z7732 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5226,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2181,Z5935,Z2181,Z2181⟩,⟨(R u127 Z3243 127),(R Z7015 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3255 127),(R Z7033 u64 64),(R u1 Z4 1)⟩,⟨(R Z721 u80 80),Z4388,Z7739,(R Z721 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2207,Z5974,Z2207,Z2207⟩⟩,⟨⟨(R u20 Z147 20),Z3566,(R Z7301 u80 80),(R u20 Z147 20)⟩,⟨(R u20 Z1005 20),(R Z4643 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1639,Z5448,Z1639,Z1639⟩,⟨(R u45 Z2383 45),(R Z6311 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z331,Z3758,(R Z7462 u80 80),Z331⟩,⟨Z1178,Z4831,Z1178,Z1178⟩,⟨(R u108 Z1849 108),(R (R Z5582 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2587 49),Z6614,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4122 u14 14),(R Z7560 u64 64),(R Z483 u12 12)⟩,⟨Z1337,(R (R (R Z5111 u14 14) u56 56) u120 120),Z1337,Z1337⟩,⟨Z1989,Z5718,Z1989,Z1989⟩,⟨(R u113 Z2934 113),(R Z6838 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z7084,(R u65 Z29 65)⟩,⟨Z786,Z4450,Z7782,Z786⟩,⟨(R u93 Z1494 93),Z5259,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6043 u80 80),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,Z7364,(R u65 Z226 65)⟩,⟨Z1102,(R (R Z4714 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6362,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z358,Z3823,(R (R Z7488 u64 64) u80 80),Z358⟩,⟨Z1198,Z4857,Z1198,Z1198⟩,⟨Z1867,(R Z5609 u103 103),Z1867,Z1867⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6723,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z505,(R Z4164 u14 14),Z7606,Z505⟩,⟨Z1359,(R (R (R Z5134 u14 14) u56 56) u120 120),Z1359,Z1359⟩,⟨Z2045,Z5741,Z2045,Z2045⟩,⟨(R Z2993 u124 124),Z6860,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,Z7131,(R u65 Z63 65)⟩,⟨Z929,Z4520,Z7846,Z929⟩,⟨(R u93 Z1533 93),(R Z5287 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),Z6115,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z282,Z3649,(R Z7412 u80 80),Z282⟩,⟨Z1131,Z4770,Z1131,Z1131⟩,⟨Z1760,(R Z5524 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z6434,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z377,Z3876,Z7512,Z377⟩,⟨Z1235,Z4896,Z1235,Z1235⟩,⟨Z1942,(R (R Z5639 u56 56) u120 120),Z1942,Z1942⟩,⟨Z2744,(R Z6788 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u76 Z545 76),Z4219,Z7654,(R u76 Z545 76)⟩,⟨Z1395,(R Z5158 u14 14),Z1395,Z1395⟩,⟨(R u109 Z2110 109),(R Z5794 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3054 60),(R Z6933 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R Z7200 u80 80),(R u1 Z101 1)⟩,⟨Z988,(R Z4590 u103 103),Z988,Z988⟩,⟨(R u93 Z1590 93),(R Z5423 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z6214,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z298,Z3710,(R Z7441 u80 80),Z298⟩,⟨Z1147,(R Z4805 u103 103),Z1147,Z1147⟩,⟨(R Z1817 u103 103),Z5553,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6510,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4008,Z7534,(R Z403 u80 80)⟩,⟨Z1307,(R Z5089 u14 14),Z1307,Z1307⟩,⟨Z1963,Z5678,Z1963,Z1963⟩,⟨(R Z2786 u120 120),Z6812,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4318,Z7702,(R u76 Z605 76)⟩,⟨(R u20 Z1418 20),Z5208,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2164 108),(R Z5830 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3183,(R Z6981 u64 64),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3261 u125 125) 127),Z7062,(R u1 Z15 1)⟩,⟨Z730,Z4402,Z7745,Z730⟩,⟨(R u29 Z1476 29),Z5238,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2212 u44 44),Z5990,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z174,Z3574,Z7309,Z174⟩,⟨(R u20 Z1009 20),Z4665,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1647,Z5457,Z1647,Z1647⟩,⟨(R u45 Z2395 45),(R Z6318 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z343,Z3762,(R Z7466 u80 80),Z343⟩,⟨Z1182,Z4838,Z1182,Z1182⟩,⟨(R u108 Z1853 108),Z5593,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2603 113),Z6658,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,(R Z4138 u14 14),Z7568,Z491⟩,⟨Z1344,(R Z5117 u14 14),Z1344,Z1344⟩,⟨Z1998,Z5723,Z1998,Z1998⟩,⟨(R u60 Z2947 60),Z6843,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,Z7089,(R u65 Z34 65)⟩,⟨(R (R Z799 u12 12) u14 14),Z4462,Z7803,(R (R Z799 u12 12) u14 14)⟩,⟨(R u29 Z1501 29),Z5263,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2279 108),Z6058,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z244,Z3619,(R Z7399 u80 80),Z244⟩,⟨Z1114,(R Z4753 u14 14),Z1114,Z1114⟩,⟨Z1723,Z5488,Z1723,Z1723⟩,⟨(R u108 Z2472 108),Z6382,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z362,Z3856,Z7493,Z362⟩,⟨(R u20 Z1202 20),(R (R Z4864 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z1880 45),Z5619,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6747 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z525,(R (R (R Z4174 u14 14) u56 56) u120 120),Z7620,Z525⟩,⟨Z1370,(R (R Z5140 u14 14) u103 103),Z1370,Z1370⟩,⟨Z2071,(R Z5753 u103 103),Z2071,Z2071⟩,⟨(R Z2998 u124 124),(R Z6873 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R Z7151 u64 64),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4535,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1552,Z5293,Z1552,Z1552⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z286,Z3672,(R (R Z7422 u64 64) u80 80),Z286⟩,⟨Z1135,Z4774,Z1135,Z1135⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6454,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z382,Z3881,Z7517,Z382⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5060 u14 14),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1947,(R (R Z5648 u56 56) u120 120),Z1947,Z1947⟩,⟨(R Z2757 u56 56),Z6794,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z550,Z4227,(R Z7677 u64 64),Z550⟩,⟨Z1404,(R (R Z5165 u14 14) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z5800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6944 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,Z7209,(R u65 Z115 65)⟩,⟨(R u20 Z993 20),Z4596,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5431,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2337 45),Z6246,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z308,Z3716,(R Z7445 u80 80),Z308⟩,⟨Z1155,Z4811,Z1155,Z1155⟩,⟨Z1822,(R Z5560 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6535,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4015,Z7541,(R u1 Z408 1)⟩,⟨Z1315,(R (R Z5094 u14 14) u103 103),Z1315,Z1315⟩,⟨Z1969,Z5688,Z1969,Z1969⟩,⟨(R (R Z2808 u56 56) u63 63),Z6818,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4328,(R Z7711 u64 64),(R (R u76 Z612 76) u80 80)⟩,⟨(R u60 Z1426 60),Z5213,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2171,(R (R Z5843 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3199,Z6993,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3300 127),(R Z7071 u80 80),(R u65 Z21 65)⟩,⟨Z748,Z4427,(R Z7758 u64 64),Z748⟩,⟨(R u93 Z1484 93),Z5242,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2219 108),Z6010,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨(R u76 Z182 76),Z3579,Z7314,(R u76 Z182 76)⟩,⟨(R u93 Z1070 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1656 u80 80),Z5462,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6334 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z350 u103 103),Z3767,(R Z7477 u80 80),(R Z350 u103 103)⟩,⟨Z1187,Z4844,Z1187,Z1187⟩,⟨Z1857,Z5599,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6674,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4147 u14 14),(R Z7577 u64 64),(R u76 Z497 76)⟩,⟨Z1350,(R (R (R Z5123 u14 14) u56 56) u120 120),Z1350,Z1350⟩,⟨Z2031,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2031,Z2031⟩,⟨(R u60 Z2962 60),Z6848,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R Z7094 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4487,Z7809,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R u108 Z2289 108) u124 124),Z6078,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3635,(R Z7403 u80 80),(R Z268 u14 14)⟩,⟨Z1119,(R Z4757 u14 14),Z1119,Z1119⟩,⟨Z1735,(R (R Z5495 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6402,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3861,(R Z7500 u64 64),Z366⟩,⟨(R u20 Z1207 20),Z4874,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1924,(R Z5625 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2694 49),(R Z6779 u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z534 u12 12),Z4195,Z7633,(R Z534 u12 12)⟩,⟨Z1383,(R (R (R Z5144 u14 14) u56 56) u120 120),Z1383,Z1383⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5766 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 Z3009 60),(R Z6882 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,Z7165,(R u65 Z71 65)⟩,⟨Z962,Z4547,Z962,Z962⟩,⟨(R u29 Z1556 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z6146,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z290,Z3680,(R Z7428 u80 80),Z290⟩,⟨Z1139,Z4779,Z1139,Z1139⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨(R u113 Z2517 113),Z6474,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z389,Z3983,(R Z7521 u64 64),Z389⟩,⟨Z1254,(R Z5064 u14 14),Z1254,Z1254⟩,⟨Z1951,Z5656,Z1951,Z1951⟩,⟨Z2777,Z6800,Z2777,Z2777⟩⟩,⟨⟨Z557,Z4235,(R Z7687 u64 64),Z557⟩,⟨Z1409,(R Z5172 u14 14),Z1409,Z1409⟩,⟨Z2153,(R (R Z5807 u56 56) u120 120),Z2153,Z2153⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6950,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,Z7251,(R u65 Z125 65)⟩,⟨(R u20 Z997 20),(R (R Z4608 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1623,(R Z5435 u103 103),Z1623,Z1623⟩,⟨(R u109 Z2359 109),Z6274,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z318,Z3722,(R (R Z7452 u64 64) u80 80),Z318⟩,⟨Z1167,Z4821,Z1167,Z1167⟩,⟨Z1830,Z5566,Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6554,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4023,(R Z7545 u64 64),(R u65 Z446 65)⟩,⟨Z1327,(R Z5100 u14 14),Z1327,Z1327⟩,⟨Z1973,(R (R Z5694 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u127 Z2831 127),Z6826,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4340 u103 103),Z7725,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1442 76),(R (R Z5218 u56 56) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u108 Z2177 108),(R (R Z5858 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3208 u125 125),(R Z7008 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R Z7080 u80 80),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z4439 u103 103),Z7770,(R Z773 u80 80)⟩,⟨(R u93 Z1489 93),Z5249,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,(R Z6026 u64 64),Z2235,Z2235⟩⟩,⟨⟨(R u1 Z195 1),Z3594,Z7348,(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6346 u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z354,Z3813,(R (R Z7482 u64 64) u80 80),Z354⟩,⟨Z1193,(R Z4851 u103 103),Z1193,Z1193⟩,⟨(R u108 Z1861 108),Z5603,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2617 113),(R Z6686 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4156 u14 14),Z7583,(R u76 Z501 76)⟩,⟨Z1355,(R (R Z5130 u14 14) u103 103),Z1355,Z1355⟩,⟨Z2037,(R (R Z5734 u56 56) u120 120),Z2037,Z2037⟩,⟨Z2982,Z6854,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3361,Z7115,(R u1 Z42 1)⟩,⟨Z883,(R (R Z4500 u56 56) u120 120),Z7835,Z883⟩,⟨(R u93 Z1529 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2300 45),(R Z6110 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z275,Z3642,(R Z7408 u80 80),Z275⟩,⟨Z1124,(R Z4763 u14 14),Z1124,Z1124⟩,⟨Z1750,(R (R Z5504 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6414,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z370,Z3868,Z7506,Z370⟩,⟨Z1215,(R (R Z4885 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z6783 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4204,Z7643,(R u76 Z541 76)⟩,⟨Z1390,(R Z5152 u14 14),Z1390,Z1390⟩,⟨Z2083,(R (R Z5779 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3042 127),(R Z6900 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3424,(R Z7188 u80 80),(R u1 Z90 1)⟩,⟨(R Z983 u84 84),(R Z4558 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z294,Z3690,(R Z7435 u80 80),Z294⟩,⟨Z1143,Z4800,Z1143,Z1143⟩,⟨(R Z1812 u103 103),(R Z5543 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,(R Z6490 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z398,Z3999,Z7526,Z398⟩,⟨(R u93 Z1287 93),(R Z5068 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,(R (R Z5668 u56 56) u120 120),Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6806,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4247,(R Z7696 u64 64),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1413,(R (R (R Z5179 u14 14) u56 56) u120 120),Z1413,Z1413⟩,⟨(R Z2158 u44 44),(R Z5821 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3179 u64 64),Z6957,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R Z7286 u64 64),(R u65 Z129 65)⟩,⟨(R u20 Z1001 20),(R Z4631 u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1630 u64 64),(R (R Z5439 u56 56) u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u109 Z2363 109),(R Z6302 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z323,Z3737,(R Z7457 u80 80),Z323⟩,⟨Z1172,Z4827,Z1172,Z1172⟩,⟨(R Z1844 u44 44),Z5572,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2574,Z6582,Z2574,Z2574⟩⟩,⟨⟨Z459,(R (R Z4035 u56 56) u120 120),Z7555,Z459⟩,⟨Z1332,(R (R Z5107 u14 14) u103 103),Z1332,Z1332⟩,⟨Z1978,Z5712,Z1978,Z1978⟩,⟨(R u113 Z2921 113),Z6831,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z715,(R (R Z4356 u56 56) u120 120),Z7733,Z715⟩,⟨(R u29 Z1468 29),(R Z5227 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2182,Z5954,Z2182,Z2182⟩,⟨(R u127 Z3244 127),Z7022,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R Z3258 u125 125) 127),(R Z7035 u64 64),(R u1 Z6 1)⟩,⟨Z722,(R Z4390 u103 103),(R Z7740 u64 64),Z722⟩,⟨(R u29 Z1473 29),Z5233,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2209,Z5978,Z2209,Z2209⟩⟩,⟨⟨(R u20 Z160 20),Z3569,(R Z7305 u80 80),(R u20 Z160 20)⟩,⟨(R u20 Z1006 20),Z4655,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1641,(R (R Z5450 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u45 Z2384 45),(R Z6313 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z332,Z3759,(R Z7463 u80 80),Z332⟩,⟨Z1179,Z4833,Z1179,Z1179⟩,⟨Z1850,Z5588,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6618,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4124 u14 14),(R Z7563 u64 64),(R u76 Z486 76)⟩,⟨Z1341,(R Z5113 u14 14),Z1341,Z1341⟩,⟨Z1990,Z5719,Z1990,Z1990⟩,⟨(R u113 Z2939 113),Z6839,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,Z7085,(R u65 Z30 65)⟩,⟨Z787,Z4451,Z7784,Z787⟩,⟨(R u93 Z1496 93),(R Z5260 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2273 108),Z6046,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,Z7390,(R u65 Z227 65)⟩,⟨Z1107,(R (R Z4715 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6366,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z359,Z3830,Z7489,Z359⟩,⟨Z1199,Z4859,Z1199,Z1199⟩,⟨Z1871,(R (R Z5613 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6730 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z510,(R Z4167 u14 14),Z7607,Z510⟩,⟨Z1360,(R Z5136 u14 14),Z1360,Z1360⟩,⟨Z2048,(R (R Z5743 u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2994 u124 124),(R Z6862 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7146,(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4527,(R Z7847 u64 64),(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2307 45),Z6118,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z283,Z3651,(R Z7415 u80 80),Z283⟩,⟨Z1132,Z4771,Z1132,Z1132⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R Z6446 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z378,Z3877,Z7513,Z378⟩,⟨Z1241,(R (R Z4899 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨Z2753,(R Z6791 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u76 Z546 76),Z4220,Z7661,(R u76 Z546 76)⟩,⟨Z1396,(R Z5160 u14 14),Z1396,Z1396⟩,⟨(R u109 Z2115 109),Z5796,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3056 60),(R Z6934 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,Z7205,(R u1 Z102 1)⟩,⟨(R u20 Z990 20),(R Z4591 u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1591 93),Z5425,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2332 45),(R Z6234 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z299,Z3712,(R Z7442 u80 80),Z299⟩,⟨Z1148,Z4806,Z1148,Z1148⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6514,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4010,Z7535,(R Z404 u80 80)⟩,⟨Z1309,(R Z5090 u14 14),Z1309,Z1309⟩,⟨Z1966,(R Z5680 u103 103),Z1966,Z1966⟩,⟨Z2787,Z6813,Z2787,Z2787⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4319,Z7706,(R u108 (R u76 Z606 76) 108)⟩,⟨(R u60 Z1420 60),Z5209,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2165 108),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3195,Z6984,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3263 u125 125) 127),(R Z7068 u80 80),(R u1 Z18 1)⟩,⟨Z745,Z4403,(R Z7747 u64 64),Z745⟩,⟨(R u29 Z1477 29),(R Z5239 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2214 u44 44),Z5994,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R u76 Z176 76),Z3575,Z7310,(R u76 Z176 76)⟩,⟨(R u20 Z1015 20),Z4666,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨(R u45 Z2397 45),(R Z6326 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z347,Z3763,(R (R Z7467 u64 64) u80 80),Z347⟩,⟨Z1183,Z4840,Z1183,Z1183⟩,⟨Z1854,(R (R Z5594 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6662,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,(R Z4142 u14 14),Z7570,Z492⟩,⟨Z1347,(R (R Z5119 u14 14) u103 103),Z1347,Z1347⟩,⟨Z1999,(R Z5725 u103 103),Z1999,Z1999⟩,⟨Z2952,Z6845,Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z7091,Z35⟩,⟨(R (R Z803 u12 12) u14 14),Z4463,Z7805,(R (R Z803 u12 12) u14 14)⟩,⟨(R u29 Z1502 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6062,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩⟩,⟨⟨Z247,Z3620,(R Z7400 u80 80),Z247⟩,⟨Z1116,(R Z4754 u14 14),Z1116,Z1116⟩,⟨Z1729,(R (R Z5490 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u108 Z2473 108),Z6386,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z363,Z3858,Z7495,Z363⟩,⟨Z1203,(R Z4868 u103 103),Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z5620,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6755,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z530,(R (R (R Z4175 u14 14) u56 56) u120 120),(R Z7622 u64 64),Z530⟩,⟨Z1380,(R Z5141 u14 14),Z1380,Z1380⟩,⟨Z2074,(R (R Z5757 u56 56) u120 120),Z2074,Z2074⟩,⟨Z2999,Z6875,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,Z7160,(R u65 Z68 65)⟩,⟨Z934,(R (R Z4538 u56 56) u120 120),Z934,Z934⟩,⟨Z1553,(R (R Z5294 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z6131,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z287,Z3674,(R Z7423 u80 80),Z287⟩,⟨Z1136,Z4775,Z1136,Z1136⟩,⟨Z1770,(R Z5534 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6458,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z383,(R Z3978 u14 14),Z7518,Z383⟩,⟨(R Z1251 u120 120),(R Z5061 u14 14),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1948,Z5653,Z1948,Z1948⟩,⟨Z2768,Z6795,Z2768,Z2768⟩⟩,⟨⟨Z551,Z4228,Z7679,Z551⟩,⟨Z1406,(R (R Z5167 u14 14) u103 103),Z1406,Z1406⟩,⟨Z2133,Z5802,Z2133,Z2133⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z6945 u64 64) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z7235,(R u65 Z116 65)⟩,⟨(R u20 Z994 20),Z4603,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5432,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2356 109),Z6250,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z309,Z3718,(R Z7447 u80 80),Z309⟩,⟨Z1158,Z4815,Z1158,Z1158⟩,⟨Z1824,(R Z5561 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2552 113),Z6538,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4016,Z7542,(R u65 Z434 65)⟩,⟨Z1321,(R Z5095 u14 14),Z1321,Z1321⟩,⟨Z1970,(R (R Z5689 u56 56) u120 120),Z1970,Z1970⟩,⟨(R Z2810 u56 56),Z6819,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z618,Z4333,Z7718,Z618⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5215,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u108 Z2174 108),Z5845,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3205 u125 125),Z6995,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,(R Z7074 u80 80),(R u65 Z22 65)⟩,⟨Z750,Z4428,Z7760,Z750⟩,⟨(R u93 Z1485 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2223 108),Z6014,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R u76 Z185 76),Z3589,Z7315,(R u76 Z185 76)⟩,⟨(R u93 Z1076 93),(R (R Z4680 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1657 u80 80),Z5464,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2421 109),(R Z6337 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3773,(R (R Z7478 u64 64) u80 80),(R Z351 u103 103)⟩,⟨Z1190,(R (R Z4845 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u108 Z1858 108),(R Z5600 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2614 113),Z6677,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4148 u14 14),Z7578,(R u76 Z498 76)⟩,⟨Z1351,(R Z5125 u14 14),Z1351,Z1351⟩,⟨Z2032,(R Z5730 u103 103),Z2032,Z2032⟩,⟨Z2965,Z6850,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,Z7096,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4494,Z7810,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5278,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),Z6082,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3637,(R Z7405 u80 80),(R Z269 u14 14)⟩,⟨Z1120,(R Z4758 u14 14),Z1120,Z1120⟩,⟨Z1736,Z5497,Z1736,Z1736⟩,⟨(R u49 Z2491 49),Z6405,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z367,Z3863,Z7501,Z367⟩,⟨Z1209,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1209,Z1209⟩,⟨Z1925,(R Z5627 u103 103),Z1925,Z1925⟩,⟨(R u113 Z2708 113),(R Z6780 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4196,Z7635,(R Z536 u12 12)⟩,⟨Z1384,(R Z5146 u14 14),Z1384,Z1384⟩,⟨(R (R Z2080 u103 103) u120 120),Z5769,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3025 u63 63),(R Z6886 u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z87,Z3413,(R Z7166 u64 64),Z87⟩,⟨Z979,Z4548,Z979,Z979⟩,⟨(R u29 Z1564 29),Z5301,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),Z6150,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z291,Z3682,(R Z7431 u80 80),Z291⟩,⟨Z1140,(R (R Z4780 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1788,(R (R Z5538 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2518 113),Z6478,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z391,Z3984,Z7522,Z391⟩,⟨(R u29 Z1255 29),(R (R Z5065 u14 14) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1953,Z5658,Z1953,Z1953⟩,⟨Z2778,Z6801,Z2778,Z2778⟩⟩,⟨⟨Z564,(R (R Z4238 u56 56) u120 120),Z7688,Z564⟩,⟨Z1410,(R (R (R Z5174 u14 14) u56 56) u120 120),Z1410,Z1410⟩,⟨Z2154,Z5809,Z2154,Z2154⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6951,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,Z7259,(R u65 Z126 65)⟩,⟨(R u20 Z998 20),Z4615,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1627,Z5436,Z1627,Z1627⟩,⟨(R u109 Z2360 109),(R Z6294 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z320,Z3724,(R Z7453 u80 80),Z320⟩,⟨Z1169,(R (R Z4822 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1831,Z5567,Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6559,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4030,Z7552,(R u65 Z447 65)⟩,⟨Z1328,(R Z5103 u14 14),Z1328,Z1328⟩,⟨Z1974,(R (R Z5698 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6828 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4343,(R Z7726 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1445 76),Z5220,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u108 Z2178 108),(R (R Z5864 u56 56) u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3209 u125 125),Z7010,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R (R Z7081 u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4442,Z7771,(R Z774 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5250 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2241,Z6030,Z2241,Z2241⟩⟩,⟨⟨(R u1 Z200 1),Z3596,(R Z7352 u64 64),(R u1 Z200 1)⟩,⟨Z1091,(R (R Z4695 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5474,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2457 u44 44),Z6350,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z355,Z3816,(R Z7484 u80 80),Z355⟩,⟨Z1195,Z4852,Z1195,Z1195⟩,⟨(R u108 Z1862 108),(R (R Z5604 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2626,(R Z6716 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z502,(R (R Z4158 u14 14) u103 103),Z7586,Z502⟩,⟨Z1356,(R Z5131 u14 14),Z1356,Z1356⟩,⟨Z2039,Z5736,Z2039,Z2039⟩,⟨Z2989,(R Z6855 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R Z7117 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z894 20),Z4507,(R Z7836 u64 64),(R u20 Z894 20)⟩,⟨(R u93 Z1530 93),Z5283,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2301 45),(R Z6111 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z276,Z3644,(R Z7409 u80 80),Z276⟩,⟨Z1125,(R (R (R Z4764 u14 14) u56 56) u120 120),Z1125,Z1125⟩,⟨Z1751,Z5515,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z371,Z3873,Z7509,Z371⟩,⟨(R u20 Z1218 20),Z4887,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1936,(R (R Z5634 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6784 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4210,Z7644,(R u76 Z542 76)⟩,⟨Z1391,(R (R (R Z5153 u14 14) u56 56) u120 120),Z1391,Z1391⟩,⟨(R u45 Z2084 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3043 127),Z6918,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,(R Z7190 u80 80),(R u1 Z91 1)⟩,⟨(R Z984 u84 84),(R Z4560 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6186,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z295,Z3691,(R Z7436 u80 80),Z295⟩,⟨Z1144,Z4801,Z1144,Z1144⟩,⟨(R Z1813 u103 103),(R (R Z5547 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4003,Z7529,(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),(R (R (R Z5069 u14 14) u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,(R Z5672 u103 103),Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z6807,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4248,Z7697,(R u76 Z599 76)⟩,⟨Z1414,(R Z5181 u14 14),Z1414,Z1414⟩,⟨(R Z2159 u44 44),(R Z5823 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3180 u64 64),Z6963,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R Z7295 u80 80),(R u65 Z130 65)⟩,⟨(R u20 Z1002 20),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1631 u64 64),Z5441,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u109 Z2364 109),(R Z6306 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z325,Z3739,(R Z7458 u80 80),Z325⟩,⟨Z1173,Z4828,Z1173,Z1173⟩,⟨(R u108 Z1846 108),(R (R Z5573 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2576 49),Z6586,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z469,(R (R Z4036 u56 56) u120 120),(R Z7556 u64 64),Z469⟩,⟨Z1333,(R Z5108 u14 14),Z1333,Z1333⟩,⟨Z1983,(R (R Z5713 u56 56) u120 120),Z1983,Z1983⟩,⟨(R u113 Z2927 113),Z6833,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4362,Z7735,(R Z718 u80 80)⟩,⟨(R u29 Z1469 29),Z5228,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2187,Z5958,Z2187,Z2187⟩,⟨(R u127 Z3245 127),Z7024,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R Z3259 u125 125) 127),Z7039,(R u1 Z8 1)⟩,⟨Z724,(R Z4392 u103 103),Z7742,Z724⟩,⟨(R u29 Z1474 29),Z5235,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2210 u44 44),Z5982,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R Z163 u12 12),Z3570,Z7307,(R Z163 u12 12)⟩,⟨(R u20 Z1007 20),(R (R Z4658 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1643,Z5452,Z1643,Z1643⟩,⟨(R u45 Z2386 45),(R Z6314 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z334,Z3760,(R Z7464 u80 80),Z334⟩,⟨Z1180,(R (R Z4834 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1851,Z5589,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6622,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4132 u14 14),Z7564,(R u76 Z488 76)⟩,⟨Z1342,(R Z5115 u14 14),Z1342,Z1342⟩,⟨Z1994,Z5720,Z1994,Z1994⟩,⟨(R Z2942 u125 125),Z6840,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,Z7086,(R u65 Z31 65)⟩,⟨Z797,(R (R Z4454 u56 56) u120 120),(R Z7786 u64 64),Z797⟩,⟨(R (R u93 Z1499 93) u125 125),Z5261,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6050,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R Z7396 u64 64),(R u65 Z232 65)⟩,⟨Z1108,(R (R Z4716 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2466 108),Z6370,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z360,Z3854,Z7490,Z360⟩,⟨Z1200,(R Z4860 u103 103),Z1200,Z1200⟩,⟨(R u45 Z1873 45),Z5615,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6733 u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z512,(R Z4168 u14 14),(R Z7611 u64 64),Z512⟩,⟨Z1368,(R Z5138 u14 14),Z1368,Z1368⟩,⟨(R Z2053 u56 56),Z5745,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2995 u124 124),Z6869,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z7147,(R u65 Z65 65)⟩,⟨(R Z931 u84 84),Z4528,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1535 93),(R Z5290 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2312 45),Z6122,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z284,Z3656,(R Z7417 u80 80),Z284⟩,⟨Z1133,Z4772,Z1133,Z1133⟩,⟨Z1762,Z5527,Z1762,Z1762⟩,⟨(R u113 Z2511 113),(R Z6447 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z379,Z3878,Z7514,Z379⟩,⟨(R Z1248 u84 84),(R Z5058 u14 14),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1945,(R (R Z5643 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2754,(R (R Z6792 u64 64) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z547 76),(R Z4223 u103 103),Z7662,(R u76 Z547 76)⟩,⟨Z1401,(R (R (R Z5161 u14 14) u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3061 60),(R Z6935 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,Z7206,(R u1 Z103 1)⟩,⟨(R u20 Z991 20),(R Z4592 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5426,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2334 45),Z6238,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3713,(R (R Z7443 u64 64) u80 80),Z300⟩,⟨Z1151,Z4808,Z1151,Z1151⟩,⟨Z1819,(R (R Z5555 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6518,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4012,Z7536,(R Z405 u80 80)⟩,⟨Z1310,(R Z5091 u14 14),Z1310,Z1310⟩,⟨Z1967,(R Z5682 u103 103),Z1967,Z1967⟩,⟨Z2803,Z6815,Z2803,Z2803⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4323,Z7707,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5210,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u108 Z2166 108),Z5838,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3196,(R Z6991 u64 64),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R Z7069 u80 80),(R u65 Z19 65)⟩,⟨Z746,(R (R Z4406 u56 56) u120 120),Z7754,Z746⟩,⟨(R u29 Z1479 29),Z5240,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u108 Z2217 108),Z5998,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R u76 Z178 76),Z3577,Z7311,(R u76 Z178 76)⟩,⟨Z1042,Z4667,Z1042,Z1042⟩,⟨(R Z1653 u80 80),Z5459,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6330 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z348 u103 103),Z3764,(R Z7474 u80 80),(R Z348 u103 103)⟩,⟨Z1184,(R Z4841 u103 103),Z1184,Z1184⟩,⟨(R u108 Z1855 108),Z5596,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2605 113),Z6666,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,(R Z4144 u14 14),Z7572,Z495⟩,⟨Z1348,(R Z5120 u14 14),Z1348,Z1348⟩,⟨Z2001,(R Z5726 u103 103),Z2001,Z2001⟩,⟨(R u60 Z2958 60),Z6846,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,Z7092,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4464,(R Z7807 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),Z5266,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6066,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩⟩,⟨⟨Z251,Z3632,(R Z7401 u80 80),Z251⟩,⟨Z1117,(R Z4755 u14 14),Z1117,Z1117⟩,⟨Z1730,Z5492,Z1730,Z1730⟩,⟨(R u108 Z2478 108),Z6394,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z364,Z3859,Z7496,Z364⟩,⟨Z1204,Z4869,Z1204,Z1204⟩,⟨(R u109 Z1906 109),(R (R Z5621 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6770,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z531,(R (R (R Z4176 u14 14) u56 56) u120 120),Z7625,Z531⟩,⟨Z1381,(R Z5142 u14 14),Z1381,Z1381⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5762 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z3002 60),Z6876,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R Z7162 u64 64),(R u65 Z69 65)⟩,⟨Z936,(R (R Z4539 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1554 29),Z5296,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z6134,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z288,Z3675,(R Z7424 u80 80),Z288⟩,⟨Z1137,(R Z4776 u103 103),Z1137,Z1137⟩,⟨Z1782,Z5535,Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6462,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z385,(R Z3980 u14 14),Z7519,Z385⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5062 u14 14),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1949,Z5654,Z1949,Z1949⟩,⟨Z2769,Z6797,Z2769,Z2769⟩⟩,⟨⟨Z555,Z4232,Z7680,Z555⟩,⟨Z1407,(R (R (R (R Z5168 u14 14) u56 56) u103 103) u120 120),Z1407,Z1407⟩,⟨Z2136,(R (R Z5803 u56 56) u120 120),Z2136,Z2136⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6948,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,(R Z7247 u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z995 20),(R (R Z4606 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6255,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z310,Z3719,(R Z7448 u80 80),Z310⟩,⟨Z1160,Z4817,Z1160,Z1160⟩,⟨Z1825,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4019 u103 103),Z7543,(R u65 Z440 65)⟩,⟨Z1322,(R Z5096 u14 14),Z1322,Z1322⟩,⟨Z1971,Z5691,Z1971,Z1971⟩,⟨(R (R Z2812 u56 56) u63 63),Z6821,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4334,(R Z7722 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5216,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u108 Z2175 108),(R (R Z5848 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3206 u125 125),Z7001,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3316 u120 120) u124 124),(R Z7076 u80 80),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4435,Z7761,(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5245,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2224 108),Z6018,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3591,Z7317,(R Z190 u84 84)⟩,⟨(R u93 Z1077 93),Z4688,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1658 u80 80),(R (R Z5469 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6338 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z352 u103 103),Z3810,(R Z7480 u80 80),(R Z352 u103 103)⟩,⟨Z1191,Z4847,Z1191,Z1191⟩,⟨(R u108 Z1859 108),Z5601,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2615 113),Z6678,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4151 u14 14),Z7580,(R u76 Z499 76)⟩,⟨Z1353,(R Z5127 u14 14),Z1353,Z1353⟩,⟨Z2034,Z5732,Z2034,Z2034⟩,⟨Z2978,Z6851,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z7104,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4496,(R Z7811 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5279,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),Z6086,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z270,Z3639,(R Z7406 u80 80),Z270⟩,⟨Z1121,(R (R Z4760 u14 14) u103 103),Z1121,Z1121⟩,⟨Z1737,(R (R Z5499 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2494 49),Z6406,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z368,Z3864,Z7503,Z368⟩,⟨(R u20 Z1212 20),(R Z4881 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1927,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1927,Z1927⟩,⟨(R u113 Z2713 113),(R Z6781 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4198,Z7637,(R Z537 u12 12)⟩,⟨Z1385,(R Z5148 u14 14),Z1385,Z1385⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5770 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 Z3037 127),Z6887,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z7174,Z88⟩,⟨Z980,Z4556,Z980,Z980⟩,⟨(R u29 Z1565 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z292,Z3684,(R Z7432 u80 80),Z292⟩,⟨Z1141,Z4782,Z1141,Z1141⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6482,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z392,Z3991,Z7523,Z392⟩,⟨(R u93 Z1281 93),(R Z5066 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1954,(R (R Z5659 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2779,Z6803,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4239 u56 56) u120 120),Z7689,(R u76 Z593 76)⟩,⟨Z1411,(R Z5176 u14 14),Z1411,Z1411⟩,⟨Z2156,(R (R Z5812 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6953,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,Z7280,(R u65 Z127 65)⟩,⟨(R u20 Z999 20),(R Z4625 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1628 u64 64),Z5437,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2361 109),(R Z6295 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z321,Z3733,(R Z7455 u80 80),Z321⟩,⟨Z1170,Z4824,Z1170,Z1170⟩,⟨Z1834,(R (R Z5568 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4031,Z7553,(R u65 Z452 65)⟩,⟨Z1329,(R Z5104 u14 14),Z1329,Z1329⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨Z2893,Z6829,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4351,(R Z7731 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1451 76),Z5224,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2180,Z5875,Z2180,Z2180⟩,⟨(R u127 Z3242 127),Z7012,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7082,(R u65 Z27 65)⟩,⟨Z776,Z4443,Z7773,Z776⟩,⟨(R u93 Z1491 93),Z5253,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2269 108),Z6034,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z218,Z3613,Z7353,Z218⟩,⟨Z1095,(R (R Z4696 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5475,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6354,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z356,Z3818,(R Z7486 u80 80),Z356⟩,⟨Z1196,Z4854,Z1196,Z1196⟩,⟨Z1863,Z5606,Z1863,Z1863⟩,⟨Z2628,Z6719,Z2628,Z2628⟩⟩,⟨⟨Z503,(R (R Z4159 u14 14) u103 103),(R Z7587 u64 64),Z503⟩,⟨Z1357,(R Z5132 u14 14),Z1357,Z1357⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,⟨Z2990,Z6857,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R Z7127 u64 64),(R u1 Z45 1)⟩,⟨Z926,Z4508,Z7844,Z926⟩,⟨(R u93 Z1531 93),(R Z5285 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),Z6113,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z277,Z3645,(R (R Z7410 u64 64) u80 80),Z277⟩,⟨Z1127,(R Z4766 u14 14),Z1127,Z1127⟩,⟨Z1756,Z5516,Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3874,Z7510,Z372⟩,⟨Z1229,(R (R Z4890 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1937,Z5636,Z1937,Z1937⟩,⟨(R Z2731 u125 125),(R Z6785 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u76 Z543 76),Z4211,Z7646,(R u76 Z543 76)⟩,⟨Z1393,(R Z5155 u14 14),Z1393,Z1393⟩,⟨(R u45 Z2095 45),(R Z5789 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 Z3044 127),Z6926,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R Z7194 u80 80),(R u1 Z92 1)⟩,⟨(R Z985 u84 84),(R (R Z4575 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1582 93),Z5421,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,Z6202,Z2329,Z2329⟩⟩,⟨⟨Z296,Z3707,(R Z7438 u80 80),Z296⟩,⟨Z1145,Z4802,Z1145,Z1145⟩,⟨(R Z1814 u103 103),Z5549,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),Z6498,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4006,Z7531,(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),(R Z5071 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1961,Z5673,Z1961,Z1961⟩,⟨(R Z2783 u120 120),Z6808,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4314,Z7699,(R u108 (R u76 Z600 76) 108)⟩,⟨(R u20 Z1415 20),(R (R (R Z5183 u14 14) u56 56) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2161,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2161,Z2161⟩,⟨(R Z3181 u64 64),Z6974,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3563,(R Z7298 u80 80),Z139⟩,⟨(R u20 Z1003 20),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1632 u64 64),Z5443,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u109 Z2365 109),(R Z6309 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z328,Z3741,(R Z7459 u80 80),Z328⟩,⟨Z1175,Z4829,Z1175,Z1175⟩,⟨Z1847,(R (R Z5577 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6606,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4043,Z7558,(R (R Z480 u12 12) u14 14)⟩,⟨Z1335,(R Z5109 u14 14),Z1335,Z1335⟩,⟨Z1984,Z5715,Z1984,Z1984⟩,⟨(R u113 Z2928 113),Z6834,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4363,Z7736,(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),Z5229,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u127 Z3246 127),Z7028,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40772 ok40772)
