import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s33387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 1071934784021987342) (lf 57349)) (node (lf 999886538786652302) (lf 954875284275494988) (lf 828752496758816804) (lf 999886538786652302)) (node (lf 4362575901) (lf 131953073193006) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297))) (node (node (lf 1188963496369373188) (lf 3260743) (lf 8560027921910960783380) (lf 1188963496369373188)) (node (lf 10920940896786177097736) (lf 7084324427007554584600) (lf 9076870032243798425638) (lf 10920940896786177097736)) (node (lf 12027736550504854511682) (lf 116561923440716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 1130522267014070342) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3383707) (lf 747680006884605974) (lf 1220629)) (node (lf 7583703087) (lf 95667980976156) (lf 9076861041537218084932) (lf 7583703087)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 74770012176392) (lf 7584211053) (lf 7584211053))) (node (node (lf 13745439023113) (lf 10603749406) (lf 118753161773088) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 10603839518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 85222217875478) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986913369) (lf 8707836055084459556872) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1204363) (lf 3178785) (lf 9002758783581515202574) (lf 1204363)) (node (lf 10625756967207516225560) (lf 138551552344142) (lf 8707755005684329529380) (lf 10625756967207516225560)) (node (lf 16980091037) (lf 9298167918430513791028) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 107762541953072) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270128132100) (lf 3342673) (lf 1098959680723877908) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 9297969744653746339864) (lf 972886377069330480) (lf 26941055082509)) (node (lf 15637979273) (lf 16107044942) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 135248185573456) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 7969822184643240591382) (lf 117110136283283)) (node (lf 1482805) (lf 105563585773596) (lf 8781713156148537688168) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1062934733606715404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 7969732104954111623176) (lf 7584161841) (lf 7584161841))) (node (node (lf 48932092911641) (lf 1135001675037114412) (lf 107757508788256) (lf 48932092911641)) (node (lf 3825655833) (lf 100067101294636) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 91267719807008) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7047159865) (lf 1071933684510359564) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 9076861011850404134926) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 14362894422) (lf 9003056033251550101540) (lf 8412526040113556504708)) (node (lf 4362575921) (lf 8265105215404137693238) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 135250333057072) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3359067) (lf 9003056024455457079316) (lf 25840603750411)) (node (lf 1062952877763674276) (lf 954846689524039704) (lf 1099008059235991600) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1130534364192292972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 878307490923020316) (lf 9003056025554968707094) (lf 1237015)) (node (lf 101716973625493) (lf 138548935098396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130511268139532302) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 828737101985349640) (lf 8389566579) (lf 8389566579))) (node (node (lf 972878684850651272) (lf 963869287243235380) (lf 1071975465952673824) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 123156845821996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 138004279394336) (lf 1810525) (lf 1810525)) (node (lf 1024097) (lf 1107962482066325516) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 828743699054985236) (lf 4764852231)) (node (lf 3825606695) (lf 6715317487938654404632) (lf 8560118003799113007142) (lf 3825606695)) (node (lf 1614019) (lf 8855392024062220468288) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 891820486613844036) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722761) (lf 3244399) (lf 1107967979624333334) (lf 9597722761)) (node (lf 96218744414351) (lf 6715326497336932417564) (lf 1098979471933440056) (lf 96218744414351)) (node (lf 61028331806791) (lf 137997836746760) (lf 61028331806791) (lf 61028331806791)) (node (lf 61030076637231) (lf 7969660047360073564168) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118207768879239) (lf 10469531676) (lf 1098968476816801824) (lf 118207768879239)) (node (lf 65424633159703) (lf 8264961087021922041886) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 137998641790996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513849524) (lf 8781478916191355863048) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 846763051944411276) (lf 918841539252813888) (lf 8707610890496253411364) (lf 846763051944411276)) (node (lf 1548443) (lf 7822338317239982850094) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1130512369127571492) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 9076842996352382992396) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 6789140487533087719438) (lf 90119)) (node (lf 18144022470681) (lf 1008918479804039244) (lf 8781478931584518651940) (lf 18144022470681)) (node (lf 4094009373) (lf 100067638165556) (lf 4094009373) (lf 4094009373)) (node (lf 6510223393) (lf 1130522264866586662) (lf 6510223393) (lf 6510223393))) (node (node (lf 1122437) (lf 3391821) (lf 747678905225494548) (lf 1122437)) (node (lf 7181033515) (lf 6641611576436974796824) (lf 972878680487821360) (lf 7181033515)) (node (lf 15503909063) (lf 123158993305676) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1130533262130511942) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074117) (lf 734173610880778264) (lf 828744798566744086) (lf 46730922074117)) (node (lf 62126769446957) (lf 8264952078723155656732) (lf 9076861042636729712710) (lf 62126769446957)) (node (lf 16309199059) (lf 137998104920076) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 74772159660040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48930482233367) (lf 864785690951942188) (lf 134148203610144) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 8265105202209998159902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493337) (lf 1130512368188047382) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986815065) (lf 9076861008551869251592) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1062927584633159694) (lf 1597587)) (node (lf 1351843) (lf 1008922871206674499) (lf 1044925280483409956) (lf 1351843)) (node (lf 4362592287) (lf 7896071254737473241142) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 10402529328) (lf 1876131) (lf 1876131))) (node (node (lf 11610988683) (lf 3424597) (lf 7969822183543728963604) (lf 11610988683)) (node (lf 90671650296583557193433100) (lf 100065759117336) (lf 127550328799280) (lf 90671650296583557193433100)) (node (lf 127556637982856) (lf 9298122900026426048596) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129722466349) (lf 1130533263338471512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190661) (lf 10939990040) (lf 9076626829067826954262) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 1080949679992717340) (lf 9076870070726705397868) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 1130537656284774412) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507124990184) (lf 9002749773083725561864) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84628054252200188107210760) (lf 11543273516) (lf 1071964470836232224) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 105564659515436) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 107756703186971) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 7305649320498383061004) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 675621311187435540) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 828753594659766310) (lf 88859811120685952352403462)) (node (lf 4362477601) (lf 131953610063926) (lf 4362477601) (lf 4362477601)) (node (lf 7315693637) (lf 1130512370469748792) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593097067773902854) (lf 3318163) (lf 9076897043945958047764) (lf 9961593097067773902854)) (node (lf 1062952877763625100) (lf 10201186328) (lf 8560172056890246201400) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 738675560167014408) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 1130537662861443182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447000599) (lf 107212853329948) (lf 9076870023447705403414) (lf 47832447000599)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130531059349127182) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566517) (lf 972852292208689160) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286299) (lf 1080962874132160564) (lf 1108013059601661984) (lf 1286299)) (node (lf 516157) (lf 8855247898978539700270) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 138005084799008) (lf 6510321693) (lf 6510321693)) (node (lf 925761) (lf 8707691942095406694412) (lf 925761) (lf 925761)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 972858889278324756) (lf 10134560903)) (node (lf 7046897703) (lf 8264843990133075312664) (lf 8560181054193896308774) (lf 7046897703)) (node (lf 1613893) (lf 9298122889031309770816) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 972885282054144068) (lf 7986815079) (lf 7986815079))) (node (node (lf 1163404) (lf 3252619) (lf 7231862349700968775702) (lf 1163404)) (node (lf 131404458746023) (lf 7895918118056491204636) (lf 9076770962947600744504) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 1130531058946473992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 675614713043927048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615985488007) (lf 864777994370547742) (lf 882796790993436704) (lf 100615985488007)) (node (lf 93696104703966975552176150) (lf 864777995108745246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 85222083919892) (lf 5973401685) (lf 5973401685)) (node (lf 7986798679) (lf 9002893888271801679880) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414155484147122316) (lf 963875879145463872) (lf 828752495148138532) (lf 8117414155484147122316)) (node (lf 1564827) (lf 954858784151945262) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1130531060825522212) (lf 16980353181) (lf 16980353181)) (node (lf 3358987) (lf 6051207674188580175886) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 7969732108252646506510) (lf 1138821)) (node (lf 53328528793625) (lf 13691543628) (lf 882795692287361060) (lf 53328528793625)) (node (lf 12953559213) (lf 105565196386356) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 1130533259983028262) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9597722763) (lf 3539277) (lf 9002758786880050085908) (lf 9597722763)) (node (lf 11745452171) (lf 9297942723055982067736) (lf 1098979471933243440) (lf 11745452171)) (node (lf 14564253893) (lf 963886874261880910) (lf 14564253893) (lf 14564253893)) (node (lf 16175145189) (lf 138003205521488) (lf 16175145189) (lf 16175145189))) (node (node (lf 83418980732527781374738436) (lf 864780748853870616) (lf 1044917583901753366) (lf 83418980732527781374738436)) (node (lf 7717953587) (lf 8264961085922410414108) (lf 1099005860212703312) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 891797947766325260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856716849) (lf 1071931485487104008) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619751945) (lf 107213927071788) (lf 101160438923296) (lf 18143619751945)) (node (lf 3825655861) (lf 123155906297886) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1130531059885998102) (lf 778333) (lf 778333)) (node (lf 958553) (lf 747674506507845644) (lf 958553) (lf 958553)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 8560117990604973473806) (lf 1409359877)) (node (lf 1351717) (lf 1135023662652096579) (lf 1107975676206120996) (lf 1351717)) (node (lf 12953575607) (lf 7896125297933001785398) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 127553751547952) (lf 1892515) (lf 1892515))) (node (node (lf 11610988677) (lf 3359063) (lf 8560172037099036901396) (lf 11610988677)) (node (lf 95119232770189) (lf 8265006119719660945432) (lf 135247849717808) (lf 95119232770189)) (node (lf 7181279307) (lf 9298239993616737894484) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091627) (lf 1062977065811017832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670533) (lf 878288799225069596) (lf 8781541974282720559126) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 8855392004271011168284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206549) (lf 738675560569667598) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175169768) (lf 7305658325498614562824) (lf 16175169768) (lf 16175169768))) (node (node (lf 101715094462601) (lf 918841538044854318) (lf 1062958370958917664) (lf 101715094462601)) (node (lf 4362543129) (lf 11543363628) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 108862053597216) (lf 2056415) (lf 2056415)) (node (lf 8389566573) (lf 747674507178983436) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 675621313334919188) (lf 13221798021)) (node (lf 1035927981531652258) (lf 16107462768) (lf 972868784883105830) (lf 1035927981531652258)) (node (lf 106115624304824) (lf 8855355995265201438784) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 1044936279022436408) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 3514795) (lf 828744798566613014) (lf 10671480971)) (node (lf 61026184060967) (lf 8265105198911463276568) (lf 7969885253729721565240) (lf 61026184060967)) (node (lf 121509793800333) (lf 85221278351368) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 6789041405042750504968) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84023517546404981246148614) (lf 1008892084880957468) (lf 828752495148040224) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 783713201815928862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1071934784895041550) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 1098953083654111240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 12080144436) (lf 1108019656671526944) (lf 1286173)) (node (lf 1007679) (lf 8264961095818015064110) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 1130494776941264932) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 9002893890470824935436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1098959680723746836) (lf 11208351879)) (node (lf 7046832165) (lf 6641539518842936737816) (lf 1062940778772955174) (lf 7046832165)) (node (lf 11953940565910645915652) (lf 9298239982621621616704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 1062957274601717828) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 3187075) (lf 8560027923010472411158) (lf 1543675923)) (node (lf 1071961176664260774) (lf 86871887822876) (lf 9076861034940148318264) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 1130534357481406472) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436268774) (lf 675614716265152520) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 6715326495144419672198) (lf 107212987547678) (lf 1062940778772611104) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 105563719991326) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 1062934734143586324) (lf 5973401625) (lf 5973401625)) (node (lf 135805928259798) (lf 9076689871766028861448) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 52228882882575) (lf 1135014321366990912) (lf 972867685371478052) (lf 52228882882575)) (node (lf 2056371) (lf 8265096203806836424750) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1107975678689460260) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 8781325797102559870990) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 9076536752677232869390) (lf 1138823)) (node (lf 53330676293661) (lf 123151745400899) (lf 9002893903664964468772) (lf 53330676293661)) (node (lf 12685058205) (lf 8265096207105371308084) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1107976776053604390) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3178833) (lf 81369229557780) (lf 13624270987)) (node (lf 26941055131685) (lf 7527082313574408159256) (lf 1062957271447273520) (lf 26941055131685)) (node (lf 14564253833) (lf 1008923970718318670) (lf 14564253833) (lf 14564253833)) (node (lf 15906726091) (lf 138004547862608) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 107212584894488) (lf 1107967979624464406) (lf 99516071190675)) (node (lf 16308936883) (lf 7822284264148849655836) (lf 1108015258624950352) (lf 16308936883)) (node (lf 64327403610133) (lf 972862741059141644) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 738665108900970504) (lf 7584194641) (lf 7584194641))) (node (node (lf 48929945329673) (lf 963864884029186092) (lf 1071957873766367264) (lf 48929945329673)) (node (lf 35737953558553) (lf 783720898397323308) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 1098963531296833558) (lf 778323) (lf 778323)) (node (lf 7852466233) (lf 891789696731185164) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 8560181040999756775438) (lf 4630618117)) (node (lf 810742502000967812) (lf 1008923975214694486) (lf 9002983975657512042532) (lf 810742502000967812)) (node (lf 12819292319) (lf 1135007169977630774) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 130852286480432) (lf 1990851) (lf 1990851))) (node (node (lf 13758734477) (lf 3539287) (lf 972858889278717972) (lf 13758734477)) (node (lf 130304812884133) (lf 918817892102406168) (lf 1062977062656868400) (lf 130304812884133)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309074) (lf 810737553593761820) (lf 1071939182068891670) (lf 7822230220957885309074)) (node (lf 134702322573461) (lf 9298122869240100470812) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 85221681004558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 8707610875103090622472) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007061) (lf 11678277678) (lf 129749620490272) (lf 119309428007061)) (node (lf 106115288719513) (lf 9298122878036193493036) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 118753161642011) (lf 1728667) (lf 1728667)) (node (lf 1139548161054572732) (lf 76971183046668) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 9002686729286012026900) (lf 2617319431)) (node (lf 3288653861) (lf 16912449603) (lf 1098969576328527910) (lf 3288653861)) (node (lf 565315) (lf 1080969471202017344) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130537659237564472) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745353871) (lf 3195245) (lf 1044917583901622294) (lf 11745353871)) (node (lf 91276186993368266130636814) (lf 131951596797976) (lf 9076689898154307928120) (lf 91276186993368266130636814)) (node (lf 1062962225558880396) (lf 1130511267736879112) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298226494919463764140) (lf 666607514862911496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421443301511) (lf 1080971123422527516) (lf 972867685371379744) (lf 87421443301511)) (node (lf 31339772698647) (lf 9297969747952281223198) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 85222083526676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461493) (lf 828737103596027912) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736280084) (lf 1135007169977540662) (lf 7305658340891777351716) (lf 85837127663781805736280084)) (node (lf 94905178124558540946620442) (lf 8855301942174068244526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 828752501791981604) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 1062926485121794060) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 6789140490831622602772) (lf 13356032135)) (node (lf 3825606665) (lf 7895918115857467949080) (lf 8707908129171172032550) (lf 3825606665)) (node (lf 14295801989) (lf 13690847308) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 1098986071620747332) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 3416479) (lf 9076536757075279380502) (lf 14161191059)) (node (lf 3288719405) (lf 7084333436405832597532) (lf 1098986069003206724) (lf 3288719405)) (node (lf 1513271052884099148) (lf 698136016963354636) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 131957436235950) (lf 9002686722688942260232) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7896026205551489900678) (lf 1080971123556745246) (lf 101158828245024) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 9298077834343338311710) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 85222217744406) (lf 6510288921) (lf 6510288921)) (node (lf 135805122822326) (lf 1071931485487497224) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 86441664369572614550798350) (lf 112161125417036) (lf 1098968476816900132) (lf 86441664369572614550798350)) (node (lf 9224227824150015983770) (lf 8855401021365870575662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 1130504672680280102) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 78068547059726) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 1107963581577822222) (lf 90117)) (node (lf 999903581552459926) (lf 963882476215304259) (lf 7969822192339821985828) (lf 999903581552459926)) (node (lf 4094074925) (lf 138550143057966) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 91269867634726) (lf 6510288977) (lf 6510288977))) (node (node (lf 10268778631) (lf 3293511) (lf 8707601874500905631764) (lf 10268778631)) (node (lf 10920940896786848186376) (lf 7527046284777389129752) (lf 882806686598234160) (lf 10920940896786848186376)) (node (lf 12027664488512300269574) (lf 117661435084876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465171) (lf 116561319460899) (lf 8560036930209727168534) (lf 29139004465171)) (node (lf 62126769446959) (lf 7084360458003596869660) (lf 8707836089169320017990) (lf 62126769446959)) (node (lf 7718215763) (lf 747682759690207244) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946257) (lf 828737101985218568) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48929945346069) (lf 13087522846) (lf 127550328537120) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 8855392005370522796062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 882790749182656534) (lf 15101272279) (lf 15101272279)) (node (lf 974953) (lf 8781623031379431981064) (lf 974953) (lf 974953)))) (node (node (node (lf 1335435) (lf 3277089) (lf 9076545759876487626766) (lf 1335435)) (node (lf 303139) (lf 1335374) (lf 8781541981979301953572) (lf 303139)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 138001863180336) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121271134789642) (lf 3342675) (lf 1107966880112836628) (lf 9887797121271134789642)) (node (lf 59926672416805) (lf 98966247473176) (lf 1044943972181000240) (lf 59926672416805)) (node (lf 15638143113) (lf 16912449614) (lf 15638143113) (lf 15638143113)) (node (lf 1941613) (lf 138005219033168) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 1080953530968047640) (lf 8560117995003019984918) (lf 86321931657349)) (node (lf 64324987412517) (lf 918820091125661724) (lf 9003074085033454960744) (lf 64324987412517)) (node (lf 102762974708232082422267924) (lf 1130533258238197772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129454063665) (lf 8560027915313891016712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48932092846089) (lf 1135001672419401772) (lf 972885277557686304) (lf 48932092846089)) (node (lf 4362543157) (lf 7527136367765052981292) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 10402267168) (lf 1827037) (lf 1827037)) (node (lf 13872483031964266987576) (lf 1107962482066194444) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 9076870019049658892302) (lf 11074084997)) (node (lf 1368103) (lf 1135030262339436640) (lf 9076843009546522525732) (lf 1368103)) (node (lf 35737953509409) (lf 8855401025763917086774) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315726437) (lf 138005219033136) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750407) (lf 3391835) (lf 9076843000750429503508) (lf 25840603750407)) (node (lf 1062944631225090188) (lf 963853888912998424) (lf 1108015258624950320) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 138553498501216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 1130537662727225452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 17044108140563) (lf 918820090991370268) (lf 9076843001849941131286) (lf 17044108140563)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 1130512367651176462) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679221) (lf 882780298319101960) (lf 7852679221) (lf 7852679221))) (node (node (lf 237595) (lf 1008905283517022260) (lf 1108004263508508704) (lf 237595)) (node (lf 101717040857240) (lf 131952938975276) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321749) (lf 129752774836256) (lf 6510321749) (lf 6510321749)) (node (lf 1024065) (lf 7231952416195958210572) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 882786895388737556) (lf 4764917767)) (node (lf 3288653833) (lf 7084252369413516525592) (lf 8707691956389057855526) (lf 3288653833)) (node (lf 1630403) (lf 9298113881832055013440) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1130512371275055172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9530605704) (lf 3285391) (lf 6125057705276382412822) (lf 9530605704)) (node (lf 131403384971431) (lf 7084261378811794538524) (lf 1107986671322398776) (lf 131403384971431)) (node (lf 44535523106831) (lf 972862740790706184) (lf 44535523106831) (lf 44535523106831)) (node (lf 61029808201775) (lf 8707529810309797806088) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 100615985488019) (lf 13087506460) (lf 1107975676205760544) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 8855256897381701435422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 828743703551475732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 9002839845076273135624) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990878240020267148) (lf 105558351306816) (lf 8781397866791225835556) (lf 990878240020267148)) (node (lf 2056381) (lf 7896125293534955274286) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 90170356006948) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 9003074034455920082956) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 7231862345302922264590) (lf 155659)) (node (lf 35736342749213) (lf 1080976073842098252) (lf 9002839860469435924516) (lf 35736342749213)) (node (lf 8389107757) (lf 7822284277342989189172) (lf 8389107757) (lf 8389107757)) (node (lf 106389051217826615441096736) (lf 1044926383417786406) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1253513) (lf 3440973) (lf 7231871355800711905300) (lf 1253513)) (node (lf 11745468587) (lf 7084333434206809341976) (lf 1044936275599491120) (lf 11745468587)) (node (lf 14430036103) (lf 9298239989218691383372) (lf 14430036103) (lf 14430036103)) (node (lf 860261) (lf 1130534361642156102) (lf 860261) (lf 860261))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 891795194289455126) (lf 46732801155093)) (node (lf 7583834161) (lf 9297969746852769595420) (lf 1062968266563715152) (lf 7583834161)) (node (lf 14295916691) (lf 828739305504964620) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 972852292208558088) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301641) (lf 918828892922937388) (lf 135247849455648) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 8855401012569777553438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 85222218137622) (lf 14564368537) (lf 14564368537)) (node (lf 7986815033) (lf 9076870015751124008968) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 1071934784022118414) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1080980469741125716) (lf 1062939679261327396) (lf 1368227)) (node (lf 4228309039) (lf 8265006136212335362102) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 16844980272) (lf 1925351) (lf 1925351))) (node (node (lf 13758472331) (lf 3473749) (lf 8707691946493453205524) (lf 13758472331)) (node (lf 90673421238059478307651620) (lf 864774696573861912) (lf 129749620490288) (lf 90673421238059478307651620)) (node (lf 127557845958792) (lf 8855446078252865290324) (lf 127557845958792) (lf 127557845958792)) (node (lf 68726792233005) (lf 1130534362850115672) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235077) (lf 10201096216) (lf 9076680872263355498518) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 10469621788) (lf 9076897092324469669996) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 1107962482402443276) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990184) (lf 9076536749378697986056) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84628054252200188107194376) (lf 13087637548) (lf 1107993268392067104) (lf 84628054252200188107194376)) (node (lf 466997) (lf 8265060173910305767468) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 107762541953056) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 738667310071709708) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 6789077440436839301140) (lf 13221601413)) (node (lf 100617059360903) (lf 15033172035) (lf 882796790993518630) (lf 100617059360903)) (node (lf 96716463925156082222497824) (lf 138550679928886) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 101165472284728) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593105863866925062) (lf 3375457) (lf 738672804677025814) (lf 9961593105863866925062)) (node (lf 1433647) (lf 7896161310237346398232) (lf 8707746009480191049784) (lf 1433647)) (node (lf 112713566560397) (lf 1130493675550572552) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 954852741669879836) (lf 9076897045045469675542) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 9297933719155262193694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 1062934733740933134) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852564533) (lf 1044909887320358920) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1071986461069115424) (lf 1302683)) (node (lf 499763) (lf 9297969756748374245422) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 135250333057056) (lf 6241820749) (lf 6241820749)) (node (lf 794689) (lf 9002839847275296391180) (lf 794689) (lf 794689)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 1044916484389994516) (lf 11208302727)) (node (lf 7046750217) (lf 8855139800492854706200) (lf 8707755006783841157158) (lf 7046750217)) (node (lf 11953940565911115702338) (lf 117660629778496) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1130522266879852612) (lf 7047274567) (lf 7047274567))) (node (node (lf 1163400) (lf 3309943) (lf 7305649325995941199894) (lf 1163400)) (node (lf 131403384938639) (lf 8264852999531353325596) (lf 8707908139066776682552) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1062934733338279944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143398363182) (lf 675614714117668872) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118208171532423) (lf 878307491057238046) (lf 891803990382395424) (lf 118208171532423)) (node (lf 93696104730989123407757334) (lf 7896071241543333707806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 137998642053140) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 891787498379329544) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 1008911876090257472) (lf 882795691481890852) (lf 1302559)) (node (lf 2056383) (lf 963865983540903982) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1062939682415673380) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 6124994650483552600078) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 8560027918612425900046) (lf 1204357)) (node (lf 53330676293663) (lf 13690830915) (lf 7969876235535350530084) (lf 53330676293663)) (node (lf 12953559197) (lf 7822338320538517733428) (lf 12953559197) (lf 12953559197)) (node (lf 15101313244) (lf 1071947981182058534) (lf 15101313244) (lf 15101313244))) (node (node (lf 11476770955) (lf 3408207) (lf 828743699055116308) (lf 11476770955)) (node (lf 15772016811) (lf 95667712540696) (lf 1107986671322202160) (lf 15772016811)) (node (lf 15637995717) (lf 1008922871206674510) (lf 15637995717) (lf 15637995717)) (node (lf 131957033582820) (lf 127553751547984) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 83418980840614172431630340) (lf 878307490654584856) (lf 1062931982679670806) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 1108013059601662032) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 1098953083653980168) (lf 7584194665) (lf 7584194665))) (node (node (lf 31338296188949) (lf 954857689941966892) (lf 972878680487821344) (lf 31338296188949)) (node (lf 31339772813337) (lf 9298239963929923944478) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1062934734277804054) (lf 761939) (lf 761939)) (node (lf 958521) (lf 76969035431948) (lf 958521) (lf 958521)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 8707691943194918322190) (lf 2483101701)) (node (lf 3557138469) (lf 1135023667417153620) (lf 8560262117887677497380) (lf 3557138469)) (node (lf 12953575599) (lf 112162400469046) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 138004279394352) (lf 1990891) (lf 1990891))) (node (node (lf 13758472325) (lf 3408215) (lf 9002893894868871446548) (lf 13758472325)) (node (lf 130303739125925) (lf 8855301930079440338968) (lf 1062968266563715120) (lf 130303739125925)) (node (lf 15772262603) (lf 131955623329876) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 1130533264412213352) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136348821) (lf 774708756574732316) (lf 9076689879462610255894) (lf 117110136348821)) (node (lf 101716973740197) (lf 9298113862040845713436) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1130493675953225742) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 747672310303211528) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007063) (lf 107214061289518) (lf 1071965570347876384) (lf 119309428007063)) (node (lf 466969) (lf 8855392013067104190508) (lf 466969) (lf 466969)) (node (lf 1826971) (lf 108859906113568) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 8560036924712169029644) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3522869) (lf 7969669061156398088212) (lf 1105927)) (node (lf 1035923583015338118) (lf 16107044931) (lf 1044926379994775590) (lf 1035923583015338118)) (node (lf 12953567420) (lf 112163071557696) (lf 12953567420) (lf 12953567420)) (node (lf 15638241477) (lf 1130531062167699512) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222795) (lf 3162467) (lf 891795194289324054) (lf 11745222795)) (node (lf 61026184060943) (lf 117657945423896) (lf 8560181064089500958776) (lf 61026184060943)) (node (lf 130305886822541) (lf 137997836484616) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 5534689829625983565832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421443301523) (lf 1008913529384468508) (lf 882795691481792544) (lf 87421443301523)) (node (lf 9002857884217955877012) (lf 8855220868584682405918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1130534357884059662) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 1107960283043069960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143888187405) (lf 13087703092) (lf 747687701318516772) (lf 18143888187405)) (node (lf 417835) (lf 100067235512366) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 90170355744804) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 8560181039900245147660) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 1107966880112705556) (lf 13355835527)) (node (lf 3825508361) (lf 7084261376612771282968) (lf 1107976775717748774) (lf 3825508361)) (node (lf 14295867589) (lf 131954281152576) (lf 14295867589) (lf 14295867589)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422740499) (lf 3219847) (lf 8707601875600417259542) (lf 3422740499)) (node (lf 1071952929991475342) (lf 9297933718055750565916) (lf 9076870042139403075640) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 1130537656016338952) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 7969669054559328321544) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7895918115861830975622) (lf 954849988058832926) (lf 1071947978161569824) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 7896125284738862252062) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 1130533258775068692) (lf 6510288981) (lf 6510288981)) (node (lf 135805928259766) (lf 972852292208951304) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 86440483642843358226989070) (lf 12886237248) (lf 1044925280483147812) (lf 86440483642843358226989070)) (node (lf 1400987) (lf 8855392014166615818286) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 91269867372582) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 9076473702282449567758) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 747675606690611214) (lf 1204359)) (node (lf 53330676293657) (lf 131948912164899) (lf 891802891542118436) (lf 53330676293657)) (node (lf 16980091061) (lf 9298113875234985246772) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1130538757541249062) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 1044916484390125588) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 810731501045317656) (lf 1098986069003108400) (lf 26941055131661)) (node (lf 15637995657) (lf 1080981565829988430) (lf 15637995657) (lf 15637995657)) (node (lf 15906726059) (lf 138004682096720) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 954852741401444376) (lf 7231952421693516349462) (lf 117108257235091)) (node (lf 12282388627) (lf 7896071240443822080028) (lf 1108016358136594512) (lf 12282388627)) (node (lf 64327135043605) (lf 1130522263121756172) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194609) (lf 6789140484234552836104) (lf 7584194609) (lf 7584194609))) (node (node (lf 48932092846101) (lf 1008900885470511148) (lf 1098979471933243424) (lf 48932092846101)) (node (lf 4362543159) (lf 9297942734051098345516) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1130537656955863062) (lf 778315) (lf 778315)) (node (lf 860249) (lf 76971182915596) (lf 860249) (lf 860249)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 1044913185855504398) (lf 4630683653)) (node (lf 1026919682631049378) (lf 1008923977362178134) (lf 9076770951952484466724) (lf 1026919682631049378)) (node (lf 12819226783) (lf 12214452278) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 138004682096688) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 3178841) (lf 1044916484390387732) (lf 112710479093893)) (node (lf 130303739076749) (lf 7822338305145354944536) (lf 1071984262045827120) (lf 130303739076749)) (node (lf 59928820162629) (lf 131955757547606) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1108013062084804712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 878300893853155356) (lf 1107967979624726550) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 117658213859356) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 137998239137806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 8781397851398063046664) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007049) (lf 864790088998453300) (lf 130849266335776) (lf 119309428007049)) (node (lf 106115288703129) (lf 117659287601196) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 118757658394656) (lf 2056395) (lf 2056395)) (node (lf 1139548160517701820) (lf 1044912086343614476) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 738671705165398036) (lf 4764803079)) (node (lf 3825524773) (lf 16913031292) (lf 1107976775717486630) (lf 3825524773)) (node (lf 581699) (lf 12885540928) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1107986671658254392) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3244397) (lf 1062931982679539734) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 138548666662936) (lf 1044936275599687736) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 891797947497889800) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 6789068426640514777096) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985504407) (lf 1134996726765027356) (lf 1044925280483049504) (lf 100615985504407)) (node (lf 65424767508519) (lf 98966650126366) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 747682760227078164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664330421) (lf 7969822176946659196936) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280076) (lf 12215148598) (lf 747687703466000420) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 9298023799943902789678) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 828752499644497956) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 1098955282677628940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305649324896429572116) (lf 7305658333200028598407)) (node (lf 7046897713) (lf 8264852997332330070040) (lf 9003056034351061729318) (lf 7046897713)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1130537660042870852) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3441021) (lf 747680004737122326) (lf 12013723795)) (node (lf 35737416622125) (lf 7822203199355556839452) (lf 8707908145663846449220) (lf 35737416622125)) (node (lf 12396716473473078771788) (lf 1130481581190922252) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 131407344877742) (lf 9076473698983914684424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 1134996726899245086) (lf 107756703318048) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 112160789856286) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565912) (lf 82471626735638) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1112522164304265398) (lf 1098953083654373384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572064459407374) (lf 112163272900684) (lf 1107975676205858852) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 882796796832153638) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 828740400520101902) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 6125057700878335901710) (lf 155653)) (node (lf 999903581552459918) (lf 963882483530252364) (lf 8560118002699601379364) (lf 999903581552459918)) (node (lf 4094074909) (lf 7084369478396991160372) (lf 4094074909) (lf 4094074909)) (node (lf 53332287299617) (lf 137999850012710) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1122439) (lf 3342663) (lf 8781388850795878055956) (lf 1122439)) (node (lf 1400875) (lf 9297933715856727310360) (lf 891813885987192880) (lf 1400875)) (node (lf 12027736546106338197510) (lf 8855446073854818779212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1130531063107223622) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 734172511369134104) (lf 8781397859094644441110) (lf 29139004497941)) (node (lf 4362477613) (lf 7527082315773431414812) (lf 8707908146763358076998) (lf 4362477613)) (node (lf 102158438002440724053245970) (lf 1130494775330652172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946225) (lf 882780298318970888) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18143619768329) (lf 783720904101576748) (lf 129749620228128) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 9298113863140357341214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 882787998591647766) (lf 14564384921) (lf 14564384921)) (node (lf 974937) (lf 8707908112678497615880) (lf 974937) (lf 974937)))) (node (node (node (lf 1597579) (lf 3309861) (lf 828740400520232974) (lf 1597579)) (node (lf 319523) (lf 639043) (lf 9076689887159191650340) (lf 319523)) (node (lf 4362592311) (lf 131953475846196) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 108862053597232) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121271134789636) (lf 3375445) (lf 7231952420594004721684) (lf 9887797121271134789636)) (node (lf 59926672416781) (lf 7084369463003828371480) (lf 1062958370958917680) (lf 59926672416781)) (node (lf 127557845958852) (lf 8265105231896812109908) (lf 127557845958852) (lf 127557845958852)) (node (lf 68727060930637) (lf 1044953871208480856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 8707691947592964833302) (lf 99516339658901)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 9076861061328427384936) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 1071941932861472780) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7583965233) (lf 8707601867903835865096) (lf 7583965233) (lf 7583965233))) (node (node (lf 84628054252200188107210772) (lf 1135014320024813612) (lf 1044942872669356064) (lf 84628054252200188107210772)) (node (lf 35737953542169) (lf 8855301941074556616748) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 101165472088096) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 738667307924226060) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 675621310113693716) (lf 13221568645)) (node (lf 3691372583) (lf 1135030259721961539) (lf 9076861023945032040484) (lf 3691372583)) (node (lf 4362543153) (lf 117659958689846) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 882806692436803640) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863667727) (lf 3440987) (lf 9003074038853966594068) (lf 43433863667727)) (node (lf 1062952877763674252) (lf 1008889885857792024) (lf 1108016358136594480) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 138554572243056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 1108015261108060268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650343447) (lf 918841536836894748) (lf 8781713111068560949270) (lf 30238650343447)) (node (lf 134702591025301) (lf 7084324430306089467934) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 137998239399950) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415253) (lf 891787497708060680) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 1008905279020490804) (lf 1062977062656868384) (lf 253979)) (node (lf 105565532897432) (lf 138550008840236) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 130852286480416) (lf 6510321741) (lf 6510321741)) (node (lf 8389402689) (lf 828739302619283468) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 891794094777696276) (lf 4765048839)) (node (lf 7046832167) (lf 7526974227183351070744) (lf 8781478932684030279718) (lf 7046832167)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 107762542051396) (lf 1892455) (lf 1892455))) (node (node (lf 9530605704) (lf 3309935) (lf 738672805482364950) (lf 9530605704)) (node (lf 131403384971407) (lf 7526983236581629083676) (lf 8560262128882793775160) (lf 131403384971407)) (node (lf 61028331806735) (lf 1130522262853320712) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995278) (lf 8781316786604770230280) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 118208171532435) (lf 774706001822973982) (lf 91262686642208) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 100066161770526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 882790749048438804) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 9076626821371245559816) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990895282651873428) (lf 107215269249088) (lf 9002758795676143108132) (lf 990895282651873428)) (node (lf 1564851) (lf 8855355985369596788782) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 972867689868099620) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 9076861010750892507148) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 7305649321597894688782) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 1135019264605519939) (lf 9076626836764408348708) (lf 53328528793629)) (node (lf 8389107741) (lf 8265006135112823734324) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095064) (lf 1130531060959739942) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1006739467) (lf 3457357) (lf 8560036929110215540756) (lf 1006739467)) (node (lf 11611234443) (lf 7527055291976643887128) (lf 1062950674377408560) (lf 11611234443)) (node (lf 15503777927) (lf 131955086458956) (lf 15503777927) (lf 15503777927)) (node (lf 925801) (lf 1130537660177088582) (lf 925801) (lf 925801))) (node (node (lf 29139004465157) (lf 774708756306296856) (lf 82468741185558) (lf 29139004465157)) (node (lf 1466419) (lf 98966515908636) (lf 1062977062656868432) (lf 1466419)) (node (lf 16309215443) (lf 882790748511567884) (lf 16309215443) (lf 16309215443)) (node (lf 7584211025) (lf 1044909887320227848) (lf 7584211025) (lf 7584211025))) (node (node (lf 48929945346057) (lf 918841537910636588) (lf 882806686598234144) (lf 48929945346057)) (node (lf 1515577) (lf 9298122870339612098590) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 972862741730230294) (lf 15101272217) (lf 15101272217)) (node (lf 7986683961) (lf 8559964867118130970636) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1089541) (lf 3424553) (lf 1107963581577953294) (lf 1089541)) (node (lf 1400995) (lf 1080980466318344259) (lf 1071946878650286116) (lf 1400995)) (node (lf 4228309023) (lf 8855301946572114755638) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 118757658394672) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3490133) (lf 9002839851673342902292) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 7822284261949826400280) (lf 130849266335792) (lf 90673421238059478307651596)) (node (lf 127557845942408) (lf 9298167936022699835476) (lf 127557845942408) (lf 127557845942408)) (node (lf 110016824881924623630630988) (lf 1130537661385048152) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136316053) (lf 13087473688) (lf 891795194960723990) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 7896161312436369653788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307415701) (lf 1130538755796418572) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175186156) (lf 747672308155727880) (lf 16175186156) (lf 16175186156))) (node (node (lf 84122774184073) (lf 810743601377476654) (lf 108857020432416) (lf 84122774184073)) (node (lf 3825639449) (lf 8855355984270085161004) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 107760394469408) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 8560027917512914272268) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 7231799298206673846292) (lf 11074183301)) (node (lf 127005875364007) (lf 15033983072) (lf 891803990382477350) (lf 127005875364007)) (node (lf 106115624304824) (lf 7822338327135587500096) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 138001057972280) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593105864873598986) (lf 3408225) (lf 747680004065984534) (lf 9961593105864873598986)) (node (lf 26941189349391) (lf 8265096191712208519192) (lf 9002893914660080746552) (lf 26941189349391)) (node (lf 130305886871693) (lf 747682759421771784) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1130538762775740532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84022336846697872777953286) (lf 954870333855924252) (lf 747687700647411744) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 94568603549726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1130533258372415502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 1062924286098276360) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269907) (lf 1135006070465912884) (lf 1108015258624950304) (lf 1269907)) (node (lf 1007677) (lf 98967723868206) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 138005219033120) (lf 8389369941) (lf 8389369941)) (node (lf 7584096321) (lf 9076626823570268815372) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1062930883167911956) (lf 13355786375)) (node (lf 3825606693) (lf 9297861658262689251352) (lf 9076689888258703278118) (lf 3825606693)) (node (lf 11953868503918561476612) (lf 8855446067257749012544) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927751) (lf 1044942876092203076) (lf 7449927751) (lf 7449927751))) (node (node (lf 1147016) (lf 3375481) (lf 738672807629848598) (lf 1147016)) (node (lf 131404458745999) (lf 8855148809891132719132) (lf 8781695115361749106744) (lf 131404458745999)) (node (lf 53331750412365) (lf 1130533257969762312) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090799) (lf 6789077433839769534472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 918821190502998046) (lf 91264834125856) (lf 118209782210711)) (node (lf 101717107957927) (lf 8265006123018195828766) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1044920335634071572) (lf 6510288983) (lf 6510288983)) (node (lf 13798700558169410289718) (lf 7969885227341442498568) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 18144022421519) (lf 1008913531800387648) (lf 891802890870849572) (lf 18144022421519)) (node (lf 1466539) (lf 1080959575597367342) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1071946881670430756) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 675618012652552206) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8707601871202370748430) (lf 1335429)) (node (lf 35736342732825) (lf 13691805772) (lf 8560172045895129923620) (lf 35736342732825)) (node (lf 16980123837) (lf 112162266251316) (lf 16980123837) (lf 16980123837)) (node (lf 15101313240) (lf 1130534359494672422) (lf 15101313240) (lf 15101313240))) (node (node (lf 13624254603) (lf 3457359) (lf 882786895388868628) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 6715425574329711493144) (lf 107757508788272) (lf 8633859947400709554314)) (node (lf 13356277897) (lf 1080980466318344270) (lf 13356277897) (lf 13356277897)) (node (lf 7449976939) (lf 138004279394384) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 918817891968114712) (lf 1071939182068629526) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 7527136358968959959068) (lf 1071986461069115472) (lf 12282405043)) (node (lf 64327403610181) (lf 85221547048972) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 1107960283042938888) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48930482233365) (lf 954857684640227372) (lf 1044936275599491104) (lf 48930482233365)) (node (lf 3825655861) (lf 131951999451166) (lf 3825655861) (lf 3825655861)) (node (lf 1007709) (lf 1071941933532561430) (lf 1007709) (lf 1007709)) (node (lf 7852597337) (lf 828739301008474124) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 8781478919489890746382) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 14227767363) (lf 8707836070477622345764) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 1008906378532208694) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 129752774836272) (lf 1925315) (lf 1925315))) (node (node (lf 11611119757) (lf 3424599) (lf 891794095449096212) (lf 11611119757)) (node (lf 130303739125901) (lf 9298023787849274884120) (lf 1071975465952673840) (lf 130303739125901)) (node (lf 13758980235) (lf 138552693194836) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 1071984265065775208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6641530511650192507012) (lf 878296495806578716) (lf 972859988790345750) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 116558702215196) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 747682759824424974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 7969741112153366380552) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 1008901980485607470) (lf 1107994367903711264) (lf 101715094446217)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 10402529312) (lf 1728715) (lf 1728715)) (node (lf 1139548161054703836) (lf 828739301008605196) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 8707538824106122330132) (lf 1006706695)) (node (lf 1035927981061849222) (lf 16107724912) (lf 1062940778772693030) (lf 1035927981061849222)) (node (lf 12953567416) (lf 963875879145553984) (lf 12953567416) (lf 12953567416)) (node (lf 15638241445) (lf 1130533261190987832) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 3195235) (lf 82468741054486) (lf 10671480967)) (node (lf 25841409253391) (lf 123155503644696) (lf 8707755016679445807160) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 828747552714588168) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 666607513789169672) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615582834835) (lf 1080953531236483100) (lf 891802890870751264) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 95668115193886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1130537656418992142) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706483601589) (lf 7231952413996934955016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85835946946058649289785356) (lf 954863182198366262) (lf 6789149506826970382372) (lf 85835946946058649289785356)) (node (lf 1007667) (lf 7527136368864564609070) (lf 1007667) (lf 1007667)) (node (lf 8389369885) (lf 90168208261156) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 972854491232206860) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 6125057704176870785044) (lf 11208417415)) (node (lf 7046897701) (lf 7526983234382605828120) (lf 8560262118987189125158) (lf 7046897701)) (node (lf 15369609413) (lf 138551351017536) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 1071964473856475204) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3375485) (lf 8781388851895389683734) (lf 10134659219)) (node (lf 1071961176664260750) (lf 94568469331996) (lf 8560181070686570725444) (lf 1071961176664260750)) (node (lf 12396716473473078771788) (lf 1107970729612066824) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1080995317913796782) (lf 8707538817509052563464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551489900690) (lf 1008893184392585246) (lf 1098969576328445984) (lf 7896026205551489900690)) (node (lf 135802505339063) (lf 8265060166213724373022) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 1130534358286712852) (lf 53332287332377) (lf 53332287332377)) (node (lf 135805928128694) (lf 1044909887320621064) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86441664234464075638292494) (lf 12885450816) (lf 1062939679261065252) (lf 86441664234464075638292494)) (node (lf 2056363) (lf 116559910174766) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 91267719888934) (lf 6376054815) (lf 6376054815)) (node (lf 3260687) (lf 738668406630514702) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 7969741115451901263886) (lf 1335431)) (node (lf 10625612834976808796184) (lf 131954482479182) (lf 7969885242734605287460) (lf 10625612834976808796184)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 942187) (lf 101165472088112) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3244369) (lf 1062930883168043028) (lf 1155085)) (node (lf 59926672416811) (lf 7896017195049270280216) (lf 1107993268392067120) (lf 59926672416811)) (node (lf 15638143173) (lf 14362001486) (lf 15638143173) (lf 15638143173)) (node (lf 16040943819) (lf 134150821412944) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 954870333587488792) (lf 7305739397988488773654) (lf 99516339626131)) (node (lf 16308953267) (lf 8265006121918684200988) (lf 8781713147352444665944) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 1044920335097200652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 7305649318299359805448) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31338296188937) (lf 1008900880973979692) (lf 1107986671322202144) (lf 31338296188937)) (node (lf 3825655833) (lf 7822230229749414133804) (lf 3825655833) (lf 3825655833)) (node (lf 1007711) (lf 90170355646496) (lf 1007711) (lf 1007711)) (node (lf 860217) (lf 1044912086343483404) (lf 860217) (lf 860217)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 8781695092272004923406) (lf 4630814725)) (node (lf 1026915284114751620) (lf 14362632278) (lf 8707908128071660404772) (lf 1026915284114751620)) (node (lf 864796144030826654) (lf 8265096208204882935862) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1597603) (lf 134150821412912) (lf 1597603) (lf 1597603))) (node (node (lf 7527046286980775231620) (lf 3277145) (lf 1071938082557263892) (lf 7527046286980775231620)) (node (lf 130304812884109) (lf 9298077831044803428376) (lf 1099005860212703280) (lf 130304812884109)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 1130538761970434152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957683957892) (lf 864780749122306076) (lf 8781623039076013375510) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 123155772080156) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 882790748645785614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 9002758780282980319240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828746454143238280) (lf 107214463942708) (lf 135247849717792) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 8855446056262632734764) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 118755510911008) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 1062926485121531916) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 747678904554356756) (lf 1543626759)) (node (lf 2617548809) (lf 5829873772398985314328) (lf 7305739406784581795878) (lf 2617548809)) (node (lf 614467) (lf 7896161332227578953792) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1130538758749208632) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3309933) (lf 1071939182068498454) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 6420178592157042720796) (lf 1062950674377605176) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1130512367248523272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 1134992876326379548) (lf 1062939679260966944) (lf 118208171548823)) (node (lf 65424767508503) (lf 7084369466302363254814) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1130494775867523092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980628) (lf 8560117987306438590472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 13087719478) (lf 7969741127546529169444) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 882795697320525860) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 1107962482066587660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3211591) (lf 738671708118220820) (lf 1122313)) (node (lf 7046832137) (lf 9297870665461944008728) (lf 9076843010646034153510) (lf 7046832137)) (node (lf 8412670172895966150788) (lf 8855392030659290234956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1130538759554515012) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 3473789) (lf 6789149499130388987926) (lf 14161207443)) (node (lf 62125695688749) (lf 8855220867485170778140) (lf 9076843027138708570180) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 1130484879725854732) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 738665108095631368) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 1134993975838007326) (lf 108856349163552) (lf 1253401)) (node (lf 100617327796375) (lf 963857187447881758) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 738675561106538518) (lf 123709622509781) (lf 123709622509781)) (node (lf 974965) (lf 1107960283043332104) (lf 974965) (lf 974965))) (node (node (lf 105014031999119) (lf 954875282128011340) (lf 7231952429390097743908) (lf 105014031999119)) (node (lf 4362575925) (lf 8855446057362144362542) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1130511269750145062) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 891790796242812942) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 738668407435853838) (lf 286725)) (node (lf 8191210140077751713934) (lf 1008918473160097859) (lf 8707691955289546227748) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 8264961099116549947444) (lf 8389107765) (lf 8389107765)) (node (lf 6510288929) (lf 972868789379727398) (lf 6510288929) (lf 6510288929))) (node (node (lf 10268778629) (lf 3375437) (lf 9002749779680795328532) (lf 10268778629)) (node (lf 3154485291) (lf 94568200896536) (lf 101160438923312) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 9298167931624653324364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1062958374113345606) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 9076545764274534137878) (lf 46731190542357)) (node (lf 7583703085) (lf 7822230220953321111580) (lf 9003074066341757288518) (lf 7583703085)) (node (lf 14430150867) (lf 85221546786828) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 891787497707929608) (lf 7584211049) (lf 7584211049))) (node (node (lf 31338296188951) (lf 810742501865848876) (lf 130849266073632) (lf 31338296188951)) (node (lf 9076626847213796245654) (lf 116558836432926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 891797948437413910) (lf 15101272277) (lf 15101272277)) (node (lf 974905) (lf 8781713103371979554824) (lf 974905) (lf 974905)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1044913185855242254) (lf 1335443)) (node (lf 417827) (lf 1597518) (lf 972867685371740196) (lf 417827)) (node (lf 4362592303) (lf 138550545711156) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 138001997414448) (lf 1876163) (lf 1876163))) (node (node (lf 10537246859) (lf 3391829) (lf 828743700665794580) (lf 10537246859)) (node (lf 59926403915789) (lf 8264961083723387158552) (lf 1071965570347876400) (lf 59926403915789)) (node (lf 118760544960648) (lf 8855401042256591503444) (lf 118760544960648) (lf 118760544960648)) (node (lf 68727060930605) (lf 1130531064315183192) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525703317) (lf 1134996726496591896) (lf 8781478923887937257494) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 112160655638556) (lf 9076870068527682142312) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 1130534357749841932) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107241) (lf 8781388844198808289288) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252196339615170568) (lf 11544059948) (lf 1062957271447273504) (lf 84628054252196339615170568)) (node (lf 4362543157) (lf 9298023798844391161900) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 101163324604448) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 7231862344203410636812) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 6051207677487115059220) (lf 10000375941)) (node (lf 3154436103) (lf 15033172003) (lf 9076870031144286797860) (lf 3154436103)) (node (lf 4362543137) (lf 123157516910646) (lf 4362543137) (lf 4362543137)) (node (lf 7852630117) (lf 1130511270958104632) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 3490139) (lf 9076861015148939018260) (lf 9961448981879698046982)) (node (lf 8707709974640019669132) (lf 1080947480969461784) (lf 882806687403638840) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 698140414741495816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 1130538762238869612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836387863) (lf 89620667285532) (lf 9076861016248450646038) (lf 47830836387863)) (node (lf 134702859460757) (lf 7527046288075924013086) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 1044920335231418382) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566549) (lf 74772159791112) (lf 8389566549) (lf 8389566549))) (node (node (lf 221195) (lf 1080962877555081268) (lf 1071984262045827104) (lf 221195)) (node (lf 105565532881048) (lf 7084360467899201519662) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389402717) (lf 138004682096672) (lf 8389402717) (lf 8389402717)) (node (lf 925793) (lf 8560117989505461846028) (lf 925793) (lf 925793)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 81369229426708) (lf 9597689991)) (node (lf 3825524745) (lf 7822122132363240767512) (lf 8560172046994641551398) (lf 3825524745)) (node (lf 1728707) (lf 8855401031261475225664) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 138001863278660) (lf 7449944167) (lf 7449944167))) (node (node (lf 9530605704) (lf 3482023) (lf 6789140491931134230550) (lf 9530605704)) (node (lf 105015105872015) (lf 711654508266242076) (lf 9002983986652628320312) (lf 105015105872015)) (node (lf 61028197523471) (lf 1044920334828765192) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503521126143666995246) (lf 9002677715489687502856) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 864780749256523806) (lf 828753594659684384) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 7527136360068471586846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 891797948303196180) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896983) (lf 8707745983091911983112) (lf 7986896983) (lf 7986896983))) (node (node (lf 990895282651873420) (lf 954868679756505152) (lf 9076545771971115532324) (lf 990895282651873420)) (node (lf 1564843) (lf 112161863598126) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1044925283906158628) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 6051198666989325418510) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 738668409583337486) (lf 1106053)) (node (lf 35736342749209) (lf 1135019269370642508) (lf 7305793448880598712356) (lf 35736342749209)) (node (lf 12953559221) (lf 9298023803242437673012) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 1062940781927301158) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 80396297311661228071944203) (lf 3490125) (lf 8781397857995132813332) (lf 80396297311661228071944203)) (node (lf 15772000427) (lf 8264925054926368129048) (lf 1071957873766367280) (lf 15772000427)) (node (lf 1035945575395639430) (lf 138552156323916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 1130538759688732742) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801187861) (lf 810737553325326360) (lf 972859988790083606) (lf 46732801187861)) (node (lf 3691421747) (lf 7084369465202851627036) (lf 1071984262045827152) (lf 3691421747)) (node (lf 14430134419) (lf 1130511268005314572) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 1062924286098145288) (lf 7584210993) (lf 7584210993))) (node (node (lf 48932092846103) (lf 94568939372588) (lf 891813885987192864) (lf 48932092846103)) (node (lf 35737953558581) (lf 117658348077086) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638552) (lf 1044920335768289302) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 958569) (lf 9076473701182937939980) (lf 958569) (lf 958569)))) (node (node (node (lf 872488965) (lf 3457321) (lf 828740402130911246) (lf 872488965)) (node (lf 1466531) (lf 1135023665269669972) (lf 1098968476817162276) (lf 1466531)) (node (lf 4228243487) (lf 105565330604086) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 138003205521456) (lf 1892547) (lf 1892547))) (node (node (lf 10537246853) (lf 3539285) (lf 9076626827968315326484) (lf 10537246853)) (node (lf 90673421238057828838834188) (lf 7896071238244798824472) (lf 134148203872304) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 123159530176596) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 1130538760896692312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 734173611149213724) (lf 7969885235038023893014) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 8265096193911231774748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 698140415144149006) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175186152) (lf 6789149491433807593480) (lf 16175186152) (lf 16175186152))) (node (node (lf 101715094462613) (lf 918829992434565166) (lf 1044943972181000224) (lf 101715094462613)) (node (lf 532537) (lf 112161729380396) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 108856349032475) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 8707601870102859120652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 7305586274501646270484) (lf 13221666949)) (node (lf 819750800901554310) (lf 1135039060579942512) (lf 91264834207782) (lf 819750800901554310)) (node (lf 106115624304824) (lf 7896125303430559924288) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 1130522266074546232) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593105864873598982) (lf 3473761) (lf 82466593570838) (lf 9961593105864873598982)) (node (lf 26941189316623) (lf 116558433779736) (lf 9076680890955053170744) (lf 26941189316623)) (node (lf 130306960629957) (lf 1130494775062216712) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 639585917098639368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517438318590189256710) (lf 1008895937198424092) (lf 90163174998048) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 7084333437505344225310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1071941932995690510) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 1071931485487235080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 12080930868) (lf 1108016358136594464) (lf 1269899)) (node (lf 516147) (lf 819750794927980590) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 1071938082556870676) (lf 10134610055)) (node (lf 3288637449) (lf 85772107743256) (lf 1044926379995037734) (lf 3288637449)) (node (lf 11953940561512599404548) (lf 123158187999296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 1130531062973005892) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3449251) (lf 7969732112650693017622) (lf 1204243)) (node (lf 855780147877691534) (lf 9297870667660967264284) (lf 9003056044246666379320) (lf 855780147877691534)) (node (lf 62127843434573) (lf 1071941932593037320) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058031) (lf 7305586267904576503816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 918841536971112478) (lf 1044926379994693664) (lf 118209782145159)) (node (lf 135802102669491) (lf 8855301933377975222302) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348761) (lf 1130531059751780372) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805995245751) (lf 8707754990291166740488) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 34636696838159) (lf 1135012667535679552) (lf 90165322580004) (lf 34636696838159)) (node (lf 1466523) (lf 11677581358) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1098968479434702884) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 8559964868217642598414) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8781388847497343172622) (lf 1597573)) (node (lf 53328528777241) (lf 117653516173379) (lf 8707745998485074772004) (lf 53328528777241)) (node (lf 12685058221) (lf 12080234548) (lf 12685058221) (lf 12685058221)) (node (lf 15101296856) (lf 1130537658029604902) (lf 15101296856) (lf 15101296856))) (node (node (lf 11476787339) (lf 3539279) (lf 891794094777827348) (lf 11476787339)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1044942872669356080) (lf 1417261)) (node (lf 15638143175) (lf 14227767374) (lf 15638143175) (lf 15638143175)) (node (lf 16040960235) (lf 129752774836304) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 918841536568459288) (lf 1098960780235505686) (lf 86321931657363)) (node (lf 12148170899) (lf 864776895597117468) (lf 1099008059235991632) (lf 12148170899)) (node (lf 48933972254741) (lf 137998105182220) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695729) (lf 6125057697579801018376) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759285257) (lf 963864889196724268) (lf 1062950674377408544) (lf 31337759285257)) (node (lf 4362543159) (lf 138549069316126) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 1130534358420930582) (lf 761883) (lf 761883)) (node (lf 7852597305) (lf 882782497342226444) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 9002839848374808018958) (lf 2483134469)) (node (lf 99517413499013) (lf 14228676692) (lf 8781623046772594769956) (lf 99517413499013)) (node (lf 12819292335) (lf 1080963973643878454) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 138004547862576) (lf 1925283) (lf 1925283))) (node (node (lf 13758603405) (lf 3490135) (lf 9076689878363098628116) (lf 13758603405)) (node (lf 103915460010125) (lf 105563317338136) (lf 1108004263508508720) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 8855446079352376918102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822122132367603810436) (lf 783715955829489692) (lf 1044917583902015510) (lf 7822122132367603810436)) (node (lf 134702322573477) (lf 8855401011470265925660) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 1130494775464869902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 8560036922513145774088) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280490633) (lf 1135002774548742190) (lf 127550328799264) (lf 119307280490633)) (node (lf 101717107974297) (lf 8855401020266358947884) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 8255045664) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703804) (lf 882782497342357516) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 8781325800401094754324) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 16912769148) (lf 1071947978161651750) (lf 8486322024707295297670)) (node (lf 12953551032) (lf 1008911876090347584) (lf 12953551032) (lf 12953551032)) (node (lf 16443613413) (lf 1130534360702631992) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3342691) (lf 972859988789952534) (lf 11745222791)) (node (lf 61026049777679) (lf 9298239960631389061144) (lf 9002902921859335503928) (lf 61026049777679)) (node (lf 990904631520952460) (lf 1130504670667014152) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368015970476) (lf 6051198663690790535176) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118207768879251) (lf 1080949679992627228) (lf 90165322481696) (lf 118207768879251)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 698140415546802196) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 7305739390291907379208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127537679366701088780) (lf 1008906378532118582) (lf 7231871364596804927524) (lf 85837127537679366701088780)) (node (lf 1007659) (lf 8265006131814288850990) (lf 1007659) (lf 1007659)) (node (lf 15101305045) (lf 137999715532836) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1044912086343876620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 738671705970737172) (lf 13355901063)) (node (lf 7046733833) (lf 711652309242986520) (lf 8707836071577133973542) (lf 7046733833)) (node (lf 13758931077) (lf 1080976068271784012) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 3391869) (lf 9002749780780306956310) (lf 12013707411)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1044942872669454404) (lf 1071961176664227982)) (node (lf 1513262256791076940) (lf 1130538755527983112) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 131957436268718) (lf 8781325793804024987656) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7896026202252887867526) (lf 1008913529518686238) (lf 1107976775717404704) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 8855355976573503766558) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1098963531162615828) (lf 5973385241) (lf 5973385241)) (node (lf 1112522164304265398) (lf 1062924286098538504) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572614550798358) (lf 13087801408) (lf 1071946878650023972) (lf 86441664369572614550798358)) (node (lf 2056347) (lf 8265105211006091182126) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 137999849750566) (lf 6375989279) (lf 6375989279)) (node (lf 3326223) (lf 747675606019473422) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 8560036925811680657422) (lf 1597575)) (node (lf 10625756950164884652056) (lf 138546787237955) (lf 8560181053094384680996) (lf 10625756950164884652056)) (node (lf 16980091053) (lf 117659824472116) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 138001057775664) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3260753) (lf 1071938082557001748) (lf 42334217805837)) (node (lf 24741897609229) (lf 8264952076524132401176) (lf 108857020432432) (lf 24741897609229)) (node (lf 14564237449) (lf 15033172046) (lf 14564237449) (lf 14564237449)) (node (lf 16040943787) (lf 138005084799056) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 1008895936929988632) (lf 828744800177422358) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 8855301932278463594524) (lf 9076861052532334362712) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1130531059214909452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 738665111048454152) (lf 7584161873) (lf 7584161873))) (node (node (lf 48930482233353) (lf 1080971124496269356) (lf 891820483057057824) (lf 48930482233353)) (node (lf 466999) (lf 98967589650476) (lf 466999) (lf 466999)) (node (lf 1007699) (lf 91269867290656) (lf 1007699) (lf 1007699)) (node (lf 729145) (lf 1062926485121400844) (lf 729145) (lf 729145)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9003074035555431710734) (lf 9463472261)) (node (lf 1026919682161262724) (lf 14362001475) (lf 8781695104366632828964) (lf 1026919682161262724)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 138005084799024) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3342681) (lf 1098959680724140052) (lf 1171471)) (node (lf 846771849111306380) (lf 112160387203096) (lf 1071986461069115440) (lf 846771849111306380)) (node (lf 59928820162573) (lf 9298240000213807661152) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1071986464089030764) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309060) (lf 864776894858919964) (lf 9076770944255903072278) (lf 7822230220957885309060)) (node (lf 134702859493557) (lf 131951865233436) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834291348) (lf 882783600545136654) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 9076545756577952743432) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 954862087988478004) (lf 1062968266563715104) (lf 972861642219094152)) (node (lf 105565532897460) (lf 9298167914032467279916) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956932425629850) (lf 127553751547936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024113) (lf 1098955282677366796) (lf 1024113) (lf 1024113)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 81367081943060) (lf 2617368583)) (node (lf 7046750245) (lf 6420169582758764707864) (lf 828753596270444582) (lf 7046750245)) (node (lf 680003) (lf 8265096213702441074752) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 891820488761327684) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 3162479) (lf 1098960780235374614) (lf 783713206178758790)) (node (lf 91277957943849737030778894) (lf 6641539521041959993372) (lf 1071957873766563896) (lf 91277957943849737030778894)) (node (lf 1062970472097415308) (lf 85221278613512) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856700463) (lf 666607517010395144) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615582834823) (lf 10940022812) (lf 1071946878649925664) (lf 100615582834823)) (node (lf 30239992635415) (lf 7527091324072197799966) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 85222083657748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 8707691939896383438856) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 103914386137229) (lf 918839882200670272) (lf 8560036937906308562980) (lf 103914386137229)) (node (lf 1548459) (lf 918829986730311726) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 891802896575283236) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8707908114877520871436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677795335) (lf 3227975) (lf 7969732111551181389844) (lf 1677795335)) (node (lf 7046897673) (lf 86871619387416) (lf 9076861025044543668262) (lf 7046897673)) (node (lf 1630279) (lf 9298113888429124780108) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 138001997496390) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7305658333195195957270) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 9297942725255005323292) (lf 9003074065242245660740) (lf 4362477615)) (node (lf 1513271053890756684) (lf 85221546655756) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946281) (lf 747672307484590088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619768341) (lf 10940039198) (lf 5369102368) (lf 18143619768341)) (node (lf 135801968320663) (lf 1080950779504345118) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 747682760361295894) (lf 14564384981) (lf 14564384981)) (node (lf 7986913385) (lf 8560262102494514708488) (lf 7986913385) (lf 7986913385))) (node (node (lf 855771350710796430) (lf 954875276826345539) (lf 7305739405685070168100) (lf 855771350710796430)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340830) (lf 891803996086911014) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277079) (lf 1044913185855111182) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p33387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4393922d23de09e4131920123b64f24115825504a643b41ab82cb0712152444188c911ca23ac373861d0ed950b633b91ef04f2098c90091db06f250a611582548ef350a4a35922728a2124c9088035244e51b48ed805904ce48043bc887111e61f8ca168080a8db19e4115825506f251b2a37c56127db4fb4040546da88e4802a35c497285151a644186e911922392a14d21b28ba4804a149467a3b6519613191eea8c70deca28543f80b6116c2a2848710f6220447888e30fc21ffca1f5461812600aaa14c05b08b608ac33d93c904aa43b41ab837924620e242a4887b110223c447187e10ffe50a4913818d287f02040028150a853016ca1f94290101517e01080bca8bb09e48f7545b85a21ba2a2cc37904a9515e2a0854521da4ece0d793b2a8ab1c9c33a86f4a8a71c9c9d2477988b200d423885610a2e1de4917834520f951463c29230a89f202c40b544d85260fe29f6d3ed10e1512e0ef813ca89300d42b04779806a11c42b08513245e19443bc54478f3e489aa22c6fd0d25510e33d93c8a88319d437d543f806a1274908543d88b619c42a18486a8774df443e543990ce2212a1bc52f068a04eaa1ac783246150ce2d784d4a86318cc37d542f86f648c2a16c19f22ad50ae319875c8ac31164325851508e1157e2af85ad0ac150a60c29156829f116c243814f06aa22021c4c6710a92121a1c3c38707ca0e22a13c8e90fe55096009800f02e1508e007817286ab238c3ff435186aa0f741a854218bae17e4307537b80f24deaa0fc17920c206648c94179832e068c834417582f2006c0ba43259daa3c4c1928efca83b08a40248238a8370ecc1d78a968ecb03d409a47618bae161c30746db8eca18943b040ad804202b499f46d78db6188c36b54198bb6184a47ec8fd106f239c41b4c638e921d3463154178cc20902379c6970de5505639a875e84af10e421d8256a82710dc1c0541181ea05caa07c621281b188c379540b886a1142a04c0f502751de639a87628eeb1dd43168778a80f4aac95686ff2551501621a8452a6a7072c9a985bea80710cc9cd540188c2175c2ec847c8c2f0f7c1f384528c2b185c2d1861490b323bc42c53ff8ed62aa29fec4610cba11f42f18533265d079e0e481e6a7f717ec30752b1a5624aa29fcc22d051a00aa9fbc43308994fd6339848588b612129f9c45b00ca121a9f8c31507f1153e11586810c7d144607e854f0a214fbe340806b04a54fb647987e2a7d74f8c44c53e99c7e1dfc72153e791f622a647788a8a5634abc3bf92b08e7718fc3d5873b0b7d4f9633a869288df1164237448188b612029f1c8f110f54f869f093e322de09648ad53e384e209948a653e1a29e460c12f9164a7bf16ac2de84d6a09706440c2819d20951cde3d58736a7bb1164322846e94cf074c53353db832a145c56647378e6e16fa9ecc75b0f714f5e07a8136a7ab12bc2e284c4904f10e441353d38bbe11cc26b53d1838a10b40a281f6a79f071421780c503f14f363ab87510c7d080e0e58202a7971534402c7d910311f4e3df8cc08f7717943dd413f8f521ee43dd87350cae18fa09cc139002604fa22bc2290086197c1a1823e88ab115c1ed84548fa300343e987d0891f01dc247455791de2012247c4630aae1a0c24753c38aae4f0a9e4c22b06ee09529e3c52f0b1d4f1633d8254a7870dfc9d453c18ca21a4a9dfc683277b1cd41bd8776a7770c741fc53b9862a0e0a9dbc02102e54ed620d841f04814ece07a8176a763118411480510055133e32c84cf08f94ebe14582bea75b23cc3fc48df91e2237a6a7cd531a9e16fa9d5c8c910ed4ea639a8776917b03dc1fc409b839e026a45bc8e31179205645b88148cd3199c33492c4a74f19fc34382f0826304c440a47db8fb6206a9d2c6970de14e8e3428254a74308ac12b539f81ea05c29cec41d03c904c648088ca823f04c408f802a8257046c095802aa7370a2c17a41e58bc607929ccc5df0a6d4e5e341939588c6123a9c9c4630d0e123a9bcc1c926f14e46115868704ad4e3e2098452a71b1b14162538b90e61fb647487eca7131054229538783924dda9c2c8e30ff5236e47488daa7071cd43ae48538bb2135a3efc7df10a54e062ed841b26ff1ea43dd537d91e621c29bdc68704a922c648088b0912b202c46647db8fb62252419c8f9106522de48088f48fb31f6445a485b916e234442d537183924dc29bcc5e726ef104c0f3482590ee2324412537588224d5a9b9c84d11de20329b8c5e90842079a9b7c6970da54db642688ef11f54dae33e86f0a6d30a2c1785367846645429b2c62d0c661bc29b1c6210c461bc29b0c67d0ee54d7e208844ca6bb0eec998535b8176079a9acc22d045e0fe29abc28b05894d56435880b91f2202a9a9c0fd0405212e47c884aa6a3119423385bea69f0c3c195534d8ad21404290534b8a0215329a4c33326894d1e18a93458516105c1fc5343838617540ec534188320494997533f83ce078c20c813aa67b09148b248d3861e0d9a413c1cb02b6080a37cc8f1104d1bde37b862b0df1210e3ef88428f9f1f3c469861e907f239c41f483b920220ea99dc0f500554ce60e58204a66f141c29c48f791f223da99ac8692667240440a481d91a22072998c40f0899204620b82c08fbb1f7440841e58392049c0f2532f83920792996c4b309a9) (ReplayFast.packedGroup 6 0x70c0ed41dd838607720eac1c303a9075e0e181d688d71164235446d88b211b20fdc1c503f507de0e281f683eb07140fa4249844a0922243c45b090d120e22d8482903f21b440f481390da204a403c86d100d223646888ac90cf234444747d590ce1f523ebc8670fad1fde43387f68fcf219c3f3400d91920032441c8c911052226473888c909b23bc426482d91de20b242fc8f910bd1fa647c87e890cb23e4444486192022182047c901011d215648088549047238c411486391d222723f5c8f30fd5187e46b861e8b4323142d048619182168242fc8c30b411416451850487b321941ec484790c20f62422c86307b11fa642f83d88627211418947d5908e0c4a047c7e9011d00363ea800c8faf1f5c006542f8ce601942718484a8430724a35453f80c214fa2bec57d2841505e1149416a7df08ac9f7451188ce14429fac06527e91eee3d487baa79f17dc9e753b584524ed2267c461099d03fe0e680fe8e7b1eac39e4295845a0a52129c22b04a509461158250896f119425b41e1839207820f1c1c903c507a60e481e8848308a4120423f845208fa11dc229047508f6114823c849f08ac127447d88c211f2350c7ad0d411ee63d487b88f6f1ea43db47b58f521ed218fc22f063d08e611482388403072c10042078396081a0ffc1cb03fd1ef63d487bc86ff01d41bf53c580ea510a9c8c07927214e8e030806520094dee1f683e707054dde1e1840f07894806115817501b2093a8f7c15300550ce6068802a85930ce41fc42c385860f7c16451db80da4e52463c5a107b24ddc4634f1f857a0fe2530c6970da103ce8f780f314c209948ed4a619e3e03cc530920126aa50d29a3c437268d4dde468886484ab01ac11593ef0d020b8c1748254a6ab01ac54e482b90ce20aa12ac25511e30db41fc437f84560dfc9d142578456095c0ff487b90f623c43f08181010148c6165817503d6033a917c379078948b611583790d0a0942056c5e7015948a643d88f10fc2020254ec22b1539489e46688a791f2229a90dd355089543b622d90eca42301e49c9447188b211c28abc41b07f13c7e78f91eea0fb08ac83e50ed8a8a121a45ac5a1116a23bc462507d86ee4dea807c0eb1f5701cc9ca4f1f9e3e09f40794de3881e114a54ec68528b129863ce80f291c311cc2c748d981e2060c0a845278a4e16fa43bc8f311b11fbe47887ee90e323a4470485d854a192426087788aab06cc2aa482f8042037a414c00b029914ee480885d07b103ce079853b00da3c7c03c94668a7703cc914921b0a7601ac8ed8067201e47bc167867300d243b48ab84a3244e053e0c4814e8fff145c01d81128a7714ec07947fb882e0d4a3fcc7350ee114ee29d91db28ca3c7a3f9c64f0c371a5c39386d48a7f19b427384848a7701c407540f38c363c7c914849b01e514c6115937a840b08ac9e241158a76169429f411188220afa079d21b0c363c7c914922d01e60454876944323b6128c2509227242219cc032817d08b6378c0449157032a41f407a8111090e21f44798871040a3eac01c8561245e0d143b283c70276178c9bb420580ca378c07091ef201e0b3c43b83c5040a05c2196c5fb0c25045625192270312455a088c5410a8650bc0bb40f3a452186c78f921b245a128490884a3244e022c3f980f32886476c33980651f5600e422d80e928c60f0c1e28321081e04441a29457245e121ca1d85608223455c33980651f5600e422d8de320fa078428b81d3022a29843fd824511c6297c44080d9090e15040ba40f3a452186c78f921b245a128490887f31f5600e4044808b0946489c22d8de321da018c2a280f30ce6121c43e888111e6238c43887f90ffe15849179157022241f41a283c3078e0d5c0a880ef027604d42989376822300e4078851703a60442079d21b244e43b42a280632452186c1c6845b23b608ac33d825506ae0de4918855f07122204140878111c620bc91787ff11ce054442780f301e20cb483e834515391fce90d922d0116128490884a3244e378c07091ef22ae403c030947323b619cc167814f21da20a443b83c3078a0c843f9907d01ea4e7c102c1770bfa10d410247f380c2116c01d85170ac248bca1c848710fa21ec43f88f311e223a43fc88bb0fe6044c08a857b0016083406354398a82150c91893a98cee4ea243bc673044a0d5c1bd8249246220aca1c943c905319cc112900f00c2116c43b886f119223c4414887b0492121ca1e83570a821dd4918414f80c2116c2a281ed090e053c43f800b11d21fcc0635473a01e455c913921b1bc608ac33d93c904aa43b41bc83710a8a07b42af81ff14f151c6065946da84e21faa35c5e303c5517632894518cee1a4aa23c3ed05dd48b690084a3288d48ae01d851701e211c40a8886f0ffb23c43fe45558aaa0dec0ba48d5868a14bc3b14335867a0cd41fc47798d2a1aba373c3450271187631786310055134626884cb0b7d186e914877928ce190430c861b045619ec12982550d260b2c1ab86fd28a248c4a2e9201279243b402b88d52422192401a922b0c3a1c9c90d922d092e489c373818d11c2020447487e491ab1274249922711aa486aa28c67b045609541bc945d240150fe02d943ca85b1ce41fc48eb8b5e184a3bcc779245123560c68671287d1db647988d50c3d1876a1692310ce2016c22d864f0d26)) (q (ReplayFast.packedGroup 6 0x490c342837f04a650a4878946505960d5c0c380cf0fe21fd4a13937d06aa208c43f814d043a1214077800501e2074430c908108e201040db94a694d3017c035825701e62fdc8eb8a6897ef138c030866b090a21fca13868506fe094c1658ac123ae4392534d1e90f1647ea0a7c0f309c652dc53486050d0a0dfc12982cb029e48148f9844317ed053e33587a1029e439a8ebc06109c618249ad515fa3e61e748f44a3ba6b628ea80ac06123f64394560946d071140169f5848497ef43c4a3281871582088441187f4951f14cc23e48f98c561b4212bc05f04ae2a3c47c8bf726aa1e0c9124fa9837601ac1bb824f02ee05d41e293770866008400993392806168c2fd80e9265e163c05e8513097252ec2384bf78f3a47fa53cc093052923e602f84990f3a480c9aa87832475095e02f88f91056487c04594930cf6455403593c526aa43ac12b81ed031251d453c4ac180ba5302547ca8f243e128c90e4a8f8932126c91940c98192456a51dc7a10f1247a49aa91fa91f31a242b2882b295e1292415c05f00d64e4a064d4b10f124d548b1405f80be40144159011200e128c064482b81e6017c80290071056403447c867327463fd4302943511c61e6c80984a12016514c80a84bb0c9213fc44d889926fa4f8c2358569090d23e6391871d0e22404c80a9453202d232633e88f89057401c24d80c984ca404a02fc05f00c203cc271808b1056474c8a680c923be128c25091dd23ae181446484fd113622649be93e3090a14fc241861923c615a4a29846b09764782464c0f30e3a1c448f0945323c503268a6806109c619ac391848510fa21fc9be942710c613f4300860523ba127c8eb86450b1e144c23880030076032483a81eb2936518a415c0f300be0184271808b0ce650bc43f8885284e20ac51d84a309422a3c16780cf11922b045fb915903da43ba5fbc061285e22144158673059e09241ab84e310fe509c46480cf0196000c431887d26fa158456284fd0c0a3ea48654ac58e3a1c445628bf728a607b48ae4fa986c24ea25fbd45321e52b168af81ed21e92b068a981ed21d12a3ea178885105621fc431942709c6453c8f891eb0c0a52ac27e84bb0dfa47d454794b521c92a3e339806111920b2c16b91f70cea1bca51dc05f01e650bc442882b10fe509c339806109c6022c51d82cf019e232413294649477017c079914f23e650bc43f886309c61c7ca5e48c99192033a51cd473245523ce324808d00720a94050938b08dd017e02f91d92972126ca59405f811603cc02f84a30936519c8aa921d23da0b3c47990eb031207b430a8a8e91e7022c02f84a3093650e48f682cf243a45540799467094201a45608571032a41ec0208fa911e6504407a8a3914762fdc21d923e9583483c90e80f328ce2b049119453244212ec38e864909fe226c9be846b0ad2145c56888f320f52b060799467294a483c90e80f328ce41ec28b8ac51582175c3b085ad0a6d2a3e53d948b151d48fea3082ee99334d8c9f2405f80be50dc24c91f104ca48ca02fc05f01e6159464c94af094a01b491f93e10c0a4efc8f990f128ca0b3c0c480cf0fea1fbc411889904420c2c27e53bf84ca1e249cb91fa9933235ca5680f3011648fc9f08605277e53140ba83c5086a4ce42fd8c990ae22b12a62c37b29871e1492153bf84ca1e243ca91fb277e47e2464c1eb11920922a29c67528a553060f680cea753458c9d491609f5303cc9078fa9097a504447993b306e64ce42d185af09ae3222a5fc5130c02163a91fc06d247d4f7625d93dca97b182427e54bba8e613e2a5cd1d909324772a5bd2330f3a480a91fc4e5247e4e543c486830cfe491aa5ac54503122b0aa59c79b23bd52c68ad87a122a152be24a94ad8f36487aa55d3f527d613daa54c51708d9529e2898136a94b23cc56254a38c9e1a4aa50c64127c9527e43184fea93b0f7c0f3549b80d25042a4cc3450a69525e33f9394a92b40243cf9010a9271e7c8ff54918f3e47a2a47c5d909a948fe27293950cfe48faa46d3eb09f1048609080fea45700e491548a18c9611c23fbd1f10a8e47ea27dc71d019e13ec3fb88a0a91710ec0ff548983fe10e421d824ea90f104c9975485886a07faa41d0ef0a8643e2a40c31701fd2f3e5f5814b179d51fe33b87f891af235c90291d504ca47a2a3ec0390cd648aca1dd43b090d51ee2da84d6a8f3176426b94778b5e183aa3ac5450a8e4892a39c86310e551ae2fd8200a8cf48743029154a4471394271922294d329a49068789240937866ef8de10b7d519687881ed22b5518e87181ed2299516687381ed22a1515e25e846ea88711bc30c8484a87347648ff826123d950de90f91d904ca47b29eac6fd27a950d699f93f4a7b319ac24253d590c613f29adc66b0e46121499fd3eb09f948ae25e93dca4030d1c29a4a698f1a1e849214901814e00aa47cd3650ee123ce07a941102ee10e4477c5fb267123a62ee841903cd239e2ee81e291c7138c270901691af235c8f9826123bd235e134827b23a52346340825291930d5c0ba48c5956229ec1058a689187060c91548c180ea4802456c1c9267d095e0e58256914706e4a1b485d8e0a21721c4c45b071105e60ce8178913b1ea49ec488f89da4f520ecc1c303b107ce0e281f283f307140fc486d8bce4d6a3d9c7a50f6508d6111823483b7) (ReplayFast.packedGroup 6 0x1bac98f47f1818e1fc47c4482b8d0e094a3f8c27d25851fbe336805b005e138491484848193031c7c480c90a4f491413792c28193031c7c4852725e2032493f853f84c64b0a293c0c71f1209e496140c9a6524b0c0638f891d8e3b1413e93250caa2b049e2823f00a601e4038914706824c2482090c700620604914853e818f3b1c76292c3018e1fbc9788527007e128c992827104ca491493f82b704aa032215bc33b056d032606384992612149c3f792f103764b0c251932501c24104030866b2632138c242887f284e087c8e6872326521cac1698ac704220322293d319018e127c7f28527228e4c0401c84bd018e4b0c24c84a326124c94031872304ca06dc93f84e109c601ac99483552081149e7f287ef25e2031c9618069093e4c0424c84a326124c6499284bd24561c8c439886304ca13e493f84e109c60ddc994852720811fbe06384a310551da645485a08dcf197c11f4531862a10dc1c240c79d8e3b1498f80c7248a010c373806d15864c943f8927f0a621da43438253268e1fba3b4cac3264a031c9228043263e1da411f47f195861fc49924ac389361b9a533c0b909b104b609693369053055c07f4821808601ac56047fd8caa08f2373c6e726311fbe11e87698cbe1da2373d3090dce0214063924500864b0c7638ec5094a2b0432a927f047e08f420b87ef04c24bc23f7c6e72602022c0639245263e115c1a0932b218e045428d864b00762b1443793e3285e410407091cd03c23f940ca8a668dcf128499280c7248a4c7c3ca932b0f42115c97840c7a586031c25082712649087e271935a818f2b0c8a3931f260247340c492c304b249fc0358271264a19eca14835704a60b2c13692f1007a193498c80c7208203840458b7c818f4c7c302818903da031c410886f043e2b14238856103a2431c289932b036a1b9a063c05d0fde1ff441480c697ef16b43074b7da60208c49618fe50586136415084bd15052b0e56192c2958b145c2384ac384e20964136932524fe4f1497842b7856e08e2560c67b0caa29a6a148253047e4d1c11e4a3b8cc208fa471c3e705892366330823c9103010c11c482b8f3a4c923fac1250832179c99747f1a63e097c134924525e2115c3b4c7952655137e42b836689b313642d384de8dd700eca5445298d8e1caa293c2eb0d024e8219cc0f5067250421aac2eb11a10546294852680bf018c8764005800a017c079882b201a022c3758fe900c61da480885450fe24d5480c838911020d540a888e3158606247fa41519a6634c4035868104aa50a41ab88d91fce010419e8ff501d206240ef815101de04d23f8c005292a1da602f80050946404c3b4900926aa1e0c80c4769800a128c3ce90128dd70014415900d00be01ac079837f20321bac80884a320261da4340942906ee1e2c8044769800a03cc02f882b201a1bac80884a32026127c805864506fe4064035901711c61c243c5900906ee4ecc7f3803b1f511bae1bf90191fea1bac80993c50f1a4022375c37f2032150c302867100d61bac3409429200e0ddc13d90088dd7405c4718709267e120230cc3b9089913ee2a290e6856b0ad434d8a78888710c42274257807212f40db421d855e20dc42241b789f2226c44c937d27c6510a0a7c0610a7e0b4ca38414d8e461c248fb40cf8d0a094a066c2930c7d032606780090199001602f80f304ae00149aa814d22c60324251878522b10326271806126aa458c338848510fa4df48ad80c90efe45648b0849f0376454c322914f26b618042c785130a5e11c401d905a829b017c002935504ae018407984e300d60534251867b278a094c1659015029e21fc24284830ed2520c2a2923a829f01ac33d825305964f14a138863029e033c3028ac509f90536079805f000a4d5412b806109c601ac0a6849f037606dc34093ef28520b2c1bb9015043a1214241866b0ed2490a10ec06109c621f443f937d284e2b0406590f121d2000c9ad8645297e11c20dbc0f300c2138c10e91fb248e14fc169887f284e06dc56090f8843b01842718671090a21fca1381b7291203c487290f505a643c4338848510fe21c439186ea836f0ddc918824e829b03cc002825700c2138c02f814d246647c4335848510fe509c0a782cb05a64fbc91b414f9582033c87781eb03620ddc0ba414d81e6017c002935504ae018427186051476530a078c1ed0a922df2002c00522a203c4251879f22b103c68a8879d22b50016079825709c6017c0358005094619ec250825328520b2c21b814f06fe52240789453029a484c8f890ef246a2b0425d871d0fde226427c414d80c2138c302879f23d247f49039459097613ea078c2cb01e6138c17a83df089a03c490191f121de110c0f68b6881e3138c302814d01e2193c43f93d50d25053e12b800509461284079806109c6053ca2981b7242648ec8f892350ce212ec38e948d090906dea2986050f3e48348f491fd240e50f425d871d293e21fa0a7c05f04ae0014251806b0cf650a41298437059603cc03084e305ea0f7c226814f246e47c433687110a7e21fc43886ea829f18140a7920d23d24824a1e8711267d053e3c681a123f6110c0458aaa829b138c30280f110fe509c4318ac109fa43d438190f281e3018429f84830a8a43d2002c0f304ae0184271805f00d6053c24f8a69240a48548f984430f0e))) (q (q (ReplayFast.packedGroup 6 0x137468383f307c2014415f849d009e357c0228cd11c5a06640228cd10c9e11dc2498e291c4a1fbc30d8e3889bb137404480ecaa8b01f407648f3898223caaa1c3772849550606f80e29c2713042374d4f8cf6094a42ec85d11ba4eac2374d359a6a0b4c1678e129a6b16f42d985ab0b7234d41688d4eaa7b073c0e580de89bb0f841f982c50b7a16ac26e8e351a0e54f426d8dd3054e262c25f8e28aa7b0f841f982c52a7707340e7954289bb54f41f083f3058a07340e784dd05460a94aa18d0089bb54f41f083f3058a16f42d5953b09ba55044c55543847a08a4313802a931707340e7898b131a00aaaa0d541097e12ec68655419a2a1304732553b87c20fcc162953b039a073c9d88dcfaa7e1284666cdcf04b209bc6664dcf9b9e098c664553faa7e09c41328dceaa7f379c12c8e0aaa7b0f841f982c52a7607340e78e0f2a7a00ac114953eaa7b0f841f982c52a76383ca9e953f84b237aaa9ec627047954ee2de81cd0b56073c115802b08c2189c26e953b1a4254f411e8deaaa7b118473882a1131a12f474b553b8b5616f423084dd2a7616ac2de846109ba0a8c4c6953d1a1a12ec68a553d88c254f2a9dc62708c254ec152898d2a7b130425f8e64aa7708f468041f5828e07d244ec5e108362272a9cc68700f24022a9bc343047554d604f81daaa671acc35f863eaa6313b42e2809f03b648fca92552f8b924ca2a96d371008e53b2a95c16502d600aaa89c6c30bca141c2bf84732a2614d499693ccaa53141c2bf8536a9e30d24a78552788c2119426a55258b8a52baa91c6bd0d6218faa90c7530eb218fa0b6c4390bfa05b4101551f8c5a18843b1551d895a129c33c9394aa3710e40ad81feaa3317f40ae8200aa2f17f40ae8202aa2b10e40b481feaa271a3c24484a4aa2316d42d7855caa1f17c45b8550d9212084c48f550b8b9a1d3c3d993e72a1314042b58520aa0f035c07554ed8bd253b2a7fc3ff05f653faa82c5e908421ee291ecf25247a09ac8f055038c1203caa5bc5e9296d53c632f824085ef17a4a7842f385ee0f9c1794127824e5082a6ac41929a9540617c94ff850e0ab2a7ec6c309a953ee2808860a9f3177430954f7a6f60bc2a7ac655048153ce2ee9340a9e30494a7654ef816e4dc2a76c421265d53ae05b81e2a9d3222440d54e787721152a72c68504a1538e28780fea9c3105430c54df88261862a6ec41526fd536e038824ea9b3213419454d7880608cc1d58330a9ab04940f048438cb608f2275c0c505ba210c27554d388664d72a68c40925861d3c40988ff2971533e3dc937f218f195c86386d4a99b0a6419354cb881e4c02a64c0c52905531e29d88310555531640e82dca88701d412748458cb608ea420c42d038a211c4228859107e510a40ec81d1081530e12282d8a6db4db419454c1847652fe32f865b0f794de605b9378a97b15cc29054bb850e0bf415654b98d5617443d954b788424dfaa5ac42103c952ce4268834a963040428f54af895e131aa56c5010ad21532a55c5f90c2552a612594128d831b0435a863ea94f0d5c122839f24c251c497654a58822114aa4fc3bb08a9526e20e80b503c2045c091808327f250d29d1c41f274552562ec860ea92702c4054802aa91b16bc26d548b8bb61ee2a44c0b901d9520e21685f502961dac0fd836728eb216440c54718d020942a36c5dd265d519e03882f4a8cb1db443e544b883a512a98fc231263d518e28580fea8c309749295459915e1f7c1985457902622baa25c5dd246150d605a9434a8870d8c0f682d8a86b078416282bf024650d2a1cc5f7018a07eaa1bc2bf286b196c11f540388224c029eac0b526e10d961228364a657175499553c9895e13aa9dfd47709b54ece038802aa427189490953a980ce037a9d1c5db27271b149bf538b8d8e02e4162535b868a1b6a99dc43108a54cde20a9300a48f10ec92353318cfa1dc2995c30f080e1d3c087832b10a221343ee88fb03ba1ecc04e86a305894ca608281d8a64b0d4c1f682c0a63f0274161531982664cba984c8a90a394c062198452a5e31774a4352c38806172c04f927f821e0772923c0d911dd18462eb8610a48b036417a5243a4ca225e33d82509087210c44b523f9112203a91dc65f047548ce25b85bea46302d40f352259016200a911c2bf051e1b42909c6330da1483e218920d876a4cc28ebd373066147360268238a2af195411d51478bba4e1a87cc5dd03cd18662188618a1e7015c02c805b21fd43b60d69410a1d31954873c04304794036037933a9f131d8c3ae831522ad20be037882f02f5228641f88448a7f012407640c98a362282063d00d01920d54063927e86ab01c41aa40c7818e14fc7c450c78c661d8a820c0490479406642d854c958f013456350178bfa4ce280ac65527c94046007823ea01b031c075500b808e512a804c66100a229a27fac253268e50a27f4c07527913f9e026865f069208fa7f2c66100a211f27d4c29507f13b1e34f82949d8b18cc31187629a6703d41a0813a96fb01445604ac78caa2b161a0823e9587193423747f18c9a515a375c3150709149e2ed937e81934ca40638f8901921bac7f280490a4d1bae3f89325005a031c7c492c304c609e4137927f25e249149e28051009a451c98090c700ae060404087e326fa4c640638f890fde4c2498c8497097a) (ReplayFast.packedGroup 6 0x7240e58945127a241410d894e928b2514488c9110412259a4a2c2152a1920ae03c882a8abb2a742ae49359b4636fc1328d9e924324846f9827d1c152486131826b1c6121ee465860a8fd7483ca1444f984e203ca02fc7eb00be0d54074405f936213e474980ed0fd608ac4d98d1500be24842de85ab09ae0fcc0e683e10392073c0e58db50112022c30e802b2852189c43d89351262241c13d82bf041e392c11f83b5128121ee6da81cd039216cc0e98d69026e04d43b0920f10f626ba27cc05f01da1fac4d88921045626cc26e81cd0392073c0e58cf90cb6010c11f861d005650a4231920f128a340425e84f91a0633fa680c4630392072c6808dab1a0725244f0c971041627924a2c4630b7a16ac26b81c9039625144b789e104160c2c6814cf981da1fac4d885bd0b5608ac4d984d709ba0fcc1f082bf011233e2680ce5f09c239d267cc1cd039e00ac31386350e5e1b52490c297147224846864a39808654ea490c22b0b6616e451c89210d0e34041508de704f6376483e8a9d272a12642ae4a39936633e451c8d019a0209c468e4a39854212f46f38ded1472552a4d8c5bd0b5603b43f5822b1366135c02f94991a2226c2686cd15054203ca67cccf91a1934460e685b30b56073c04484a30056183c18289ae93631fac07685bd0b5608ac4d984d700be07342d981cf0936022404584a30056183ca4c89b1135e0c2c681887b842a21ea681cdb519fe36c46e28dab17331384004c4bd001126be4d881cb13c225ac4f289ed041a26ba4d8c1c90396251449889531292250410989af89da36d24c5c10b2a1526166ce826d1b491fae68187ea924316f42d985ab0b7234441508de08fd70fcc490805f09ba0fa417787eb1a6a54fc49bc69728a91fae02f89b107d20fcc177898b07c2248415f80ed03921fac4c289370542027c6ef89af092a4f7a3f5c0ed0fd626ce0e681cf08c2011401547eb8fd6262c07685bd039a16ac0e784d71a4a022401549b1924226cc02f498b9242017c4d983e907e6340c17785bd13620f8449082bf0fd603b402f85ab1b9e135c5cc84bd011207340e7802b131627e415084e31a612e666ee8d3d1bf60a8427182cf1731340e490805f1a0654fc26e83e107e6248415f80ed0fe612849ef4d0387e60fa4aa149b39a06096468049b193620f841f98921057e13742de85ab08c2135c02f83e92a7a26cc1784cf9854237724d8c3e107e6248415f84dd0b7a16ac23084d70fd6017c1f482ef19f226c469a89b38fe654fa4d8c9b1136612f42718d3c99f3340c67c8d1989c60b3c4d949218fd6073c0e693b10b7a16ac26b822901da010c015805f09ba3564681808b1242128c1328d1c924333fc0e485b30b56072c68c860f0c0a24844a9820912ed35660e781cd0452010c01593b10cb635646fd8043039216ac2dc8dab1ace115c73c823f0682359429e81d3129a099428c8e6d094639a26b3c2611c8935660e485ab0b72072c25e894512de022c48b82091b3e09941308dbf1b4a128c56385371b76356428b8a009a4b118c07683e103920fa40e58d111cbe12f44a2896f1b62074c104820b1ace245c4f081b508991fae7018d1501da017c0e681c90b5616e40e7826504b2098474980f31c9608a49d88043158e115c0158e651ad23a7429e851b129a074c6da44f99a4a3442004c03909f2095c44d80090fd60282692c4e11a49552e38884e109f1552615f86d69ca309e4728554385e254f2a78c67b0d2552661f083e908a54fb613782791bb148a602694f09c4319d4378491d8c661b620a7c08d09ce053a48dc6970a9d21ee0e481cb120e242c10589128c3715940e685ab0b72073c71083891abe14dc28b8183123a246c0154389839a07242d585b9026e526409a405f8712017c3cd8e308713017c7188d07039638b430d93ed1c4a19ac1c48cd1008a010c7108dd304ea097c70e8df31c5206ec9aa922b2a8639044378d8127c6018c2a48486871300b413b827f04d6016c6e98e1d1be6013454e8d5f1c8221ec0be81b31b0248a41c4487b80b600b40e595431b0221ec1c453ed8c3600b402f8e311a0e5524668827727da374c0268d5eaa93126471653ed839a073c13b827f04d6374c70e8df3276241f4a1e8e211b02060471493ed2455511611b82bea87b016c02c80571c4a37cc83e8d8097bf09fc13b8e1d158a374a30dc05f1c6207340e7861b005608a41158a099ba6097c6f9461b9c52017c7188d070b7a07242d581cb08c2388426b84bd128a25bc38f922b10e6218c25e8da3041a13fa02fcd070b7a07342d581cf0c36017c01584611c4238a426b84bd141238b4508c4a301d928262b28e290b6616ac30686031411017e02f8e2d1a0e16f42d58e29093a388426b84bd1421017e5ef8cd100be126c712405f97be334468382291ba600dc02f886f094238843f88e2880bf08ac6f980650ce608a46e981cd03964f8c02f943d090e3604720854102f60dec12d8e1c97bf08a46e9822b04ba37ca30ec1cd039e187230dc61b1c422f7c6838e2927be12f47148e2d0b6616ac306860319112f7e0448cd10c36388468384dd07e60fa471493df097a125c712805b288a19d433d95491c7237cc1788d3909c20b5c5ef54458c9e5114a298e38a88b1384a228256aa930fcc1f481cf039619d433d82f101bd551e31586d88c37)) (q (ReplayFast.packedGroup 6 0x10649974d1985160b02376c6ed0dde18fa68acb232935344620495309a0f170ca5e40ad802202b2681c05b0909262e203898a99eb13b4a9247f1842e54ba0fac5f503e914162029328806f00dc3f8431388be14120e3c2270625023e0e3808e8fab089c3ea4cef88122f3a4f0c40d13c12b0e01e8ac299d7197ca9b40c980760322671c06921d9336e20594b8999b10749184cc98bc64c6215bc049056d331e21a88ee8dd3139c382866d05a61a54374486d839221b25f5c41303c90dae32d836a92431974490494788c6251a46cc05111b1149e20a852697d30144a0b4bdf886a545a5e7c5d32a692da62e9921b2a692d4699781e70122047a591c0b529a92a3e05b812694bb4f2c0fb4a3987ce0f6c1604a098bea051c0fb49f982b610e41c049ed85e20bd404893b293c317540ed49b38bce079a4d7c6cf0f750dae02482bb04810da61b583cf06d1263e02381df28be402a4a9c65b057208f2490c04f151d02360e681cf0119221634b867f0de10fbe03780de87d308641098a5c81970834531408d84520124015407b80f600be4a4808d1242032c2ad805f00f2252404680cb0ab6017c4c2892100e201d41f985b307d216e41f7827d1d06363c6a38885005e254c17a8eb50ac63aec16989e0910b3a0c2718e9287df252404689210196156c02f807100ea389469c888509c638a2065c0cb1c6209dc6e940cb84fa09bc6f3408d929203c40768cd119ce156c1388cc8805f1a5c4a483ef0b72248434089851fd2221413e826f1d06351c6c78de700b6196c2ad805f1a3a007c007802f011a153c11f8341068635b439e8181245a0b2c06594270fca0202442c949130a36047128e31287a09dc3358dd3090a196c2ad888500be341c3f3800f005e02045ef81811abd26164c2827f04fa38724c2ce511c6125de2ad80ec929325242ad80f101d9156e024855a929303c42d985b9128a25246688cc904da33549e28cc728a633bc4a98cdf19ea261424b8cdb0ac625da4c2ccf50f0a338a4a4c0f1128a25246e993ed278a514c4a98df1130a125c3c28de4930b37c40798ded1afa16f42d985ab0b72158c6f089778a92138464e494984e609bc70e94531292254e1f983e9245a519c54e49499c824f1433d864f0d261c9c4a484970f0a38b24a4ce391c8236042d985b91c4a158c4d78549193925166668df31ba60974668461d80e2039230dc04701c903c604280f08ab7196c15d823c81e3156c1f480f107c211342d985ab0c2607244a2861b0c3a082c10989528c3b250410689ec8c3707240e5896b126208644bb455b8c36367c03580f11b46017c2ad89848c3703c46d282611b4507c60f88de481e3022c078438985ae139c5e78b5081e30fcc1f485ab0b7203c41c4806700d601b403482ef1afe36046978d8704ca09641678d8f1afa514c56384571b2a12846ab8d990a7a139c6c184dd8a362fa21c4c0f1039a072c02f803f0c3a156c30d84a109460e244a4817302e20dec26e49498b7216ac29b85b30c1e35e46c58d831b1a355c30293da8c3725247f48d7d1b0209c46c7455b857628e226ec5b30b72126c251855881e303c4007803f00bd07c6752825f1c0d03c6042898f09ba05042d985b900be038407889490936128c2ad838903e2001412c861b1c5903c630e814107e607342d983e90b72073c1158a9d04a600ac17a84630ac60014078827128a626ca078c5b3028216e42b181cb1c5234e47128e4101e2368a4d9c5b3028216e42b181cb1d263a0c6a38dbf1d7603c627180f0931f13744fc89b30456263a4fcc06b131d27862a48bea929354fc4a4498f8942373c4a4ca091c61137632d823d0576021402f41f18b7216ac29b85b30282156c7038dff1bf6356c2a2851703062b2a03dc07b1d2d07be0f781f1118d0b1e295876280f71374163807b1bd638d425082711d61137626e80ea928f07340e7822b00f200aa163c07b0b5616f426a84dd058e348407583f307c207240e7803f058202f226ece3500f637ac1638d2101c209bc675407b858e348426e8e0f1c6a01ec070894880f70b1c69081cf0092073403d8e35045200ac2318e8709ba383c1f983e91a960bbc68c407b80f6364c4c78e3480f7251c26e814113c201ec6a549e19c6a019c67584dd04c6383a4c7c4dd1c1e01a44a4c26319d501ee05f808500f5251e0368ceb09ba263c70744dd89ba01c403580ea89bb13740e781cd04520b1c69080490056118c0e58e871a96138c4b881c91292189c30e823f2852370c105920f13c913761638d21039e01240e481cd045200ac2318e870c4e18740e58dc306aa08fc75f942909c2252490789e0858f02741638d4b128e1374675898f84c638d2089c7490225251e707807100bd13761638d4b013a340a163c1cd039e2da467584dd1c1e0b1c2718e8708c601b424d8eb1011200ac114825f1bd50b1e5b48ceb010a2da467585bd0b56027426d81cd0392073c1638e71097a27e459142c7813a0fcc0e683e10392073c4d993b1128e27e4163809f131d13765b48ceb013a01ac26e4b2393f62c8c0158dc30082074c6b84d0d80ea0ddc1274b6980fa02fc04e80e494ef29dc5b48209155529de10a820b14ed340e03384dc9a03003c06f4cffa8e611ba67cc07101bd26c603980de935f38a42708e2492cf019c0764945839a073c044808b0056) (q (ReplayFast.packedGroup 6 0x21143db5597813a4dc2acac233229d2a7e21f8a9eab270ff419540bb8176078a39dc6830e755646458854aab1f042ca84557b8c4255eaac6c42d188d562e14384030fd156262099404997f101c3d94c878c5a50c2642c011004204ea5dfd4ed2a5a04ea191c8330fd20c8c1554bab9756321c5df86a9197d2eae64286a5175532166428bbc953f55c41d88a9eab0f107c1fc55858e0e460aac1c65b0da154f620295792aa91dde1c983668a1314243bb4cad8e9a32b26d2c5711b49509620281c31092214429d87dd0b2a1412558c405020a51d42824765963a2ac4a9e810521a24184a128764ab030c3c194557f8e923a5aabec6310c6e1bc24d7c41f135d2cbe0858b2eaaf7188c37d5579821e5542abbc139020e4182abac31b070955ce2128c46a9b3051c0d24847a9b2211aab8c3a7075a2ac2ab7c7752a864a4aaadc7350ee51d2e3a1874b0c3d52ee3a6832a9b8719e431f4bcf8e7e556a436d4bb1b862f3a121c42d10aa4ccc1b181f3048602fc17742e590da203204bc2e5012d55b6404880d0a762134a66556b87be1132ab4c10b2159397e081810d0fad0f6614c83d893f3546c0ad8e5f13f1559e12582eeaacb0c6c1fc556385164d5cab0c2c12abf012432a823eaabb09dc945555b84620ca2aacc84b0651555e33d8d7caaab10142e7810f03b134be2168d2eaaa718843af4a3b80a228eaa3ac80d109a0c9a615c14b0bea0d9ca3a81f6872f0e5c60383a318550e5e1c88397181955469b9832a9d2f17542068e9713c1553e16282c12a9b0124373554b8092011c1a5445188364d0c22855438ed632e2a9fd44f19dd54f65b68ab1028a30aaa9dc41b1bd954de34b86810de154d67a3871f1e9554c60078136a8ab4f5ca2a552588361d6c2f087bc9b6b36d4a92520da8aa010c1a54e31886e48326dacdb51c6154be3168692aa4b36d46154c858d563212a86c48909554e6632a865106a12e260a481451711141e2bf850708e64e62a85c07505e55396116822b05e15316a3a8362a8ab0d2ca2a823ca89b1eb4a26541385c2504aa5ec5070afe177c2398534a97318ac369416982d2058c01554a9a93201d41774d798f5635e2a4dc04700920d42a4cc2f505de3b1e3409428812f025c7634d319a62330a652c57719491d063a087cea91b143c2df546787421dac9744d8d903221b62ab81a48feb332420c81c90bce1fd443680ad1b1951863a388fca8bf188c3ae4d8d9b1a3472a2ac34b0cbe0d3a47ec40b055a23f43d94d35862a34d26c9c2871b2550f608094ec99a317d42b58cd0a84f4f3c64f54179b860ab29f6c5fd040d4d7621a935ca7bf37cc63753cb8b9e041c2bb8524a76710ac6234d938dbe364a2a6c76b0a0215a40a5854ca763370c154539184ea494a74bc8131d2d397e72f83849d9f3b3c8128273200d4d2e2178b908a6f16dc2d48536a69315dc0d54a5d8ed614042fa8a5ca44b48940d552318b9e48c29a1d4ed068a5412994c5e929da0d143de500ba01647cca308f4aa017402c135827723a54c66347872aa58f173c2009231820e07628f7c15f29510cde1f683370581476e1d783b3156143b615d81e89a8f1ea420b8d47058216ac1a187bc9d27105c1998e92a0173c6412f8f2c9ff7041ca844fe988fa3f9402582be9d7f18bc31a86f09d7721541b14aa7873e0ecc5534eb5882e1d6436587b69c9719dc72587729d4b09e413e826324c1339e752881899ab10349a14cd18a0229724c2c98519ce334413d8cd49d630c541c04ea58aae06a274ed1170f62444a74bc8ff0f653a4e15983f89d0f080c03793389d0745947fc82d7230d335e73c8cd704f633a273cccd31c3e09fc7194e7580d205c2738ce1f1bee099c6694e6d90162782734c3ed057d39963ae83529cbf1a1403882529ca3394413982672299394677f825b1df9392e31286929c8b1b7c64f4e4190aa202271cc7b120b138d603481769c630e845584e2d914e200a712c06b285138761a082be9c1f15ac9a54e0ba9ca4e4412780750abd381e145841b0d8a1ef41a182c09bff1b1c1614dfb850a0aa26f8c7c31be137ce3e48cc09be31f2465f4ded8d861eea6f5c06700de06fa6f3c22f1b39379626092c69bc3168ca464ddf82b247ba40ac8150f6537760a9946281bb073418b934481b7037406d46638d7e198a6eccffb29b6459a6e2d4ff1b8720dc4074dbf80ea094a6ddc11d025e00aa6dac3b107362a9a6acc5df1ab136c623984d89b574cd40fc4da582920692066c3ed07be0fcc0664a7b95a2052c53d4da387da0f7c1a640db81b600aa620c11900552d865538c41028e2d826cfc34d069e013411e4bab8d4e2eaa6cec3170055366620b934526b20c6431f4d958bbe11cc69285349b274f3c21794c49b1f156c1a94d8d823a00aa470c4a911c212aa6c3c04b095903369ac80cd07f1360e214842516c1360602487fc9aff01c454e4d7d80e250a26bcc31907f1351e20b8d469ae3012c23e4d6d804205da6b4cf011aca45926b3c4ad23b612926b2c06b049d356e145841700f64d2415f4d5988e613526abc0970529352e11b82c29a8f0b0469ec33307f12d462f18b509a7305140f94d3588720fe2350c28f0d4134c63e18c6e999310646644d2f829617d40fb4d258b6a1352690c8d9047a010c256466388ea198a3a2c7450ed9219e43388389a3b) (ReplayFast.packedGroup 6 0x1ba627187ad0f5621c43748e770cea5966513863e9c8f388c13d827d04ca391c66c8dfd00d62a74b2c53d980c2138c9ec56599cf639f2b2bc4a319c1384e01c8e128f271e4c7264d738a021da4a844cfd897612f46b9855b19f9594e3ca9652acab33b413e8e36aca71e8472c4e1b8a86386a3a0ce6f0c96595470680650ce6089422d85a90f5216dc080851b019214f443786f927c6594cb0893f50cfa150475b877506ae09243708741196959563d5868506f21dcab29c7ab0ee21dcc2a083792c223832b25c65f2c9559463d88eb8958b0134562564f8efe592c75648778f0621dab26c74110dd592e3d587a91fce14dc3ae56498b7616a426b855b09a9591e0e98dc0ac8b370c11486610e8a590e706964184c638cab1fc78f1d9939ee3c5877f1c8e308473d46ff9d961dfc76446af8d2a1bfc357563d8efe33ca93acccf04ca334a6e1c2290caa370a43bc77d1d711d163d687ab08c649d2356c8770e8a1ab2b1dc7230e1238ea699c04d1a6515463d58550ac731c8c67045518d0615443b84e6b9cf61e5473556379d1a1dfc7474c218f561ea461056359c861ccc71f4c21868630826e1c7ad0f56118c6e156338f5a16ec1fb85b10b5239f473184630e7558c63d587a90eb91e5e3cb8e9eac5f19843d587a916db14ac3ae4aeb9d461e2c72648c581962314575820f04122c72575cb6d042a2baab13d6271c9d58b63108770ac571eb43d5822908c2198431f56298c8e145425d846a9cbb1e843c48e5cac4f1e2c75756258976192467f84feac4710543dc56218f1e3f8ab0fc41303c1587625d8649090a0004237547b8bbe51ec29e461b8082186ab0dc10705ca48c2b0cc6c70e59364e0628d92ac2f17ec21a8202ac2b05149e883931b1955361a1954cac2702dc26c56118ce64fca42ec4c100722172b07cf5b03123bb2b06d15122ce09747814235807a08d25d9cbb30d5631f2b05c5d717ee14d2b04c27904e647d2b03c06b04a554c600d9530ac0b075cb01c8950c15580620a87b6abff170c2f69509244e182a835d05b20d2417c835826f09463b52afeccd5289e07daafdc4151bd957e611980f2abef1b243ab87bcabeb01c46a7501184a2093c31090109eff072474985a91efd15362fa854c843f018410f40ad839202b25d3c401174d578e10795e2ab5f10b4ad7540b8826502a6eec11b1bb957ce2089404a9cb1944a7847f1880a1fc21f9c3f300f61a8c1f082c483df07140f754cf8bb6533a4f6d4e513d9529e16594a6a86b1074a1a433980de0ce2461c45911852da62048b6888f311e4090802aabe309c412c926e9e933c847a455ef8812076aaf6c27b04f209b47914ba788122e9aaf5c019001e02f2414c119105157a67a3825d249d579e2f885ed171d579632e847cabc710a450452758d0e18fa6b8c4d31ae143b613b825d24dd3dfe20b834121d93cd693a8f7f04ca3cd2af0c41b0f790d361f283db0699577e2608f9aabbb03e409b55db84b209bc79955cd84525732aecc5e90f79575e254846108ea18fa73cd00b067638cc669826b1bed335e66b8e78a177103c9fb4ba7881a2e9a285d0bb03a63f5a090c50b02415756780918304d64592ae9c26f01e534d60e58d34aba31b14a924cd799ae09e413e8e529d4b36ec997427f9d4a09faae7c40103b5573611682c0989b17142e18c4cab97196c36c48298a1e20a27dccfb9255557267a38267249d50ae32b942b0db1571e3288655069949d6131827d24e94ca620d9328ab8b05243b5913eab8717242e285c316490cde20b8336ab8310241828b68a4a3106ca9087bca3bb0f9c1014f49a3e2494412e8f489d4b3a948ee826504f63cba8eecea51e6e09847ae491d8c4a2472790d1dd1e6a096479051dd84de098c8ee55bf816600aa090c3170241439e32d90e690530c5c41455478c42551a1a8c351069e105c11e4de59bca4b72992c3e501fd31060238c4095c702f40764a7385fe402a1f4c4172649032e1f480cb07d229cc10b8ae287d3086c1f440cb8422032a6b8c6591ae156f61f283db06a556ce18b8352ab6356c4ad94acb8af22b2a69ec13103ed2b2e2b6857315950cee19d8d3cab770fb41ef835284ff56ec924925304fe3cb2addd5bb1e9609a47a055bb84d6099c9454c5d8ada15cc62e4fb99f72130494a55b980de01c47584d9da6b236741fc55b785a60b3c8b955b58c5a18843ae49b3816e26caad9cb4f05f22d126abc419039218cc6ab8d7886cb10ac1b24c7f8b8e17142e18c7eab630bfc1828b429adb00646b641f3885e07140f955af8bea052c0fd55ad8c72189c3b155ab88522e42436c09f0d5221b2ab6c1c3021e55b4aaa42db85f20b6a47ec09f11f90b6e14382daab53236442295a7a83a1362ad2c5e1279a1ee2accc10f28ea5552a06d3e50cea5032a9ec74d2a7955c62b881471b1a282242acad505ab2e441048b3c83e74ccc42a853b03e60b541b14ce7a83a47340f04cad828e339a5b0c1e50ec529ee53d8b609843197c3af4c0d981a32b46104c0d8e9256625c4c65b048129ee5c48a7a953f55c454f8c0cab471b9c11f865b0f6d568611f801b0c4a0c7a60cc10718311e6e8f8879b23e530ae2168c2aa4ff10142e7927eab3f070c0e28aea8177179c09180ba84870514121559d84be3dd2acdc84b064d2cbe0828b2eab331d1c60c523ba476))))) (q (q (q (ReplayFast.packedGroup 6 0x8a415285370aba39bc75b84bb0cfe18fc32f8eb909323a9c29a85151d4e16c42d48dc10c1e181463d455d8aba39dc24c82290f561eb4231867f0c7e197c735455d893208a437487450cbe137425d855d1c7e3b241aa82290e8a197c6aa8ead09ba59242d883eb0b52183c6e493390c0a2dd413d81ed1cb241f46cd455d8dd201b434393950aba1e54717827b1c9d15762d885b720fa1572374c4630f5a1eac11486e90cfe18fc32f86ff1c2e12643ca8e088dff099471f8795093238ba374ce1504ca38ea29bc2a508c61eb43d5822919d233c433f863f0cbe33cc3bf879519ee154467242a5854a334c26e82a519b212ec67487030dba1a8cb2483f507d61ba43958be50dfe0bc466b8073153a3084b1e8cf6854b137438186dd0d4659243b386430f261cac15284bb10ba126437f80e10a6e346c32f87951a511bfe36e83f507d60bd44158be505a61bfa152c7030dba0fd41f582a501c20bd441582651bf90a9635183f507c60b1468784bf054a2eb23c9c4dd0e061b7435196491c461cac357c4bb191914de00482290a6e010c11e82970b62118c11485a90f5a16ec1fb873b0c86137425d86af11ba4eac9158d2d0f121264b27476789ba1c0c3518e6f097638cc73786dd2c9216a42db872b09323a9c3b3865f1d7214d428a8c7c8ecf592436e83eb04521d146908e0d26d20b445f242258cca19d433b867b1d163a3c70086950e6608943e7474198421a2443b46e985960b444158cce8ac74d5422b96368a6f39ecb1944dd801239fc6e18e9509ba002473f8dc31d2a118c3d685bb07ee16c42d482290cbe1cec6108aea8a371eb43d495ca89bb3a7c3bf87951d46154474840098012137474a851b0f1e3a7a28dce2b04fa09ec67084571c99137600486551c5613747f396310a6e308472682792cad137600496490caa13743a08e9b1c56156c68b814f1a8a3a7c28d87931afe1df4751451b80123a7cb24865509ba1d0474d8e2b0dd20fd41f585a90b6e381417882d104c239345638d6b0a7a146c5fa44dd8caa002437487ad07ea1eac1f585a90b6e08a474c85631d3619b434a88830c7e19dc33d8ea31c0a1d9c68b8e2b05e20b44131826119c239340708457158e351474f8d6b0a7a139c26e4767844a192422d8e1310de4f8c3e787672c21220e00b87fd00123a642b18e9b0d2a19b4374864908b60fd41f185a90f5216dc16288831c9a2b1caa68d6b0a7a3a7c28d80c91466240cb2648839c56007c1fa83eb04f209846708e0501c20bd46a7456380123a6432a87ad07ea1eac1f183eb045219d431f80170ffa38ac16285631c9a113c22289f68ac7002437485a90f5216dc563954d1ad614f474f851b0f6228ca004c6e92c921eb43d582290012158c32a86750c7e005c3fe874107ea0f8c162888309762852441ce3711060d54708826301c233b2441cc8b1a991d063d687a90e4e1b422b1c6e90ac612ec25e87411d66156c68f474180121ba42b184bd0f5a1eac4418c770ab6196c3a08cfb0a9e322e2718a2698ef1ba42b184bb1c6e595413d82651caa38449aa8457018e1dfc76145638012592423f87a90ac6399c63b8eb311ca38cc1aa871d1c1a322c13084a91ca6115cb284c77ac92158c733800908fe0fd41f188e51106027416284a900864d8c11e48e58f5a0fd41f586f10dee1a04177488386aa1d044418df704fa0384667488384d609940708cd28e8334241328d048ac71cc4b24865b0012158c472874104d659023a0c8e5110609943a08ce891cb38343c7879d1c2e30846fc474184ca09847298457158a3ae443b8d6f0e823af2441ce331bee334c134878f1c3e115c71f46ff9a9234ec1328d368ac71eac50a891a80131ba4b2487ad0f5208a44418c770dfa2394760855b0cb61b6469382971c7612f400484e31aa6158c6788cfd1d6e09ec1328e571c2a115c9aa86fe99fb1eac50a868f0d81158e23f87ab0b6216dc13e827904c63adc72b8e15278a19ec6bf85631b2e1b0476585491409239663b88830dd2239467880350dfa58943048dc691cb1ba425d86a318ee220cb24872b0dfa1eb41fa87ab07c608a432a90e91a82138c4728d5298ef220c37496491cce3b0425d8e3b0e3a3232472c0e10589220e374964909c2388472388e51cce3acc3848c772c921ba423f8e2109c2391c4728e671d661c2425484bd1a4633f431083f507d6220c035825301c20bd267ec6e9097a59247338d230b5216dc71b827b1caa2b14aa6853d19fa3b0c28d8c949ccf1eb43d495829c8f5924374872f1c4313843d687ab04521954b2c865509c21eb43d4867b0d1e1b44472888387ea0fac178888291cb12ec3818c769107384471b871105a22fb2374d6490f5a1eac3d482291cce391c73786550dd239cc36887271cee138451388708dd3391c7378e670f5a1ba437e87031c4239da374ce672cb639dc270965b1cee19b43748e471cde195473396490f5a1eac1148d411cfa12fc4728d0f1106121402d945aacb71ba43518e471cde19543d683f50f560f8c11486750c7e005c11e82c506aa37f4711826328b7038466c4e7d9c8e39bc32a82291c4639f433286750cf639dc6fe869528b539f63d687ab2cb1350663b89fb10e31a3c31f46e99c8e39bc32a8e6704523504271887110fe1ba4711487180c21eac24284830cca19c42a087711cf9) (ReplayFast.packedGroup 6 0x146e26e82251cba1374b138225844a0fdc00486610b5216dc22b855c844b16c4004866107ee125424f85b72c560894342855911b213743448fe50f5a11843d5854f0a5258ec29b851b194e181471d8eab04f6395c22b8ac51d9214646ba460580120fdc24a849f2c56089434284dd0a6e138474087891d1d146e2d885b70ab2146c13d860509c213947248e811d1e350c2a38d8906ee06c446046059d163b2c2a18eaa8a6f137400486611fca08943d684610f56153cb1d88d90d1214a4650451b9c4e390c2a18e2e844b00247f2866107ee127c24a84dd0d122364112963b0a52146c7138df71c7638bc13484e11c3e325422b8ac51c7e14646b0451b8012236426e86891fca0894294963b0cc20fdc24a849f04ca190c7008e091c2a115c56284e11c2e1ba46ae422580120fdc24f84dd044a38bc1328e08844b002433084dd044a14dc3028fe7158a594a112c5b1001219841fb8495093e16dcb15867d0ab23f9426e822511b21eac3d4875d0a3514de004866109ba1eac3d485190eba14da321c26504f637e2302cd6104ca357229bce3f04ca385a28dc7951d8638fc3638723194e099470d8e0089bb0fdc11280092c5628ec33088d908c216c41f585a90b6e1bfc250849f1d663a14753855b1a3e137422b8ac51efe3ae429c8d6f1fca1464363851b0a6e19f475e85590a86591c59645379c1a38cc1fa83eb05e23adc38882d117e5146e7538e850f5a1eac2d885b70a9e1a1475b8ebd0ab213842a18c9089bb0fdc00484a11c66127c753962b1ca6098470686850f1a3af21fbc00909ba146c1fb9645001258ac742867b1c4e098c70043f78a3613741fb827d1c4d0fde0048a3b0a3608a433087450d120fda26ec0092c56137433d8cd7001219845628a3b0686146c3d684610f5613742a7962b0d0a19ec302853727d118161128eb31d6e35bc6e0855b03221fbc68f453784fa146e112897719d91376004962b09ba146c66996390e2233a433a8cf08a37137429b87230e22191c004851b2c5514de26e80092c5628ec29b83f71c6514de33a870d1c75137611280092c56137429b86051c6e38cc2ad86751a1238ec3f78e71158e35840cc849d1c5d1816004962b09ba14dc302851b8cea146a302c2250012098c7068e111c2a156c13c8d051bf21fbc5638d5d03321274704453787ea0fac6698ccf19d219d41788cf109c20b443478bec89bb49d4344800907ee28ea112c2250c8613746748cd30c0a190c11284dd19d2002446c86a307ea0f8c162962b0d0a33dc66b954d2c79137600484dd11b21a8c1fa83e3058a190c070873111c9137600488d90d460fd41f182c50c8614dc395800911b216c405c8fe50ec2137237fc49500111ba628c8c948c870024112962b0cca1a246e186750cf6190c2508cdd19a633c4667869509c20b44a3493f4844b1a8c11280092c56158e3478730844b089403e80092c56158cb228643095616c42db86750cee19ec2ac86470dd2098c7178e271c8613842a18c9a8dd316c42db85591c0238242708e1b1935191e71d82631c29190e38e87031c6619d471d4563844a16c42d4860f0e2a13722aecac50a7108962ae80092c5628ec24e82250d020fda2aec0092c560894340849d2c850fde03e83f507ee0fac66b827d1cf115462d885a90c2514de38a87031d6d13763d482a5998a09ae3e087d2844b0024248849d00fa1a8cb15866511b20fd41f182c50e56089438e827d04c638343428cd72a9a3a1475c8eb71d7a116c02d864709c21a54399848514365192112c009093a1a8c39588d907ea0f8c162849100fa58ac3328a3b07ee0fac7138e3b1c66116c02d84e10d2a1c0c32184851436335c73c887d2a9a1a14b1a876c801308a4004826b0e8a190403c8687044a370c152807d09ba14dc7378035097611bc43c87e7272a12b42a98d9100ae02040c28dc08a6f08a4004826b0e8a197c6e182a500fa09f471f877f095a1544721426b854a00246e1964304d609f46fb451b84c63832112c2250012370c15282291c6638dc135865b0e8a37da112c0091b86118c15296490f5608a413e82631d663834733851b0d0e1b02004c2a500fa12a415280091cc600d426e9649045219542ae8e890c9212ec237887311b6089414b85370dd23a2a29bc7030ef108960048e6309ba157474484bb054a00d4324846f10de195422c87ad0f5608a48ab87fd002e18fc33d82251c023a3413383431c910a9626e964900121eb41fa87ab07c608a415286551b86398c66e90e90a6e157474482c509761ba47458d4101c2158a374c7ad0f5619d450a863e8abb00246e18e630caa1374b2487ad0f5608a42ad8e671a2612f450a88708a6f00241528dc31c4e1374b2486fd0e3a399c74442a580120a9466e80091d0a389c2ae85368ac713946a1455d80123a14713855d04f639222aec0090ac514de1328e00854b08a415285370aba33b432d874524e918161328cce8abb126423196490f5608a4b25855d0f2a1e247618ecd1cce146c34186c08abb118c3d685bb07ee16c42d482291d523ab432d877f0e763aba29bc2a508c61374b2487ad07ea1eac1f585a90b6e08a47598e6f19d2156c32d8d1f0e8a18fc71984bd1c1a19fc75b82f105a21264244808b04c23a9c5f18a8d1ca615ac610853517c10a9623184dd2c921eb43d585a90b6e)) (q (ReplayFast.packedGroup 6 0x1c044cf477b85464aa2374c64302f624c2321c6430c0b119c00b817b149a181401280bd1422005c01280bd12c628544d58a4f013e3f5236cc64910b918160bd8a5b1499119e0bd8a4d0c0a119c22386350c4e005c012864309461cb436c8be115c5190e223872e88cf005c0128467082a2f8405e80e9003e00949808453086a037a233c6350c4e1b642308463094e1294874817b149a111c32186e908ce13b44c6877b09c24a84151921c8ef74ad415192368dd3111c3178463003e4c749599303246a13844c8823304b226f43f5927688cf28844fd86ab13210fae1fa8c7682f7185400f802502f6176c1f594032be6037c3bd87ce87d705ec2ed8627088e176431a86d90e5a1f3a0bdc61508ce1db400f802502f64cdc25186e882f7111c30985f90f2e2774233876d003e18bc31c877102f618541f580250b1a4cdc06f877b124a21c438f8707263521c6989870d264d1e5e1c4846682f7184c2fc84670eda05ec1c4c431271105ee31786390ee2277499b8029003e05ec31793a1004a037c223846321c246d48e79003071245da233c6150b1a1f3c30a84670ef513962238463235a3ff427291b288cf184c2fc84470f9e0cb41f586350c4e00a400f801708ca118401280bf01be500c980872d0db20fec20784d7026a119c04e892d0f2e258c51b85cf03ba20249998983148208240fa4797925a1e5c4a6810b11b51e5e6458a368ef7111c07584a30e5d18f605c84d687d718f49bc944b0c6a189c36a85270f2e07243178639271e0fac21893510bf21dec4ee80c68c7b111c31a862717c2512c50086d90e59137607995db2bd1111e31a862f0c7a25bc22387af13a5111e438888312f2293431e85dd0c2a3afc31384630c7211849d1876d12061084a5b85f9265e079c3dc87272452235425480e1000a27dc00f802902e613742238449130644240f69024910725e452686150b1218f4a7995ad2a0a274a31ec63d1d7e220c3f789d290e321c44f849d390e227da39dc58d0c2918f64bc8a4d11063afc39d86c708c211942ec84d70c5e18d437d9301081e005c31382410c2617e4393863d08c618e4aeb80e1000a274c11989aa88cf189c31c875f08cd26961f184529107220c31a862f19b2269266ec26f04b209c479b4c8b820e24b24d2c9a50c6a189c00b8025017a1b6475f8979149a185464580ec99b3500c37d49a5910618d4317841526021bea441c9f719b225e45268615134a220a66cc979149a18d431792470df5220e4bc8a4d1d7e21c49d1876d1105335e8ea91e904c63c6a648d24904be4a2a645c4a30e6131f625e8fde8dd3037c075464388c611842b284a70dd2190c2bc891894b72f8448b4a4f8aca15e4374892c941f103ca02497992f22812460c575118128163e589f692f318d431786fb266e245a4b7c54f0df5245e3e08a5a8e8303643a048e5897a12ec7cf47458052007c0b9896f11ca245c3a28a04924b25644bc8209124926962c687d28f2f1e5c52789a50d52283a498ca4d0f8e1f0452748f1aa0a14bca7647d38fa623c44984c7ba342577c8dc49dd93ba1dac5204c7780120b02436c40910d91136209844c98571f1c5264c218b920fda5fac14721a92fb691881072449233e2768cf50c162224467453d813a33d21fbc2170a7909a61fb826897cb04c49e74be38d8652da44ac10b2c2914f630588950fe104c6098860a88cf118423385df0a792f86a8286270c7253b49c4845508624d0c46a86e907852eb621883c294d300245344b2d8b9e2bae3a6934c953b107c36287b69467107c9c94a1d84660c148f447ef8bca1fba50dd55528ae1482500c46508c2179c05b84d692ef13bca57496b8bc2251e36294dc92831b1468c493b8daa52da0f4c42103d1110e1da84429227179ca75490b861e0e543b58c2a920f47e48f282631e51240e3d481c90bd24d42478c7d312d6085448548e59402041c48b48dd9ca2583246dc413081e24ea460c217020e5812374c46308c21ba2441c9631356260c50a83af10ef0c142148b6890e31f0c52d47ef88ca1184a7e47d38fa6244c10489408fa7083c10589068edb176c3d4846508ce1db23e7c7cf14b51db60e5876c8f9f1efc52a47978f2e282c355899e8f2f1a94353898c8f270f9c9c4477f886a405a3bcc3e7057d1db62fd85be8ecf10eca8b4745828e41123a0c43b26711cee2ec95268e67041c83446ff8516104416046e98116129a342c80d1152147a323c4bf234d190e27685790116245a302c60513f613cc50e460589da13c4505403f807e361a2dbc37111e116c634b869b05e91576310862b0da915660d88e348a9f104c98045378c92384a294c52921a6151c8da45298a8a150c87043f784e20fda28dc0b911b1137626e918304ea45e226ec27104da46521fbc26904ea4a1a134d2db04da4aa2112c5db2c4501460288009128e54e2004c269044a3a44004962b1476137472683431d3e1e543c083f689bb1e343d083f79d4619dc74a426987ee08941348e9487ef1274004426984d2089472687972c5e0022134c00907ee58ac134868514760d0cb1f874107ef0024b1582690cf6089474a4269844a0024134849d1d2909a6134822500123a8c51d83430efe3a7a134c0092c5619dc1128e2b1c0a099474a422580120fdc24f84dd001258ac112851b0d0a190c6fb82691c3d) (ReplayFast.packedGroup 6 0x1d7c1158015004e08a409a8d17129633a411989b723f1252e11482331a32041408581951a12253c4a5858724713466115822920ee41d413290809a2f08a41199502921f270c10b890e9a2b103c4e74d138412085c6828c410e9225ea4dbd24104ca47924b8c40f12e126b666b89879e82097492449718c6218a4115822d0c7608a49f0875f0d2626dc687898712e245748a7872705f20bc44d64971930e08a411593e1002a08b40138d1304b20a8417c91711f2226b439389709a2708a411593e122ca09747808791094646024dbc22904564f843188629045a18ec3af86931a1e1d24676823322ba453c39382f905e226da687c22b045245d48c4825922c134263a4895a9a0b270c3a48a428e6710d468245758aea1cca682c41526b1068613782591e7905e60bc8195033e068476d417982f23d6c0c98ee082f305e40c890a899fb33f468281850322414a682ccfd1dc205fc7794cfd832a067c0c48ed299f706740c2912099ef17649df4cf392b61a9c4994a278bea051c5134cf183921ea42109358938f272c35389c699db261c3a489a099d3243c3a4892699cb261c4868105126533862f885f7193d248e49186a7124d33664e5874d145d33563a389be8eef0c3c3bb4cd389de4f22096c75b0259334633c8faa999f0bd448d82ee99230b9466a4c8b886a4e22469c14b072a1dac21688d294bb15a452e4c778f4a173442f4c418bf627da50aca15101130ae21d80d903fd2f86328938296db4d0c22a4b518826177487c8a5b265d25e699c8e8712f1296eb0b8a05198d2956a8489c11411293e2b385010c16489c2904a4dab2e33d2272c28b09c92906145939b09cb0bbc9ab84e5057d28de2bb83b12c35289e1078429144336340fb4a1b88361ee250ad333279d28462e7810f1435282e0a38cd0938322a440c435d86ee359215cc2b305720fe21acc35d06b2496a1add11906b643ea4cbc99704662702502c091008e005a500d33913f70f6c0f348ef8bb617ec210932f21f254b447782030122005a399c2170e6527de2ec861282bf05540af862693e317c469e860a93db012c6b8847d0cba1ef204ac699012a12da00bc017201911e600b847893cb005c75249dd802e49424e9c0171bcd26f600b8d9c9357005cad2499f802e31024c8c0171b7505a600b8168931b005c6ef47f5802e1fd206dc01701b5260e00b8d98819b005c0664979802e2d424b8c01713d9023600b808c9237005c48d46c1802e1b02376c0170dd925be00b952a8257005c0954963802e548a4acc0172a25253600b95329277005ca90411f802e047a498c017292524b600b8d148673005c19c4925802e4fe248cc017279904fe00b813e8c7f005c31f402b802e00aa480d33f27b12356021823e8fdf23c430a47d38cf638923e7c00904e209946e8476d8f561ea432e8b6c8e8b09c412c8e0c89af00241fa85bb07c616a43d484d72a911c0612c826f199d18e60048df71bae09746694635993a2fec36f8cba81f303e49a983db265d075e08381d68c5f005c21b828b062a4d1c06e81cf07e6552c01595b92acd189e00b80ab2b7d186e00b80af120116ce2d990d11e06060483045b3a0963b6c0bf8eec8a63005c30d802b014e04d2272c0170cb6246a232c017011a017a231c013284511863e58c52888f57540128f0d04c645ba012c27d04ca3bfa00bc0250e76005a0bdc0d92a3500a6454888a803f10ec9224017888e007c012861509461cbc492817b003e009430a84a3088e160c2c3862f08ca18e4230876d0ee2289c298862709ca16cc4298017238e1e0c8e740178052005c09b8a2708c611844b1874509c212f48cf4627a36e1e0c8de45b3888e118c7cd8fa109c23e62298c6350c4e512c500893a82f7009431a86270e021f4a012c17b00490e1644e858e803f05ec00f8025940a293200fc62f0c7218542c189250ee200a400f876d02e6118c22385870f9e00941c2950529da2efc1a480eb01be14c44ee94290dd21fbc26e85b325b23dc4133926c8b671384979928104ce3e2a1c2c5db0c2616cc31786390c2a160c3b88029003e1db40b987a908c611842548587002e04dc3e983850f7256b446a89dd070e0c54560834a91ab111c23191b5239e3c548de919d20e613840cb8918870b18bc31c87710c4e005c1ee83db276a0e144ee8f1522c609cc8ce47d382f624b43e947ef82f624c44f247cf82f60f1c3e788d5149a249400b802527461fbc9a18ae2926324641078970925b1db4492c17b13a523560bd8a048f9f18bc313846308c21a4c2544701a896280436a94b70f9d119e05f88d482f7119c0bd87011499245e2a4917c8fd710c43f54903876a4ee246dc43326d1235e816925b05ae4b1246ad5b71d05220e05a82be90e310c4a52446782f6293448b8467088e1b14396485d881248c23f5c3b50dd51e5e3cb91f5240e09e479247978f2e3d7c137928c8f2f58241368f4c8ef7235c3bd826d04e20964930477b9922096c9c847018f8e2952374cf150c87462c302c26322ed119e302846714a91396070844709ca138427190008c0b05ec615446788ce05ec52695fb122d119e313801708ce181411e80f28c0b181431a86270c861b542338447002e009437494b7017a1c0498a930d1fb21c1c505899f013e2562380c64308ce1814380871314a91c06223930f0ef6))) (q (q (ReplayFast.packedGroup 6 0x126c8da806304ae400c271848310fa4df423885610a2647441a283c70a9e04e212bc60523560d54070918b239e3e8c38884e104ad332e3ca8ac716fb1ba48b1479596fa1e5478a4b7d9b9620848b187a1a33a09b48c546058c0a47243d084a11e2927f61a283c28c0b181446fd16304e2462a302c60511be1e8478a849f0c891e86302869523921ba48b18ac70f2b467413c918a8dd309bc8c546ada9122fa2333c66722c51a5613e918a8c8b1e548e14605a3161a5424f860523921a548e186ad22c6191422b86e88c8b19148e446e98f2a474234ac6951e291b961aa91ce8d5b181413891c88d2b181413e91c88c8b1e848e146058c8a46f4302900300c2462c83984e308fe372c250849d1e2a470c0188263033245dc04087e127c6120c2948075278a27f48ce826d22c51816302806700e21ba2302d18b0d2a458c2508f151b9627f43024695a31612841378f148ccf09648c54645892646d2003c4bb0d2a1c24333864508b21384372961d27ba2b0c235887d000e00ec8b186ad20e6237e7f391d08dcb138434a886f11be1b923d0c7a123392d862e7810f0a412cb621095d893f708040ff85a313f52b061a186e694bb004c007817694a30ddc1b680fe9487073449883f2948328ec26c426984d203ca51ec43705160bbc12587a9083e28f449881cd2ac928f620f87a9086e0a2c1f993bb148128be59194348573002415c412d8b0204b23ddc42d0f75075e2e781d69457043c5964a2385fa364a4fec00916f927960048ac091df33c447749db842a4b1a481c4311205273e0d78d3293971794afb42358c9a08d24e3c651282903361f380cc904300244104095899a025246ac65511a90fae1f183ea938700246e849bf8012332a4dcc0091bd126960048dd693431024ab6432388060c8a4cbc65529e1264e20a94ce92ff10644f24971874236924adc0091d250fd6b1590088677002419d40cd87ea033249ec31d0e7924be20f8970922302e46ff49058f52561a441c41d1105119e2338e8320020b447fb47fb92221fec497820f12092446488893c926b08ac114873399ae09641378f2e805f256c5288935149200bc4f9873312fd00be01785db2956264a017c5db07c200bc9bf49938c7618c43b8957d126a07ac3d4801d004627cc5118a3d082a4cdc9ac80df137210c436f80c513b61dac821498b8d4652da4bdc38f061e564a4b8c6c52b99250620f894092b71f1c528494f8842253ca824955868a0f024a7c6290c7653cc5b042c788360b1a4a5c3af2b8124e621b838a8e67072c3d48732926b1f2452849098802174c0ec490189c624023fdc21504162422117c22f04521fea499c5fb0405249e3e18a5692470964138927a921f160c30a490d8be24f42483c2fb08951eee0a58a5c8ee710045b4844b10d6202c9638a2b1bda27f21b0c2fb16d10d6e0a282a286b315c451342a38aee586a0f4c5e903d104563dd82a3022a10cc21884350c620074013863b0ee6269c4bf89b905f20d64a4f817086b308ac1ac83bb125209140a290fa86b3241c1ac835b22110d661b083592491241e949835922311eee08a843113b5162639391f6854704542198431139e269c4ed89b9045608a417c82450466474a0f8c5890c2904d637d872c822b269400a822d003a08bc0118115082a33c41fc807b00be1a8c3dd80bc822b18a431d890d120e11544d381f1081e104c499875f026a0a8c49184a10946045430a8d0f121e08a41198d19210e48e49ed921892471a8c11587311246345c4e3810519e62552151c13519d2247c3d882a2822b12842518114854708a44e5895b124e04142eb82a304120cb44bd49338116241a0f8c455120e24343518015045a0074117802307f216ac0e485bd00be02f426a8939011618a431d875f03921a8c2de801d00be16ac00a8023017a135449981c9026a33a411582290942127c49a8dcf03e206546af49398c520054013863b045e08a41dd8473026e399209ac015004e06d409a49278452272c4ad8a43020a085c1514907921a114c22a8413081e241c49c892719da1ec44a589cb0e9a162c51749278f62272c4ad8105124d24e600a802719da24e409a81b9129708ac11487b113961e441198f2123e124e611582290f62272c119907720ea098c76b42a3a0be0a8c82d4933804e072400a8135045238f46bb8def0546339248fccd90e923352486c07b26b2247c2078629045618ec114890d0ebe24cc4e581a10e8e26fc3e0858b0c2a270a499c9070e92295a483c6290c761d7c11582290343241c0d0925904ba3d42486c413081e18a431d875f121a24e44998d09129524364a78971081e18a431d875f082608ac00a8229004618542c385831a2a24344838ce91a262b8a486c99704662684486898b1325253e4a7897093370364177494f8c7618a4207875f0826266c207894f1a2a34144a5c22b0452252a682cce9042e34224a7c22b0452270c682894b8466241a48fc07b26b225c4209840f0c520054013863b0452252c3af84a30116185409a8d151336346448f8d05129e041468dc233210d346668c82170f82256a68cc7c1124d243e48789389337266c499494b80f64d64207841312e234544a58d189337266c10b890c9a332684314822b002a009c31d875f0e92022c09a8ce51a2f424485082652181252e04586290c76) (ReplayFast.packedGroup 6 0x23ee3a68a1091e71dd432147a18f4222cc2a548d591aa24ec2fd87611469235646a85650c29235647d87471262173c49d88d508b2117c28e890f11e523ee46a893b19162962479c8a911f617ec0e188f313ee57cc4a285f3144925165018cdb133124ee46f89809263235446f8930925f222426448d591be25a449788df12d217ec46a941913dd235646f89690bf61d844f385cf0386278c30a85650b0623542f989e8926b161c30a4931930218dc4b0492f8c8a24fa494d32d0221249e2fa81c508be11742b58c77124d04ce51681331391249e459887c8c1f17743074919811606fa46fc6150b1a237c49548f38b9a235246fc5830aca237c4538a3f0bea21f445c881f2bc623cc48c845913ea089439f8523279604049788960923f277ca77893e9233161c51a48f38b06161c46f8a3f0aca17d443e88b9103e578c4798a35038a117c22e8c770b96173c4f78a0d26f22572479c5f510fa22e440f95e3114e071422c845f0f421e941e88a3113de282428f820902024bc44ae48e58e8e173428e48df8b06237c2fb85f5142d237e459856510fa28fa46ac45908be11743d2874711874c242d0487d88be116c0a3854a8b27103c9f845238a46164c29248219a621f2c69887c118e91ffe158833a81b7036c103475baa4a1d6c6c747fb862a41041a947f585160f7418d82c126ae012401547778a0a39043bb47a188ba117c42f46b78d6e00ba3cac39b07420e5454b47738bb61ef2294c61b293a026a13dc27b0a511d7e08b861a8ddb17ec374c169040503e60e480f90b7d1b96131826f23cd151e2a3854322391b669ea94ef0aba52da360d11d2252150c890469583660dec1e14015802a28f2333c0151485191e00a8a0482bf00540af463f802a296a31dc01512f118de00a8b508c5f0054317461b802a186a313c0150c4d005e00a801688f3005423c4631802a25fa314c01513b911c600a89aa867300544cf42c7802a26420b4c01502d1095e00a898c84ab00543fa40db802a036a117c0150d8108b600a86ec845700544b7412b802a04aa114c01512c507c600a8958837700544a6414f802a24ea08fc015023d04fe00a8930822b005419c4111802a2462078c015027d00be00a863e805700540154027857208f2011d42d0f7100762d18202802b00540178026802b009c49780150c2a044200ac027125e04540a784a3045608a43bd81bb078a08b41e3841b0e6203c439786370c6200543d4801d004626f421b86fa829f009c497822f03e20ebc0a741f1804e24bc0f889a71252005401387a9125e04540f883c7083608b400e822b0452251401189bd08460f1469a889d071a08bc37e830526861fec3b9895e845f04544f941f1804e07c4013892f022107c6497801500460b1c4a78ae28223045423840278c5208ac31d822904aa009c22a83bb04ae1d7c32381a103e2247a013c25704aa045408880b504aa045420886670c2a114c21883c30b0e18a400a80270c7608ba333c45504a91936130826d1e2d191e0dd861484af095c52b46458bf653e2117c137045d0b1e2ed86290c76506430a86c31bda16bc3da82c709a9190e3b580068c0b17eca0c4111845a08a408881148ac348f42b0927904ba3e122b0c27704be3ce229bc233066114c620c89b288e311c44f9452991ca3e5a238c7cb14910df61d195c08567027c6e28cee84f731ec472864684af1f045244255924e27ca117c75d045d06d618787e8835b10ec482414f845608a466b8935130d032639786970e6101ae11b89d2806f19e4005c0772729001e00580071e29002e00586952391001e00591c911be001c063803722ee01ac06491cf001647246e58dcd0ab6196c02190e723163e8c11f8a6912a60acc13d8687233a46d44ad85b7029e35941739002806f002c01b91c88193462c00591c91b96373413e826504e209ec78a917722c64674021895304a9001e00591c90c0a46ac8c5827d04ca09c413d8f1522ee458c8ce80071f4623cc36c86e52005001e22b91d1001647246e58dcd056e09548e78007236a12643224007a37a002c8e48605000e46aa050c31b29c500de132918a801700dc8bb8667035a3c541be81ad1e2a126c8da88d5064243a414b803722ee18148d591bd036a2b1c22b907323a200ec064886f10e621d49f187ed270a5844a17900301c23e8c25e80a1001615c43ff41b58f3e46720d6c0370c8501763f38080806f017478a8dcb237a00dc8ce827322c606b4038853f13c906b602e80ea806f017478a93c521c2015c30291ab036a06b4839803b01021f8c9be80c923a2539401b8fa32a9a2df201bc605235612f401b853708da458c0638513068633ac36286da836b017478a81ad20e6065c0c0919d278a438202ec05d01d201747d18dcb1042458c1aa918b239e46f4150860523561c445cc825680bb038480181b500ba095e24d91b480bb438402e86052356372c41091630c9a19ec7128357035a41cc23f825706fb128c8e142578a52230a0dacdcb1042458c9e287a0835b19ec11586051b9637340da854119963c54251806b1c4a010424d91c31a9e10dc29480f5035a338c1be802b06724ce414885ad0b4616bc1fc809b03be14c490093d6836b1e545639163036a353c03586e91e2906d68de860523561e5456391630c9a00f49e290e119963c5425181b52386)) (q (ReplayFast.packedGroup 6 0x218422c845b127d07962fe877f086a4dc4a768647040500a60f2892b042200a44c041e5a9da04049b8845917be2fac4c08a35038a17c43b493790ebe013c0b081ed1b0904ce053822a803b007451f4029a6f200a450941278f821f62014c8d51496116422f85fd086a1dfc31d82031d0e289405f8a3502ca186c27680292c3e168444940bb8a1e059408e94808053116c22e85ef09d100764b080bb0266235400e8beb296a4e740f2812707ba0f6c05780a700520f341ea8a0d0b8a29121eac8d50b8e174450343cd813a235422c845f08ba0f345228a0712ea26743d281c50bea1aac430888709910f3604e845f08ba17b449381c510fa1e943e28861110e1f32014cddd12a6095c0ff401d826602ec014801d079a1f6451a94ed0202116422f851f115622249b8809d08b228944478a12879b23544a88a290b96281a00ec8d5003a17042c8859718fe4d042f38a44803b296400e81170246040422c845f08ba28d428f88ab115e22243ef841d013a02d41e6896d11be25921e6c0b5014e027446a895304ae52141e687cd07aa281a20ec125022e048c08088d50f8225d44e28957065e1d3c4eb81af12f6502c4f5432f92a627ea00ec8d5065e28a45188973003a587c3e289e6803b02bc053801d07990cbe46a832f148a281c4ba841d015e029c1ea801d13d5107646a845908be53540f089c5083a1d3c4ce851d27ce336a1eac8d508b2117404e80af014e02d412b899d18561aac4da84c910ce53fa197c32f10fa0f363e289f4865f116422e961f013a02bc05380b5003a25f44b2896d0d56132444588a911c9007612b801c805304cc05d845908be116c0e285f50f42201c4a88931125a24544588a0d0052587c04e832f0a9622cc432888f143d0cbe0a594df13b100a622c845f08ba0404092851f0ed2273445588af079a0f5444487df11861d3401484c3054e0cba458c80712a2116422f937129da013c080875f0a3e22c44524915926202ec099880712a21e840be845908ba28c448a937129da013c04e875f1162221c4a148b18bea071422f845b08ba22c443081ed0a9524b63d0892d14624f544ca492d900e25443d085f5038a116422f845b125a4dc4a76804f02021d7c28f876903da5644452492d88b2117c4d1892d016a537c071961f13b202fc08095af1382147a498c0bb0266201c49889518b8617144ff4931826602ec40387a10bea24c444388a51196254450689ef0426230c305495188b2117c22e937129da0274080851f13fe250e4c584c89263201c3d085f5038a116422f845b08ba22c4430854b128624c44ef8a0d0426013c6d6494388b2116c9b889429263116422d893129da250e4a189ee92630274080875f03da013c46180291461230e2768a1e83db116422d81ec900f1e842fa81c511aa116422f845b08ba29145148a0726e253b402785cb0ebe040428f88a5116221842a581ed9b5a39840f680731a7d1e862fa81c511aa116422f845d0f4a1e849a094d51646170404e8861110e527c3e687c5133a237c50347cd88b211744c488df13bd1e863d787a50bea071422f845d0bce31fc46188610f4222940a588e5082618644ea45e791aa28a43e689c4817704cc46a85e7151e4de405b934126e2244c05d8117126225444ba8a45100e28a44e281c50f9925464a88927924e2962498c1e707b6254c0ff8a0102b224c412b495381aa254a4abd51b089a254e068802a92a317b4080845908b607144618a3113de1da44a1c213127f36b46d984911b79230e0e287c51185249e3e289689187279c3e689ba900f23542f98a188f9b1e9422c845f08ba17343a788c28ed3116422f845d0b861da2099c133125514ce22684390bc607fc99c81630b5e186c2948950889b0354a8a413392c204cc3ec844d09e31f2c4fa444d828e13c2099c7d9089a258409984f1ab122602222c7c114b104ce27887d912c224fc22c892729da04cca8289e711e214cc8d1413388b6117c2f6854b1172201ca768101034a54b4a82842108b21f341d2844502662f8c9fe917a924f1f2c2f6845908b627bc3d285c7124e1e8249fc21b13e9237e35584c8889b116c22f85ed0a9622e4403881f038a237c10881f707a21e842e085c50b8e113449f894312ba57ec3e38956889b08440fb84230899247e3e38a52889b084448f9487020206941c6844c92a3047ca1049318b5e14a231dc413086a18ea027c4210bd227b40f4804f124211f432c8b2c924f36e46d784911b51007621a801d290d168645394b089e316844c084f111aa2584525821b2b1227d2278c5a112c2235427889270f82292a493c97d11aa2914ac4887d8f9627ba1b4c24506d113c622c845f0bd210843ec85ed0b8624c445588a71112233430594b70d4621f45098be314a613c4512487d88b21174acb84c88fb3235452545a191aa117c22e81c511be17d40a3887d124e22cc45c87d9114e207c4a981f707a216842e185cb12a227ac9bc8a0692a7235422c821112a22914a7681012a0a1cfc291402988b2117c22e8028923f247c4f744c58bf253e2014c5cb098a00a428f494f8bb252aa472c45908be23924a6c5f9283124564ff8beb12291e8622f845b0f4125162ec93fa9277082c3dd47698ed2147a46fc5f510fa2014af148d591be2352498d4b1265d235646a87c314b1237e46f86051301) (q (ReplayFast.packedGroup 6 0x20343bb830f020a155c426832b0f02069251aca03146a03e251ec7c1169528d644795f3141928c60b6888e945b17c450b8a05144b54fc9e84a1f8be22892501c99501f2280c50f4a29a71e02d41f384551c3a587a512d3cf27a21f0461c4a1f885e285c0a287c10af227c450cc4ed1945285e3e08c4a940710c4907938f132a28145018a069427308427689e8941b1f045e24a078f82309a502c7c11681280e282880926664f3c4f44a0185f24cf24ffd38f13f710c44fac3c308a9269e1618237134d27ce39f960093df15e453f49eb8af22a4a4f4c7c11945279e780905f0302433a4f2d5eb01c5278e35286a91695277e59593cf15e12776347872e93b32b2454993cf14fd25ce5ca93cf19410c76007831c8eb7106c3ad40278cb6009a2e1c5ed0b85157e2af8e0a83371c744b9417982f2066a1e6c4050799164e21885928ddb10e4376491f883e247a2e1c5c3149d275e2b795fe8c5f105c31749d5816203b24e8c42708522d4a4aec4bb215503e63e580f918a5229e20d814f0f7103e607c812f89da316a07cc7cb17ba1f2c09780f918a617142f8895d114e182a460ccef175103e607c8b70914f232c99993cf18b50b36166853a86c3109c5378abf06c22a1a1fbc5c5114d03e63e581e101f20fdc23048a7813e23021fbc3f717b914963e38bd887ef257c5908ab7025e05b42bc85c518b617bc30583f7119a202c4538cef185e30445d483a12ba21b1454e8c650e7e041c0eb852509820f144dd824524c522ae0838c0a865f106c0a787b6826708ac101412f8f9604ca05dc5fd017604bc05780a712a608ac100412f8bfa02ec097832f0456254c4554133826607863008820825f106409781e082672adc108821716e22c8407cc5fd0f5252dc2f493712a5a025407c8132939b1f1c62849c997861a945e248aba6720f9c4558a0083d30b1c0f4404d8482013402481e8845f0a2c11749c5ab4252622afc82b245a0ddc2af49c1924e03ca1f5c28b049a0fac2db49bb84a251c433d8728936b1f1c3e08cc4935711dc25449a98d8a2a74aa68810934f10443628a9d058a0b0c1f38ac1089d268e3e38ad8933f1f1c5ca4927abe2249a4ced3d117a526663e08c8e932b1f0456d4991a6c219f4a1846178822185a4c6d007204e097c80d4927a49e097c95446178c2e0afa2f1c4310bc5171e2e385c5191d11969bf87b70bc2547a117c24b045e11941fc431d8026249a117c31d049a08ba4c4c74d1709261e13190cc93031724460497f8b4650ca492c3ed01fe2492286c4ab094e194c9f241678a1a25fa050c167014125fe3b7893c92d3042c52f4939aac20b1235dc9392b9209e44b443eb8f561aec1f5497d85161044a1b93748337507c76a8f0303363c2a47cc62111f125e6a03897592e64c34385931492e71c1438b930e917b073445e496fa4460b0a4b6c72f01921bea4b4c2611e65259685c8f73030244d24b1c7c117b525869b68cbe92bf1f1c639495d8af22ada4adc57318c904b62f0812c92b3169469249578af22afa4a8cc81020e2afa4a3c5e50c51250e6328c112aaa2c820d6c28b035924fe0e6948c92733d6492f8263250d24c6037939e925f3b14596492d8d3a026425b4795925e1e54496492f8f2a24ba0b7c16f02ce00aa497c3b1074e2a52496caa5075a3012495cc63181e1d1c6054927863e18b4a1446cd862a0e2a35dc6cd0d7600ba06dc43b01b51b9e51d86e70a6922ae2d3809a8a1f0084287923282c3058445549218d961d8a48fc6c526ad24562bc8ac891cb15cc2bc8ace9187170c46148df8636241246ac3e71d0e2492461c5c5190122c61878363848a0d8a455c1570055223e3e08b969117122c25348878f822ad22f3c39f048a1a342f3487d8036003c09d40f7804203dc7d448678f8e32ea403cacb194a2b423fad505218e52da3edc22d0e591f6612689388faf11cc2c384a68fa30c6c1c547cd8d961ae401747a18dbe334a3bfc8c905e11da618783952a791d2e20281da8c7702746f0461f9cda205a2f3d167112e46522f1c7ab2775007600e874a8b43007472f4597803a1f5a2c8c01d0c3d003600e800c8a9700743e8427b84f631ea274d3cf18a913262ea850489871b1c6d8445f8f8232f222ec31513f11166a6d824f00ea5212117c22f0fe911162f4894683db17dc36f80c5279e1f6c669401d8a9613a422295fb1426007422c94dd0bc207b422f401d888a13a43ec801d041a322c4c04459803a1f642e4845908ba1a8c36284c888bf13a422295fb2c02537439f85e108be28d4a5284c308aa0f9c4e88343102107b60f687d888bf00743ec85c908b2117c5098a3513521474a2b8cee88e310542384445888a1f622a5c91f0fb1147e348873089e3178408887b489d313c43ec44c99352027c677892f101d130e00e845f11f5116e4a99338883b082c9e743cd820a0eb49a7401d8fb225841e681ed00390f5630d9370879b00743e083cd296a29621e6c579125507b62b98a3483cb022c0764125824a20a4a6a861b02c2020c0df41338bfa254c10081331401049e4a9820080531cfca6b401d91aa292c00e8961024e1f2c3e380290bc6116452c89f514a654140f28beb2bf626044958211290e23c449091a280531f2c00e8961024e116422f845d14b227d451a950503ca170c39f8981005214740e285f1114a) (ReplayFast.packedGroup 6 0x11c40508a7e88e311c410980a101f2221c99b8ab6910f1e1c2a7888691cb1f1c3e58ab288e302844d1847111631f2c55b447181f222c42f885c508664e3c5379403150e33bc40588cd0c16265447285e1058e53743588470916313b456447fb8f962ea2377cb490d562e4a35ec43727e1028605088b1127e1f2c10885f10b8a15e4314c12f0c150b1e37789dc8143028445887cb0c022084a5b86a3119a21945268c5a83d3034c06b802a829f1ea40e48421086e0c541fc8291289a17a4126824b0c52053c0f482c70d7a1fea05ac0b5123d028645880a106271f2c4af40a18c0222c406580f901422574410893f0be225ac3e58c2f062623024b5c941123e1b1454e8a330162197c2f0847d12d61e544b9c7530fb525ae8cb918d097646424aec0a111620f12050c8b1014224fe3e58b709183230459040a181f224fc05085f11162032c2bc89578b8a257444e895112ae33bc5d489db176925762e289511186255e40588cd0c1613b43e58c5a92a31f2c59040a18f5210dc145841f123e005405880a901ae00ac45e80a0927f22c40f049158752506a458c0f908664e3c07c88b1266e223a458c7c101f222c499b8b4091631f0407c88b1136a4cdc07c428984221714155842d051122c699b82110be215e44588a0d145a483c5098c26916308442f885c51162286430548cf81ba351c35186cb00f6356c6bc813f01ae333a458c8cd10161414465933327a2233c62588b11282247c54e954d2175233e99b8e31184d230e2828cef173d22c646588cd2666202c9e88505181122264448a75041a2992444c21704222b9216dc42b05b5166e10882170f822bba16dc24505b5165e49f802a89d70bf4143842f095e1b7c2754131842e0fda07cc0f90b2e322c44480f90b2e04c422a859b0f0d225620a8a9d0d8a0b14aa682c0911304c407c859708aa166c3d3c21704222bc22cbc99501f204c42cb8217086a4e3c5024597932a165c098478794de083453f45978422223a098c13117ce17142cb47438f8e30022cbc1310b2603e464585970db311542cdd34313fd165e54989eb16022d542cb84ed17dd165e2f8860b1842232c5e69333241e26722c9c7c1180504c62c981311186227407c89ff026217142e48b268b27171c098453d8f8e2f0a263c6ab198904c609884c70f8e3232263c131157e280c07c8c8b16f617c42178957098e2c9c9c7843129da11546198101071a051451044c7940604c44ab80f919162dec2f8842f157e131c4a8853d241e30cc0a283a1144114f655f8c150a0a202499993cf18f1131e20a889d12d6178460a8baf0f720414282873f0963203442694d683db07b456442898be20a242798c2518920414b0a42898be227c46108145181104c609880f9140610541449405133d111627684f319410a2609889a314061ea407c85f1085e0a241fb81c9296e541436c94ed26e2040415a8445113a164c47282ab2ab60514003878714411116a768101044615e42f89615055610c49c743f78f8e2cfa144c42f0be2268c144889d241e2394155814513e213cc4d48cb285571f1c62442898be207ac4d182230a0a202499993cf05122454610428989e625ca111c7c7184904c607c8a03191604c453f89ef03de2d341118af1296e4dc43518b81013a17bc4674223991633bc04f880f101a20dc444884d1152088c5ad889d170e041c14483f70b3616642638d070d4627ca144cc8b09da2e02111c409082a04141118b870bc24dfc351950084471d34a6b41ef991629fc222896b153a1b145788b870e7e07bc5c085ef09da260404e89a683df2bc453f8b87020e2d6c09c8505080a0eb4508880d17da166442688a918420cc49e5826f09764272098c0f91406322c0f7822302622a1c6778a6f296e4dc43518ac913b20274a748cf4826317c4645896b11ca2b244ec84ed0261088e404933313b107be2f880f9140607bc144889d241e239411193331196182c2768b6d16550a2614485f10556088c40b881910ca216425889ff028a10bc1d088b089632c4ca5b93710d4614f461d42ab8be2322c218938f15ea2c3411982f90af20a1c20189df102e4ccc41988cb05560aa425f860a851310bc222896b11ca0a249078b13028a27c42768b2a851311144b58b3511ca17c4586889507122c4a0f7c42f0be203e4501895d03de227490788e505124f440a283a1102e2884405810719de2ed2144c5f1174230fc52283f683df17c40f78289173e28946044313a89e4f42144c5f10a0a20249998223a79e4f4461d41ef83de2e7c143840905f228d43518a3e83df1054218844f071a10bc2f887a90a8204142828405101220349998557109a07e40fb80bf0182030c0a18579035601f40738a3f0d460ad403d85e307f208a418686652a7a2ac4195822300661d0c2cb801d06261e9c258828903dd28fea6e96010bc228fa4aec42f0be203e4501896b153a1b144728a3f12ba05144f884ed192e26a61d08a4892bb3ad490786c5153a25ac2f88415187e041c9c483e7058a0b047f4809d13523f9c4c083b312ba4292524c107144129162768c3a947f547c09acec50269280e5018998946b33bc04f941694630be4aca48b191622c32501c99501f2280c5188a3f1469290e2769602947f223c50b84350bfa5624215820308a61154502814107f6103c1c68cef140e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8656d8321143229fc1b083a7156d0d865498361144b2a045318cef10124ccc9e78aaa94331fbc21094b72a0a43e4a76951f0d62029c43e86fb1526037c4b68d4f08cd284e04f957e942308cc505c09f276233ba0f6c1ed15a927c62e986a9013e33bc91f897693bf0c541a941ed915a273456c89df280657cc0f649ef93de1c3cac249efa30e1c848e341ed83da2afa4efcad9157e4cdc20a89df152629bc4368a8693bf18dc98081ed151a29d455c8a23150507b60f68a7e93af174cae749cd920e2b624d4c3372a9d266620f86cb0ca21ef235ec3c70d7a0f1246fc28b086e237a4abca63155a043c54b493f895a19e425343ab8756506a497c6df1591241e3e48ab691874a0c94384bd1f6922b656d88898f7e2b620f6c1ed15250e161c290d68b8705d42e147a78f96313a318c3a90c611b561c9863191861412305c149028e2d7a172c2e5160a042c59242e5820a041c60940f78052118417286d900522662020c7a927aa010407b42e585ca00a4230802919162662279c29100550b962798029111211844cc8415164e2dec172889d19021eec2218c3285cb051c2b78c150fe204141d682e489e703e40148c82889f10e462440298f9600a2222d33502630ffc2138906805304c4014831282630a24ac48029026203e401488ad089e1714433853d07ee17b4677880b119a1114305444fabe60a260148289089e0c4c27985b18422267a279c0f9136a219ca82873f0bd222b4af385c50b6213cc5ca9487028e4cdc0808c01085e29545108cb319920eb411145b181f226d443394b72a0a195c36a88ad2bce171430588cb2666267c50481f5084610bc05f85b10e85113e01489b527aa0a2607c8029136a22b4af3844f10ce18c42798609172a31cc59f8415051118c62e287a70c16233440583f719de14f2227c029133e03e401489b5115a18c418980f9136a13cc3048867083e22b459f8289828e113c15582890f762274659444f8862483c2278223071a24363f888c3820a0b92456c56f10cd18c6af38867133e171410881470c1627c4465842f085a4ccc0fa80bf055600543a145c38f2a0f0486845758292051c5ae41b594161df452a412f89da2f92065c6310c1500a606580f90c0206d40149505025e322c2bc8c6b29da4f1c299877512aa519c617412f81f2032c0da80292a0a180409782110c0e53b449f93c7271e10c40ba8775171e57145b2412f81f2579c0658029115a24fc06587fb01f231ac2bc81b5005215d4608889d025e3194a82873f287a170a2bad5050e7e171409783ad0806051c1198574915b03e436c81b48aeb182c4f888cd079e5562014c0f9019606d40148575042e322c5904575805203e406581b50aea17b42b7895701f2322c0da4575991631aa014c7a701f2032c0da85750ade579c4ab80f9019606d42ba81b50c0200a444e920f0b1e27bc3ba88ad15e22cd43dd8b12915b15bc2e288ad19de202440693330aae22a44618b8716ca041c4b848c3828e34bc89f8c3f0efa3fea456cb4d176a1eec5d04029836a579c45684ed165622b427685c5118620342ab884d1152243460b8415020a0eb44ef89a9170e178401487b8921b2d345cf8105075a26a2456c4150ade171430588cd1016230c57a8b0d247657e22bac5c5115a31ac5dd8b3b171e1024677809f1012203c4069333106e21344868c450766483c60f8233020a2ac419883d30e7e0abc3519600836b1804410845f0ade06d42f68435271e180441084351bc615d20dac45f0ade18044108a0d2bce223c1088147125e06d4664858f241e28420daca0d08be579c4978a070806223c22f8147042207143008821271e153c21184310b2628240ba8a17050e205c6bd81b4925f223c1088601104224bc2078443145924be2b78575940a284c50341ef8e9e563a065c0cb03de1b14a5b8575042e57cc590457581f2032c2ba81ef1466178454e873f0d8a52dcaf98b2118ca041c09789d68aeb57cc63541ef8c0257cc41040cb925e28cc2f086c5296e03e43008acb0b1e27340f780cb127e051c86b846327ae2c842ba8c6483df28cc2f080f90c02163c56586c5296e17143d381ef0d8a52dc3d380f9028e21c4508c17521ad273663586c5296e22b451985e11596579c2e2933716762e3c5fd842f139a27c46108145183e483c622492f81f2223c3e08cbd125e2d0465181470ade084430088210b8a13b450889f0925f223c3e08cbd028e15bc30088212bce171450c821113e23084217842d125e312a508c423271d280e5a98309168527ce1608bcf0f7927be207817508c60c541da945493d72ecc658436388560d8a4efc74d2b1d277614886bc939b13b464e45ab8f524d1c31785ab1c0d0e76a04957502750d8e1ce83628fd71fac481807502e526a62b7821129b1010606c8040925f309c7188c02915b085c1088ae88a671ea49b8952d01ee029c0b48c2a808310e499c81ff0b460102071c0d9295230aa020c44d0a66058c30d88ad01c601040f1463189da315208fc08501cd03de9b880a729da10842f481c90872113430d811f0c6203dc358892e934f05240a38b6481f3028407c8460933b1f2c4e64981860e565207cc0f901421f0499b8c8e92d71aa4638495d8742100c187810b2975221e1d684030a6d17be2f78c5a814302842fe874101f111c609f891e8143) (ReplayFast.packedGroup 6 0xb662a688052b5d023e19081db003a107c9ef86c5011e0e5c51985e102520d946238caf05b22e444118851013a22341628a2b07ce545c65c4365953a1cfc51985e10d8a082c1b28bf10ed22f421b2c20b07fa0d9461e8c93083a205c405884b13ae4c7cac0436584161da4aaa8a2d18690ca642587e9050a1fd2047d3df003a076c0948a330b46209c5c88a330bc210a41058bff011e32ba141c7f904a60e2a094d3d516790436961810f28e900765e081db003a04a408684450506308c623839b188e027c5c88767185610ec07183050eea550c0a9815907da0a449498fc1023200ac0d9875b2146012c95b8caf0a2e4a72141c1db088a311c1cd820b10ed04365e0810d06420e5c1df8283188e2e443b383052add0a0e0f5828285bb162c0e042d98fbe311a141d5ab1722082c1be412983b60074086817b2b562f045c8820b1295043659e85e908424cbc9b8875f0106541a00ecbff03b600740868c2317820bdc59e809f0ba6070c20d82fb07fe311c213839b16d2082c5c88245113a32bc0948283055b20a40ae951901aa03444a98119010e16140df4283850e311c65c95430eea15a428082831062229447682ad05521a8c3db873f0a3a1e8c25d827701163df2141cc9f095e17f2123c2450fd220f442b82d906ca02fca8c9542825304a4a8c94db1be904a6aa187751a563864af5824e821b2f0400e81db021a311c1c7830f084e0a1c17d809f03860ff4094853b106208cc154412986420efc1198d0b283a376a086c3fd167a311c2f494b508424cbc9b88caf0202027431b8103850e0bec427883713160ab200ec1db065200745e08c23062a0edc0818b91087227e2081c129193d007600e8bc0811f0bfc42d401d884e0bec1d1820b1722327c257951b017e291c04f828705f610042e98427074e08cc1548831106a20e441d808f105a21343ee82dd05b2077437086e3048e0434081801d0a961a2c3f1808105050ca619481db088b2cf417b8c2286532f0459e83fd0bd210849979371020202741d394b72a0a1a8c39f94ff106a213429b4311888a4f3a00ec5a10b220074188832891130a2c44441238246078a4bdc23323ed216e200836087b3174c04f95ef101a21343ee838f061e0c9c1ec8b6886d31dac1cf814b0a9a216c1b4492f880a49fc3a6957891fb49fca2b8a2a915b547c9e0489f850a0bc2444c17b0876038a411c7df26e649fa3fac41f13e51f7e08786368253082ca9f841c82330464094802a8c6f1d344bd45eb8bd24d04a5a87f48b3b0bfc1d7844a89d716740fb42b38a0215a447d41db95aa18542c181da844313ac07641db95aa0acc07885eb065a175c31b81db086a114c2078139087e07ac1108823113e1814af986fd0db6292455e8a991576299427f8749021e42fa2f5c0f10fbe17ac55f47df88aa0e34a52940315a629fc5648a9308620314554814b0ed656bc40c885906d117ae56a80f10566222430a85eb0a9e4c042078587149117ae56a80f105661f7c44486150b0e17aa3efcad501e2292c9c78ad3150e1f7c54945eb95262b6c54386ab05f217aa444d33727464e245498a8715a629fc3efc43102ea1dd4554814b0ed60be488c42b38566243c56a45eb8ba22b3c5438a9314de1d1c14388fc89d757ac1cec09101bd0ace07882b32be62b641ce8a7f15a62b6499b938915261bdc218892f02ea2aa43ba814b0ed64522159c0f10566322c456439d8f7e2b6a159c0f1157e222456c8a7f15a62a1c56d8ac90bea4cdc27784eb152503c655b8abf15aa27342f589cd15aa076c0788605144903c61ce89d9152628942ee94190fde1084a7694b72a0a17e456781010d621cfc56985cb058e4d3450c80f1115e2a8c15987df12f62aa24ecca87144a50643f7937129da52dca8285f9159e027408086a30e7e2b4c2e594ff269a223441c439d873a29fa2fec5f329f50e761058a6e826717f409942b3a9da54b421b83c7073907b627785f709d5076e0f68ad505662844a0181db157d0b7e1e982de83b7512c20893a30c2a57cca5283e708622a4c53789d915b62aa42e98817081a202c47b81db013a03b41628d650d461ecc25182450f1e45ba508c2b3157e2844980840f266e153c56d8a8714de2a8c3558a1294232afc5088a34949718dc53f4a35950e2a4c55482f9048a35a48b2807d29b603aa508c431241e4e24229938f07f628445258a8715260a1c35582f91469292e218938f14dd28465488a85154229b414382f9142129265438adb154629bca688ace948b175c29c42b3956e2b540f685eb056528b6a27841c8bd71f0c9d18ada85672b540f685eb056508a63a982288bd72afc55b8a870bd628945378cef10124ccc9238a7f0852176c56485f703f202fc51f8a2d154528fe20d87b926fe1d643a9822d04521cbc33d82f2945b491c53f842906f917ae2f58a258f862b6a0f3c4191a3a047430d81e68bd7491ca0c87ef0c2a5414a7685f90e7e04042b285eb14fe2b3c5648ad3038a10a42e584af0a021484452933310c207e46db80bf09c603ac24c8db29433176c45343a3874e2da2159c2b30f862ada159cad50566181456d4361aaaa0e8c90d42b395aa07b455f836115b6176c50c8a7f15462a4c512841b26fe1a8c53782b3150d28662ed87ef296e2864a769371009e1ac4453811d0c361a3c042848d0951)) (q (ReplayFast.packedGroup 6 0x4a600e841f0f52250400a891f0b5610dcaaf80d301c208bc223410d83b610fc5ba80f1811e0e3a05dd3d500390136094801d83da013420d8ded003901066378b3d04162e4200ecbc1009a00745b6949f03b6483c645889d172232bc62382d502ca2cf200ecc6f003a05f4026889d07fe03c405d8db5008255cc6578c47167a08540ad82fb17fe036421d82a3028205249f68cb88083074402040bb809a22741ff81ed0a6610e459e8c89195e085467783b10546202c0a0886b02622ffc06c83fd147d01060be804d03da2cf41d885e9008202ec66494ed03ce311c3ba8cb92a86163c027811d0ae20524974913f0ab218da078cc6f02d60134078810d1b6a053c46283ff113a2e446238b3d06b632ba0a7c10d1b6a03c42f38d83009a22745c88c47195e05142bb8ce106550436078810d118a56ac6448b3d07625702086c10d01e20134a8287590ea6476c0f6804d2b560ffc5c88bff041e053c116830505e6112c67080bf1b55043608680f082b7322459e83b116d104365c883b1041e0752026cbc1184604342f0804d02b6322c20a845526021864a60838d03e1091e2c0891883e3100c6238b9117fe14dc1878287146208cc17c8dd51081056e637804d03e2056c1cb810d296a07b40b586c3077e0c8c1539573060a100c5ff8c47167a0a1c18781c30466376c12341f1809a04340f6816b06c2013408694b5167a07c45ff416b82fa00720adc10d009a05f40f6816b02b6113414c801d0bc20f5a1b0c6c3054d0c8e5f495a6854f17843da87570ea21f6a0b5c32302d607b408684030bc201340be8c6f17222ffc00e95ab074e082c21b86c304660c14225886910d64ccc4198ce103f207dc05f814105320a9c041824b01ce0bbc04e8dfa864707c40b542998636046ca3141f198de2e441d3820b03ab1684098416b821a0134a5a8b3c821b01340f6816b03aa105422a95fb0c320e346118b3d0806311c6578c89061e08cc08641d5984631bc02681f103aa05ac14c8b3d02fa07b46238caf17fe007441187410d8618ea14cc04d02d607541cb8b3d03860a1cab9840302fa07b46238caf003a0c3c41187df0d86027442484d90a760efc5f482331bb50756611804d03aa07c40bd8bfe83e305ac02681f118be2c743a6810f29ae21443ee8283a4fe02740f241f1967a2e44657820b09610756026817d03da0b2c0ea815b104e10e40b6844d0b4600743618ded0f6a0f74a8f828283ab05ac9a5840318de2cf45c88caf05f6082c1b0416b8bd21084a769371020202740b594dd26025414351873f18462ffc20194d7296654020b5c04d02fa53bc00ecc6f003a32220b2c4090a2d0136026832313e901365e08c2318de013437181f1009a0c8c0f68ad507820f641d28c470b86036459e81d5020a070c21d84250bc20dac9f6814102ca05ac1e6829907af1b0c15343cd861e0f5c2ca94250eee1df41e6436b861e1dd4aa18cb91cb625c41b588028b870e9459e81d505f62ffa1eccad5074a04e45978d6307b210941879093167a268465743d9962212c461e436b8806212ca6687e885332cf41ec8c8883e3013446283231b6a0f043b28323009a23142e18db50782369c0f68ad522f21b8414c81f11b06567c2018c47061e14ec4048b3d19de322214cc29b053a0a647ca919706d64542370c139165e4182026cbc1064601346118db50782287463745c394f6170a1c4d51f2a090c8e1c48c6f06461b84371cad5042a2cf2370c32303da108402086e086471b8c1e391db17822b54611832316791b8e02683c723b62f049b38c228dc326cc07885e7841e2e42153c627054d147621c844d03fe147407445a190d24ccca1341ed99824f7c99b8bff0b2216849ef81ed0bce0eec3468c470a6e0e7ca53940d2485179e5e093df082a308c91d86f70b22179a2d0d3df29c207b216ec08b05b9061e2d0819d030e3bda2d0cf61030a449a22ec3b5062a571c34994f10cee240a0f6d3df082a50140f64393872616820f6c45d27be07b49bc885483db4f7c99b81ec8d174f948fb41eda7be322c5c88bc117fe327c0f68c888c6f01dc25345fd821e1d34a2c8a2a8bcf0c1c4bd45919c8a2ffa29bcbff048a311a22ed3df1916117228ec1630c4d11765e08b910a6e147422e94d327bd117629b851d08ba0eec2c88bff0bce311a2c8c45d0836186229bcb910a6e4cdc9ef454b8b163652258c74d021e12c4aaa45378a3a117420a85370bca53044c08c228a6f17ac2fe451d97822e449ef851d0a6e164456a8c47028a0e842a59379167a1024151889d195d152e644854f0a9517f65ff8b3d10da32222d0c3ad180d16469ef85371c6214722a5c54b167914de9ef8537167a2b54611854b191210542c88caf139608ec4c04591820a21743a684b08a9727c464f4537a7be153c28ecbff1446327a22ecdf308ba2f5a28bc14507420a8a23dc571100d11765118c56865750f451041d5884a0ffc225886b03860752193c29326d50756082830f03a90c8e082823308ba4182153c4d909b611ec25a802a83ab212c40581d903aa0c9c1958595054e0a7c191445da39a45421acc3b106b11116364894687b308540e183ff020a0f621fec5a3040d0e8ea23838a809b10842f494bf00990e3e611836517210df600e812917fe082c2148401193e107499988690b390d961db843908b9) (ReplayFast.packedGroup 6 0x179415194dd0f721724351873f001a325c5118cb2801b1024143842f038a041c42e8809101e20349998837115207e40fb93d10a46148406080c30286167c281853b0faa071c1138879001a2b0c01c82ae825b032ca4f812c85132e0436f8b94825b032c07880f9133e0496afd888e81971f2c09685c5024a0d9419480f116d617c414487c118d20bdc44e8b1b18ba083427493331196032a144c289155d04b609283650f4d04963e5836b06ca03e41948601024a04b4410412581f20df4106812516410df662684610be2316c27693cf18ca4ccc2b9887a824b1614092436b8f9603c45b8436586b60c4a1b0c28705f2530a1afc81d05b50d6ea9d81e0845f105c363938b045e586219cc6fb0cea1cc2195c0e9275203b217ec2fd06060bec5a442fd96de0bf45a24329979a0c8e194949f06450ca6195832915121f043e38bcb179257ec07b432b86521f2c5e3432986522a4c3a1832b01ed0ca6194835a866f14c44624329865254ec3e5896286531f2c19c40f18f9603c4194835f066e2f1a1afd35d17b90ca619480f10e850d6e3e5852486732a2c0148bd4866f322c3e08bca865303c4194832b01ee2a4a195d5fb0b250ca607883238f962f7216ac62d2aa503c607882d51916281a16ac0f10f963042156c76b181104a63bd888104fd03c63e582d526ba257c1b28c2f055a1dd4635876b000e316c2f781291642172430088210c12106c44e8ded18a612bc04583230d8a2a7407889bb0d76553426e432398ca30bc635876b1642070c28087751d42217c45994ad18a610ac5d48409050e027c4638fdd06be57ac1279272863f1b7c62d42d58f960b1420d82d5040f081c18ec0f7156d0b5620d9404858b1804507882085871dac62542a3883626bc6f6853c851b03dc4d1427b8eea001c5e9876b17f508de5dd876b174108be398828f288104a69a094d5015e029c09442079bda0c4a100ca4319dd07fe05c86c7148224420f9c209099107c6187842b2b16137a0f6c0b701d107562179438835b104c673416b847655ec42291570e5105a618782451a5e052ca62413588721ba2093c01d104103967af9197032242aa06dd1bf1e1e066483640cf80de4edc1f740bba0d241140c68ed4816b01dc0b9404d8022340200fc089010a00aa00ec01d135e007a020d4db1aca039200fc01d083e1ea402680b503960104145801f01b210ec0d68d7909ca0bbc06e80b1027e1a0403a87cd01b626a42d195e0808302d400e95f3003a02d49ea804d008205f420f87a923b622749ef86c5153a28cc19b85a50b4605a405d83c5026a033c0b583e7058a02a411580ff024d05ae0e5890502d60a3411540cf819e311a0b5c0ff12a6081a09acfe727ae477416040bb82d234d414680bb026905a60588d4a826b0a3421c85a30b4a05a449280d5040d02ee21c8fe7058602c40b480ba819f05f43ba95430b1e04d497440bb862a0d1409b86eb01760e0205ac04d003a107c3d480b5019e0a2c85d8433119d033e067804102fa2a9c02680cf003a22749ea804105aa2e4462381452b1a2cf46578537020e15dc15181a507963aec40040b5803a013405a93df02cb3ad436289731539056e2008bec829f19f401740cf809a007400a920f016902ee00d80ce802b1ea400a934701ae199a05ac04d008205f400e889d017623149ef8a330b822cf405a809d029e2e4205ac0b51911053e0be91db029e2f5c62f8c57142a075a0a7d5ab0802573c405886b08960bfc5ff40b5809a0074ae886c505863f9413d404d816a0074a01804c816b308c02080b50726007402693d517fe2cf46448c472766174caf9830f167a10140be8855172214140a28809266613ac0f9413582fa11ea05ac01d009a10c420f8452809b007409a804102fa4f7c05a804d153e0f040a7891f12820124026828b0396036421d89c50359053e51988c50bc2053a09ad3df003a1b1420f8a9d146611942f08134829f05f409c86e120c2306458441318a0222d42a6410d8b0a222a078c2c3058a08dc1f3828d04ae080c0ff85ad01aa0464492404d802a035c238866711bd01060868041009a322c637404d808200740268c6f011f11543c98894809b01340ed93df293e00745c8808f015202749ea8b3d1912174cac68cc1188e567c20f8c23080a0c3c1ca892f195e178407887bd193e33840988bff0b221bdc06294c90f4232e4449858110160ca40ee8d51020237ac06f41318516553a078c01d27aa2cf46118395013a0c3c4978caf080a02c40548c890ba633043518c9f12ee219444888571026234c0ee8cb902020584123408fa93e00741f9808f051610cc4be890500260c7418f936511b5023e00e8cc1083e2ffc22985910dee14dc1f38301057e404492b404d803a076c020841f0c3231ba020c10d003a0104078843f27be076c3628c891112023c611804d015202c4519812984ae16942d1820304020f9406a8953067203fa026c01d11122ffc623841f05860b1411b83e7051a14dc12b951705fe07fc3ba954329b6496a020c01d135e03c421f801d27be1b149ea804d08022e446448041188e174c1be839b1282247c118809d2b9e20344268a9d0e7e197cac08973184503c6078810d935e0072078c10d03d610fc0ed817b01e23222086c01d135e01340e8843f27be322408680410251043621f837d0219))) (q (q (ReplayFast.packedGroup 6 0x456a0a9d49f018504be07b81170bda0e04afd8c8b02a6539c3c381ed06520ff454c856d025e2a6a0f6c7872bf62afc5378a8703da2a4a0a9c38101ee322c20a854124761dd40a9827b000e0ab42a08775000e28c411b4153822e054c5ad820d1619054e08b83d5041a2c0457a815316250f562a0877516ca2d545a6876b04660be48fd438181ee0e041cdd4e713290866304820d01e628f411982188703281c50682330a8205aca818a3104f508663e08b5883db08cc17c8287073505a6217816883c34394871826521e103de0f081ed2a76029445887cb043207840f6953b08c2227408b95c3064217b42a08c5d16420f543fd8165070203dc62d812f16e10f56a9d846119de202c123c8cd0c51086608b824704322542123c1ed0642045c590820701e203640ae41ed8f9607840f68247156e0294088c5e10d861ed4239932d0ac60442123cc11022e2c840f6856d0a82180409c858f18ca086c12386092171091e280856d11f5086e4ab81b1115507b60f081ed0bc228cc12386030435091e08b8b2103c207b412384610bc228cc3fd83d519de202c46685c90bda18a21eac60904350c763b58c2e8507098c8ec421b98221fec11980f304762114310862309e107b60f081170a8207b42f286c30f6a1cfc62e8c65164214046088b61115e204c14141ed83c207b43fd841f153a1b14762951f0e5a1cc4ab186fa840f083416441ed822e2c846328461013e23f460841b38c423eaa0d8c10502162c620d6c1490da9048e57982331615045e08b812326f206b41464123824653bc0d68117043506b608b812302974f540f64117824652dca8285410c022f8c08b8c8b16da27fc00cc6b10031045e3e58123022e2f8c18e4117822e07ac09194b70d622f8ca8285410c0200662ff8018822f1f2c09181170842081a08bc7cb16e2048ca7681172a5a254c0ae41238246180441093792b124e3c0528455111e10c44ca83bb142e2fac1eb8a07035a052c0608a0d0466159c0d881b32a06432a0d8d0ef288606c47a4412f8b8a04ba10dc99d005223920f6d4ef0bd5048e3e583d5043652dc35884211bda54140f681230a9e150430085ff156e0066a5a82f700310f562a781e08033195c2f481c90ec61cdc25b801900420f5210dc54f062507b62a78601104253bc05241238a9e048c0f680a5043610843e58206884f1b3c533442581b214720f6c0d903d9102605b896703d9100e06a948500d203aa1fec0c301e229c21ecc08b02ba03b405f809d03f2513c3a543d7a71e0f9c5174119876e046205dccfd01750f3620285fc87971014acc43bf886e53da1d2c40f08b90e6e2048a0a872f109c2ce436188560d821c9c1ff2b5107be2e681ee871f0c4c9ef4125816204921c2c4110c310c8e0e688de814305f405040c38642030a006c321001903de1908322805312e401440a582fa03da051c1cd0a1d008e3d580228007029400180a287032224078437d927e1a4c256428985122d521b5d14d04c6453a110c08b044205721b3c0eb0c8e03b21b2ccb504661d342c29238821b1aac4b5408384e209bc7ba404fa9da4dc43af8083296a013c086435b8d4e323a1a3c23316b10a6698692f709823f5a0a9c1c50296054a0aac1550531091e045858b08e624fc2ef86c31252152a0f8c2fd1405057604580ea82b31a0c7d5415388560c3c2f683950ada1dac0f883670b3e4062095d51901aa0344095815d048d048e3a08c2b01b2168c2d7815902a6186c294812300550cde3b58b1285932dc410c8af08547026c15142c58bd252dc35888a683ef27245d74119862a47bc0fb8118855f01bca8542918f1646420fbc1cf13b905ee615815902a605ec06c843b010e07da096c3470591032e4608c528143028407b80f9025a26543e5889d0196483c55b40cb95a6032c53f40a1852254ec30088210642532c050429186420284a65831281370a4406984b50156026a151c01f01d603b406b8626845f18843118444844f4cb4378421b956e1f1456d4213a74e3eaa096c321014204b407b899508361f2c99b8206825b04b4a9d82c484230b1c0dd851f0fb507de2799498828745fc13891b6825b0c4c19080a10876378a092c28b082e5112061c0f10142030c4ca80c3024a29fc1068b6d14dd049653f8213156d048606282d88187084406180f7024a16c2061c21b0422180419b802916cd028600680f10142030c4ca889d14fe483c065cacf0f762aa2061c0a1081e110c006832901e20284065842f1412205c405854102ea04b407b8a170286332450281210b9226d40618473141a1024af781d9013a04049e98db128f612d425986bf0eaa007c01780e70d1e037c0e3c0730951050e3dd80c0825b03c4006854102ea028406581470ade18041c240cba41e223c07b889d0a8218042c781750ade57ec86b81490f8e2d8a050c7cb156e0c4c1ad80f6801b032c00680a1293e117cafd80f715a5030e05c84c28143219c006c0cb001a12e4a4f80a0801b0034a4f80ca801b04b406580f9001a084406195fb1329030e10889a2801b032c07c812d26f20ca4006920f01f257ec11780c3132a28145068a1f0b92102440b880b03b2040428340c381f257ec4ca8a05141a287c40b880b10ba03063e08cb4801b0ca407c9379134600342bc89a2801b003444e89b4801b17c420789b507ee) (ReplayFast.packedGroup 6 0xf4632986590e6101ae20b83f9137a01ac05883d087ef4c4c7f084bd25f9066e0cd89790e221c8c99043dda3be098c79143d187ba39a20e1c0350795048620d87b90e7e160c63981210b1a076a090ccb31942322c09081c30b9e041c5ca85f70412323465d84af036a0f446b9412199162e5459f8cbb08a210cc2188c01024231221ecc43f022d0f560be81d12aed00360068536803b003400e41db801a076a1e9c00d12010f2e0069624873700346064395801a56321c9c00d17550e460068aa6871f00346f8421f801a087a1c4c00d09ed0e16006857a8703003427f4365801a13f219bc00d188d0ca60068acc8627003465742f7801a32da166c00d19710b260068c6c855b003456a42ab801a2ef2154c00d09e90a7e0068bfc851b00346554251801a2e42123c00d191108de0068cc2844700345e0422195e22cecaf18a6e8433480c27d91fe81c712ac07184a8842f00340ed8215041229dc5b384ef16dd083658f820f15d9081e092820184021f0c5904201842a07b2071c5871fc9029605280e283ff1f0c5cb41ed84122dc2092cc75041e085457740118022003c09280de83c708b40d6c0cd05e906ae3278a6082db1eac3d6802e82d3100490d89da82cb0f6c47141538bba3472093c00d024d04be3e18cbc8257003459e4117801a1cec093411180e6525a087c5d90c7903e607c8b570e8e2d6207cc749131103de3548b6681e31ec42b040a58f860292071cc750f923312065c00d184503060068bfe814b1efc63940a18d4e1a945d1409f801a327a047c10b020a2cd2043c10f12d1013e19b8b3a80530a7c3f44019a83a47340f1400d814200a4006804f0032088a027c019005202840068a072bf6021c07c80a10052003422a8019140e4cdc04794e72bf6021c0528329009e2e7c5008c08809f00a400c80a1001a021c5038c8b16b608340278b0c810f028460f400da996003200cc01908aa00a200cc38d0032021c01489b5082a0a344d19379135e17941fb853d0f7210143f8810504661cfc8eb40878032027c0a58029077203045ef9337082a0c84065845307ce108c4cf83f705561d0c12280e301e2568c008800f010e02c4aa040f185560c3c20285c90be207143a182bf05820274365874b10124ccc0fc93cf01e251c4a7889ef194103c68b28da10599038e190923b146214f2065c019013e052c01480c117be267c10683f681830284433409f936a00661c683210052006404f80f907864de4afd81ff072605b45028a0d132a223c2e48405043208cc3f88105156217c40798809101e20341e983cf0c064ccc41b8557109a07e40d58331017e01f439f80e7013a52f4154813913d209f4840907f09c6125c83d40a58abe094405285810711027e014809f266e023cafd801917be013c11040a59aca536c4f2824e809f57ec027409f805200645ef94e7071a0c8450b888f061e027c9bc81ff07262814506820d04660f2c07980c10c0616048ac409f805200645ef888f0be2539c50b842d0b8e029404f83d91409027e014832117d60f5c2098ce701821b6c5068573013d02960148bdf111e0c84303820d140a2fac1eb841319ce1b6c506809f8f820d9200cc0290142117cafd80a515a600a4050845f1916032cafd841506421804a739337011e48ec00c809f041a09ec5188bba8033541400c94b6819702845c7409f81422cea014c7cb0c020e3c4108029013e2f8c4d787fb2a7604445908c110962319204fc60110420e3c0148ded07b62f8c59080a118d6081c10b9517156d00a60508c6b0c0220841c784610052027c608800d02ca227417b87670ff63194590950f040e15cc0788c5a813f0284014846118d61804410838f013e03dc59080e3025617845b88a33019620249998c5b0c0220841c785e114661fec9e78d1117ba1a8c15340e396420c842e28c6512b6250c47d880b0b32091a04fc0a100521184635860110420e3c07b8b2101c6545c095816d07b60f9c6328c2f061e0e54497809d013e4e343fd40f7814200a46358601009e2082014c0f9155e00a462740c3880e054a050c6010142030c1c79337136903c62e4820081871f1c050811707ee03c44d180c3044626d407b8415025e4cec624412f842e1724097415385f2054a078c7c7014203dc0788619082a26d2078c0a1022e15041fb8775189205a4078899f041a190a0b4c0a11892045c1fb8169133e08344854169864202846008c4901ee26d420a85410eea57cc22c853d247608cc122876b23cd054e11982870f4a10ac1878391298e1ec4423412f8ade06b207bc0a10625038e164820d1641028607b812f266e04bc08b80e30ade029450285c9042e028450381ad142e109444781470c61038e07b839b022e03dc09780e30a8223cc50b40e387364c041ef8433140a0834071888e825f03dc097808f01ee054c09781ff014a05a41c2899482d303dc0a98a0701ee04bc11b81172be607b42a08a1708aa09ec1c68168846f57cc44741ed940a0834447412f81ee054c09780a52bf6281c08b80f702a604bc05295fb0ade07b42cd8237028e1f041d682ad121a2bfa156c3ad01ee045c05295fb085e55c40828a04846f045c07b8153025e0294afd856f111e07b605295fb02a603c42018a05141a11542e482170a0a04141c6880d0726155c11981ab229e098c13e914d1a9e)) (q (ReplayFast.packedGroup 6 0x1d1c26a41f38736153c11c94e7079a500c0958749055a041412881f304450f3671880ca873703c4219839b2ad630ac1bf899a868f270c4d28263137d08e600e823681e303c400e8239046d03c6219938901e2140c0e880f108664e24923845507720e3471883cf16b229f408294a500862d2c30a8347079a15f436d813901f2421a1e6cb8d079a161c5c243cf9c6211541dc8433271203c42878505184e0414104843327120e34a52930107f618542b283cf0b0e2ee42588ca8879f051cab881a5178a0f3c40182332b3514167188455077210cc9c480f10a0a2b5c0ed85070c29143e0e885f90afa1b6c09c850f13ee076a287c209000e145c60d81070a1d145e082850f8efa41c2282c433271203c422a92471c620ee4a0180430a062b6c5cb8209184e26045e2450388664e3c5a040f1926a03c2257d2b90e064aea198c5db003908e622a83b9055a38c422a80cb04721754206838d0a0a0414264880d1026213447f8749110e0cc43d9822304621a8c37f439b8a060f7c98040f18472115407884af062638c43d7839b0db607441dc8139020e41c4282c4370412114c1ef82510a0710dc06c948506ee266a257c0f11c621ebc22a86db047207441dc8139248e500c25784d5020a41c41048b4d0086346a26ac7af0db613540838c1c89ab41c41048b5a895f491c07882391c621ebc07c82090efa001a078ce310f5e115436d823903a20ee409c843703b60ab4a0185d913ee114c30a804303aa16b41ef8505054629441788c9926c64dbc26a849f01e2068211cc54f04721efc59f42398a9e38c45868503280618542a792470a1e2bd43a487a515e22cac59381c50bee17442578cdb11ea160c2c388611676140459a40438472507402180ec8a1f140c30a87af1c62141e4fb85ad0a0b08442c386db1279140e2a7812a83e707cc9b9888689ff09b413892c889fb4a2c94283d320490e8e21b83a289f712f491594730701086e34b95470df506c610d81b116050e3e6128105071d13de3819186834742dc0c88f70831f063c89792d103163db20c7c18f223a06347ab418f831e068c7774169842a05a2011c7b926fe008c49044f5812600aa279c6c90d6d13c6278825d220a060484744f1a1ea060484244db87262ca2225c69d09b5015602a84e3200a0fe2200c0f321da5674799439393a21004225886910d64ccc40589db17062fcc9e78c94853f0a7c646420d8726083427586df15ba083c57c43938726082410a8a770dbe2d3a276c0f9041e24aa1dbc3b7042a1a3410642b385662b9410a8b66842f085c10684eb09de2b941078b1489d72b9c1078b16851b0a3463944e9a3823c440c690dc87330a24107828d073113962d28bf689bf0f1c48a85b2898f105c4ef44c58a8e4b62261d08d03a63eca227d0db089e3c3a230c52b2bc9113e0c0906c883b43740c0906e876f1a341ccc393163d0e5e1068393842a08245b742fb85f60c721afd2cb25ba12f47e4435996ba0854570434b84122c3a159c20f05650c7e305814516e50bee10a804e85ef0f141a542c9a5c63f3425e92ce8567082458a40bb99fa02ea155c1a321ad02ee05d82ab0302066486b42ab9e16060c77442a5802a329a14fcbe70dbe31e2146c31f17b907562d388ea8297169ca3b4131897e12ec7e74103963e040c59b411784122cfc104820f022e04c49078c49028a103c980814b05ee2fe4a258c9b0c6a2edc1af81d482973324104820f022e04c42079301029617a42ee82a4829732349c38ccd013a52ac00e847b053e0a341c982ab0ba20a1c17c946082632c7c16484c518cd045e1078209029632cc08b8c7308f6052c659840f241e4c046248615026217740908cc48297332459f4117991a17443d285f5041e08240e28117163e0b240a9810118b212bc3a38d72822f32349078117189104c61b48afc822f17443d285f5038a04c42578ca0802b040c6598117002a2b6408cc10706b1005608b80150802082c650841d266621a41cb4015822e082c1598c250732106c3d482fb1276312460083b7062a005408c858d08c1045e17d873b00eb0bec5ca8cb315b201d422281410292113c499410387fe10fc081811714d5040e08194ef0296076a1ffc075167e0e64a76810106b22e521ccc43f01490e3e612810b166101d617d810300ea10e44778b3e80eb040c03a8c49167e0e640be857119661dac2a08775087e33241e088f125d10bee00e838e80eb01d400e81038f86331203ac43f00ea10e459f88ef014901d6923854118921f0c59f8c01198a1dd42ee944b26e22f0c04e83ff05f6040c4ae8c2503ce0354a35807518021dac37b88d688f7007466244718bb6286a232c01d0f7e08da230d20d0381117e36f8c3a863b0c7463544599bc627d20fbcc8b02ae491c37e86f72be6310422c86df0dfa1b5c0fb931509de11763df8c8e88b31efc651415782ae322c92387bf180511462fd8760889b100410a961a888b08542008a3682af1f249238bdc8237055c08d94e28887359c1adc6212971089e9d2822683ef07dc22186a906b5110e2638c8c885f278c5a386a716f110ae3778b76884b051c0a48b6287e30fc4004834a884342748c281911e9910563ba8f648827001c7a98185223110160c3919887fb3de40c2913881cb03941fe8f0f03263b8a1fec197033a41b21fcc4e30711) (q (ReplayFast.packedGroup 6 0x328a17bc04d0a6e04da160d287251a1c5494541f185fa07c45a742bf88ca09aa0ecc27721b105be217842a82cf059c3b787372a2212d40b7419b833625e40ec84ae85235004a55427b8e5e09aa0ecc9790e121c5495f40798d0e01e42fc939482f3191c0bc41bd864a3bb209fc0f31eb209bc94340d38f06001a054c41d1e21028e051819f03123bda051d13d030a3e0a008c01101160044198801d083e028c6458225283211549c494ab08ae16b41f283e708620afc0ba8085027e27f407f40a3803a18544d780a3003a00449d1841f0f52160c0ed944b0112021425186670152034c37b81bd076e17ec0ec827b073d06f637b81db037a17ec0ec850f04f705ec1dc891483b30f1c1dc83c4837b1bdc0ed821707324c3a069c1db01b20a2c35e821707660edc96d40a983b627bc46486f7000e0a2c35e80a901a646540bd93471229034e39182908153460c3c5917881470074198832d003a4e8c00889af0152148c06981bd03b2076ca25807d014506f619881bd003907664d780d303b6148c054801d28964e8c1988533072e06f621f8455271204845d64183929a0072069c08b002102a649a801c8147160c1d98cb30a7a0764406855726910046008852280472594290818303323bc2008c01101d5005e343867b0951004600e89d50b1a004405480d701a6007411d80d90a4a109c0158323002e0f040de858302e9005e05480d701a600ac19180110046199c00e841f04760a2c06c8525084e0cc43d489bd13a60bb400b80a302ea0f1417b834f03b60d0c295401781520c8c13d80d3051603642928427003a4e8c20f86230c561ae43b982c10d420d240ba869307990046011827b0152035c33380d3051603642928427003a512c198841f0f520c5c09c801113a600ac00b95dd0b7e12dc34c877306920b0218bc58d0039008e13d80a901ae199c00e841f04760a2c06c8525084e512c9d183310b5a17e49bf87b901da02c409f82bb0646008c48282e705da0c5c07f858d03b604e44aa88dd0a0e0e5a18bc58d02e9008e20f83e5062e008a13dc587003902a600e8587015104f614481470c6902a6198841f0f720cc429285330a5202a406f80730952266467c83ef003a4e8c29b804d084e512c9c4827b027a1d8c39a8739071616341e081bc84f712a4a25858d0b06076c09b83fd28fe001c36684d5063a09ec18189e68a5314a4054c0a901d914a62998537009a1494213801d27460cc41f780df19f201cc294853b08aa10c42c6843f03b61bdc1e18507024114ee21e85290a4a12a400e853b0b1a00749d186f70d12159429284272896076c09b83fd28ba160c1c38ac10a0e41ac29eccb3020e040a29dc01d0662149425489992746547c34943fd83b61bdc10b839907f914de010801b01bd14ce302801c837b06f40ed87950b6514ae0bd85b2869316d425b80ff06923b12292c5250a530cc420f87b88a4b0cc420f85230a5652244f680ec8a47185400e4521a17241440c68ede8a3f443c89a871122790e7e28f839f250d147e391870b25bd147628e87210e3e4a1a28ed2db0e4a4a2a287d2db0e1a4bb2283c5070a1e1c3439291f70a2f3d3c12e92568a1f2b041a4870d0e4a3d3c84f8197251d141e26e8ac10d7514165b7814718cd135618e801519750a961528c6083b3323408185d3121207641e4cb6f18ce0f24ab8447b897e379221dcf792376064485e43fb88420f84381917f1e8e064484c43e1a30e3d3c0c8909e87af1c7435743cd8aa612a21cfc709251d0bbe9088fab05dd04161048105085a051467095fc836305f40d8439b820a041c5ce4313a15a466c0c88f62859b525c98c939482f70ecc1d7839f154903660bd80d901d505ee166839b087605ec22c42cda48e049a11bc35f1f8612ec7e241dd83ba1df43c790c283bb43043c190c882cb2dac1048b1a82374c2c0cf8f76801b0f5c20893010182104430c83370822114c22a83bb071a4c04af9861907ce0f9400e812b04a2032c006809f046e10342ea830f0e924cac062948306260b342c0811b1c16059480e902105aa556c3c2902282cb0f9c02681dd286e05920eec09d027e37ac080955103b90a161e68c2480d7199c0354243885a071429d8285048509ae135847a87970fb4a0943b9887234d4101816311a90dbe1fd81da864b269c9ff431f84122fd2151c2c3197908ee39d81f3886600b422c415182a206140c0906482a3434c0c8904e82470c7c3058c3081e31efc5cb402d886638c407881f327120ee4a73938f28061154229837906f60dbc1ef83e107c60bbc01685ad0bf20f3c26a86150246161c09c41238476034c92380ff0b0e0a8c0ed801f011e048c192905d04ba416a091c0bb003e141a016c2ef01a60bc44fb892d02a200b430985a501fe007a05dc0f904121d243a68b32805b0bc417789f7125a05440ed867d017600b448e85830ee100b617882ef13ee24b40a881db0176034c92385050dfa1cc4021861301da271c24e85d7017a00b404783cb121e141c07c82090e92048c59c8147208d141e82c81851dcd0f2e22790670796418a282c5830efd140e0c28ee282a304e40a8861089ab1894b1643fb827205e21e7c2d50ff10f363a4874d19610c9e177832705e50ee61dc84331c624e3c58643b9886607cc22a83b903a24e249238e31184e2a8c49a8139183a) (ReplayFast.packedGroup 6 0x82e04c890683d7026455b81db041653bc537415d81322adc0ed94ef14de082c0ae953b15460e9c1888ac882bb026455b81db29de29bc1058ad914462b2204cc2291526026454381db03d62aa49078aa32b520be40ae41eb855a08a45498ac9037229fc0628099150e076c4a78ad32b5e206c41f8360813306e453f81db04520ab405c80e903d60cac04c810f01da127c30a422984760ab20dcc2ad1882076a0d7c4e109c640d20aec2330015044e38e81c281df19b42708711075101763198a791af101665128ab680af529420883e7127100de11483b8806b1dac624400b806a00dc78c80e723e205740054035806e3c6407391f100ae016402d90e523a647b401a91e9278a47cc3c481ae806b00dc78c805923a6016c8f6868700ae439407391f10f321e348fc93c323f5002e07391f108fe039c8f89491037247cc33b80371e32039c8f889a51ba6002c8f680ef03b61e448fc86510e6a517401781bb09661cb46ac81130d3e0dd47c4400b837247cc00580371e32039c8f8849323d600d48fc94490a2a21d445b8384806b06e48f98493006a01745f0894d28fd01762eb947f2a5225341a289c6806b06e48f98651006e3c6424991eb006a002c07391f109d2144c1c2805d117d06e607386890f3506be24791fa82271cd49b04037806e1284243403781ce00dc24d879a806f47b401b800b01e6044c8fb84e1090221fc431870d06ca03ca089d1ed01ce129401b91eb001603cc8f8945323ea044c8fc87990f0258a48f491fb10de4d549f193f323a5044e8f580f301ce1294a2991f5097619248f68037001647c432886150f3e1e148f491fb26aa13a48e9851300ca50ec235403781ce47c4338867323f6474c9aa94908017039c3cd80e723e215c42b4854109de002c24d84a123da150c2a291fb21ca19dc045832903b6177c089400b890e039c8f885710ad21504005832903b611cc2ef80370cee06bc8728113822652420d7c00b01ce47c42b881db097215a4194847323d63c6401a846d10f21f9c02b808082274ef41bd85090a6900de07391f10a8247ec3fb854321ca00dc8f6400b890e3c64073854101de47b433c81130fee002c8724113890e3c642a0811282bb067c8a7411381de47b4089849323d5044e08990e500ae05f407391f1006a51fca3791f8822703bc24791ec81df01f40be80e723e2016c0dc91eb09aa0f442a0854521ca0dfc8e9900b04ce19dc8f481af277a41dc8fc80310e76146411c808102ba03b43f1809100de012c9d6802b01de044a0d7c0e723e206bc872854509050f461e884ef81ce1852241c61507a313540dc91eb00b605f407391f101e60f4428984830709121e073879a87a30afc07391f107a213a43c891f8890722ec9f184870906141c271900689d300749c144d5a3f6039c3c291f088ff1e148fd41b981ce11fc03e8469094d039e27791f301e61c7c27480e70b0603cc27791f30372401c1e991ed242213bc80541b98372143c8f641b989de47cc274900b06aa06e46bf866923ee3c6426a80f2875312141d4887e8a1f13a4277900b01ce160c90844e989de47cc0738583000a127c8f580f301c23e9413dc68d09f506e68f484ef0f3a47ca0a6c49901d5039e07391ed093213bc8f9900b01d603cc1aa814d04f5039e07391eb01e613bc23f84a90372001427480e11f4913a627791f309f613bc34691f28373039c277847f095247ac07991f30372401c23283d28373150427791f30cd603847d2922b28fa21bc03293e323a612041aa84e123ed039e24f849123da13bc8f981b90afe13a407384ef0a1d039e079900707a6039c38a8d7123e913a624f8f19092247b402d84ef23e619ac2a0848710fe218c079814d23ee13841b241b98372127c78c849109de163c470852d03b613a483b41b9893e3c6424891ed00b613bc8f9866b01e605f48af81b920ee00c404080eb0fc24f8c24284e123ee143e1aa900a89df01542518f1880ab015407944e98322453a02ac07d00aa03b21c4d3eb0711015602a914e8753218c1b24055892e47b41d485870b1a13a424e91eb09de06140ce819121ca47a483b80f5278a191c023940923a6401c451867300aa12e425d91f529460ee447c44ef806a016c04081db0fc61f9425c937d10c611bc1c4864109c21a2a1d4c4e9092e47b424e91eb006a016c03e826b01d60ea428380810fc61f849be93e3090a13bc270846f294247da274c49723da127427491ea8a0f19b433991f706aa474a274c6fd038613a48fa866d0b1113a637e81c323ea1c9c8fb84d589c20d949f58d02880b0dcc19a43a9a29e3c6407580ed0322061483b864721c90b5e0c384051e22062c86e42d3a41e1dd20f7c40b04660ea4085874f28b207ba168c2d705a20b4c167910485a33fac1688ff085af43ec88a82d71fd9131636084c525a2152497444c58a8a131225bd3ff15a506367819193031a4342257c8d9291e156c42944719056225c6b284a8829f1cd40a741d3a162074c7e7442fa54649a412c921e8857248c4db4427a4ce4a5c12c9214873f0e7c28742efa74e0bba051c0a309d106c60d88956883f05f448a41ab8e4e06aa20ec331114d0ff6a0c801c87e31fbc00e43cd87c60fc20fbc1f708c90ee6238801c82af055c2324399880e25821a4c16d13050c8e4cb84a8862f1f0c64742fd8f86))))) (q (q (q (ReplayFast.packedGroup 6 0x184c006429b8c1a0032145c5dd00190a1e2ec800c85031854006426b8bee327212dc55d002223e2128c499049304440754247801a1a042ec891b089600ba08fc2f301724e6c08f8437285109168a78f0104ba4592121c4e10cda0e2211cc393001904ce015813304564c92119cf451e5a08c603286730491088e00685d90cea24dc99686f4843b00342ec8675044d071600680ed09461284a3c414b801a076c0a584af2ba5065600685d70dcd0636899913b2232087c7f94171808a12a20b5c451001903d607a8405008e13d206dc0db032a06447c0412ba10609bc77141278aa2003208ed44b00190416a36800c80db01b4a4b40cb8fae0032062c18d033e583a060d2110951027e33784e100ca0e22045c09f0016022c4d6409f8e6609e4326408b84b609cc796404181da00a605c8d80801b003415f401dabea03aa006c127001a527c01480410a2a1324093800d00520104095833702d6094411c949f055a05141ca801d0dba027c67093d1102e206c40c880b107e21644f0809d07e609ac06080c5048a0b7c1b14041881e28a2014c4c90446049c006949f081e0cdc00e839100524fdc0609471048a0be49244029899208e41118127001a527c19b801d0dba00a4a6580c128e20b6c12282f9107a459447b851519b64de412340298992088c093800d293e00a41a080692c3e145403494cb01da0104874850880d3156c6c0873080531cfc264833702d60944093800d293e0ab40a2801d00d200a4095938f0a9e56f40609471023a091414090fb1cea03aa014c73f00d2002c2648127001a527c1c8833702d6094411c82ad028a103c1048029061a0d4c0808791192100a62648127001a527c1c8823908160ab40b58251072a071419b801d0dba1e9401480c105b60a1c4504029841208e42058395038a049c3d284330486338440493d113c200a440b4069899208e4205833702d60944093800d293e0ab40a2840f072a07143d282f90182153c095851519c24f44afe88170202202c1a989e1061a0a6c3f4400d899205ac1288395038a0cdc093823901960c3c034812b0baa04141568455001a0e3411180430466002c3a4808a81873c9413191e08117101c3d28847053a0e62034c0cb099205ac12881c5066e049c11c854f018201a400680c3044501a6264821c803b132419b816b04a208e404582ad028a049c39786890e5a0874207851308b2532c1f380c1112e08c407480eb08ce0b442ad80690a2a05c49cf801d2b6508c6093845907ce0ab410e8391066e05ac12886a3017e0a04118873f068600740958515081a175440a828a803b00749bc8cc9110650aa140c337055a087409394cb0182091422c83e702d609440a28341126243ec86682f90a2a220c1114231a996030412282ad2b7a08c42ad961f01da145403e828b050220b440c451388aa049a10ec9f5024d022e264816b04a20e540e28337024e1cb4351872f04721e94a4f800d0196022c11180eb01da101c1879557013a030c11980c1043a10cc44f433986721cb2264c127241e049c218802d0182032c9c794e7025608e415685150992202404f93330a251456156812b02d60824128451382d64f3c128450f895a2364805450b89c2138c947835520491426398844721ce4f82163cd65058e38920b5c50902d6049a284ca0f024d121679582591e7d11963e7874513710aae925825d1e850116022846481e303c45ca419f8556067c67d42ab80fa06340c582aa87130e242424507a21a1c7c888432b8efa1e0c8a040ad816e02b4195448789461852232c04b01d90a2e2168d3884d7104414590bb08660cec9d7416b81b20304232826b2be605ac11182f9090e002a277c4ef0a45140e2c6809889df1b0c0ea948f09d7127439844e981d635c41cd44db99fe0e02247c645091d13560728f5f0c8e061489244b19eaa0644852449b893606740c98ed889373d040c89092891f0074ac48820890f088c11980ca89074bec63e930c88ff082457a447b8c8e03aa236c18522fd113e7808eeb02fe3b621fdc43b0e0a0fea1c9c97f13ed0e161c782852189029e1c286450726029c6228145171d0f465b5814518510e4e1e88393241e31aa053c3d103ce23a405385dd1a3a047400f80eb00e20e4c3ba844f0efa0c7422a834506820682227c1e711d2029c2ee8d1d023a007c075807100de0e14209910704c63bea1e8c38502fa27fc1c98c6a874f038481b4393825e17746668393060a2eea1cdc72f022212a21c9c38502fa14cc21f839307364d0c1e3439ba2f2083c5c7439387620e1639d809882cb0594107821515d103de15986a915ea085410480f686230e5c188839709b63162188c39315ea2bb41888afc87074dc436b41e78bba079a1bfc48f24220e0a1bdc7c916e103de5a280f716dd0d7e0d88139125642b201ac035197508de6b68a5d017904361af847b046d028663a80a1021a2e921b2c44f06ca06440bf8ef486cb140c82a410d8d4e043464643619836041c58543479ece06448d3432987362bd218bc31718a50a9e5c38209041e2c620f6c1ed164108a653b84ea82f303840bc420b896a0caa0f5c50b236d06e606780ea82bb0d1c3808638813302640dc8a7e8133026455b815d150e076c4d78a2482bb026402c81db02ba2a4c0f594ef14de082c56c86c32a762a8c15384b1159d) (ReplayFast.packedGroup 6 0x44c859416181d603b409c811d016e53d412081b301c5057e1cc845a82af055c8248191219d055e0c0818520bd02860e880a7081653b408e891307fe02820aad17d0322425a018c4eb006100ee843819122c100c628180eb01da00ec01886fd00060b4416d82bf02aa070c0ab8455075646340c284b12236011c08a415781d603b41e383c308621cb439881d5294a114c1aa955f0a52263c0ab81910a89055e131908a82ab03ac076872d0e6204ae1aa955f09b9023e1e383ab00ae46440238115030a447a02bc057214e067483340578322065c8c8403b8dfa000c16d82bf01da03ac281803b03e60e6422a86db0e6207541e1955f2bea127402b85290862114c9c7898f011e3dec0958f68811f13743d8812b1dba023c1b0412b897615041728ed6815f151477e80978976150201dc50301d603b416882db057e00ec04b8139008e045409d80a702561b6c1d5848f1dda3d8c0a380f8812f00ec28180ed00060b6c15f8097009602bc05983ab1e063d6476d84b109760b9204bc03b0a06025c20f85b2812f03b4075809100de00ac095803b012e00c2095c4ef0aa5025e28182db0db6025c49583b108923c0a04bcf130626064c773403b857e0f1a018c2db057e00c409c887d012d00c637e800300623b6484c81c3212a124424e909b04ee002c35680e280631bf400182bf0e621274018803b038602640c8917e81cb0f1c1d59286807702640c8917a80633d1c7a184bb0c9200ec26d400385b60afc00180310132057c076403182c2000c16d82bf006204e443e8c8501d6039424780df04760292072c2bf05b621f409c8003012f03b430d81df01d6321408e81270e5a123c06f809705da22f2018c503000603b4018812b01ca0584052412b81ca000c16882db057e05541b2823b0371039600180e50816075439880eb093a015c04885290179039600182bf01c900c600180490062055a072c3c701c900c6168872d0e6203ac08880310255055e05880af00060b4416d82bf02ae05540e0415785b6058436d800305a20afc0d890c5050a24ac18181570383118c1b2415f9e9a46140c2842102be444a0d8c1b1071e0c2419441618732000c15f83c707560afc07680eb232e135404c4003857e1264251849f00060e6400883c70756220496e92d525964a3497592070e46087c2a0903301c20432001c2bf05b6128c24f80030382126436d816104ae4c3439281e484af1b6c0b0872103cb1cc414241c18946126495c92ab254a40a40dfc71f07a5000e070800325324ae4955827b1f79000e36d81bf09b2076c0e091c5261a4bec2418fdf0072192c23788730fda218c1c083070602000c0ab820901f107061328731050a066c391835524e106fe98b92c126464bfc7f181998e4613ea0b0d31725824c1c991821f207d057e023940882ab0e6436d844b2b1207dc1c240db80b603ba018c0310202057c06d82bf03b6039415f8f4d03b604041b293c50185036e0af8101094e194c06d81db03ca121c0df804b01d6139429d847d066e095c037853901be00aca3f823b02aa0b74063415f80620a0425c8f251e9a3ddc24e8f670a821bf43888f87044603ac17580c2806306640808161097200c40af81c10ada0d1c04c456d857e06fa228c49d05010706020816082bf010401887e127c612e4080834701da14ac04c82bf0382057c9e28775018e50fc7a443478fc64df40c880db093a0d1c561915c8063016c018810108a202020b0c10102c2076c228c19108420d9407293c507b3098c8b840db8202036a0b0c101057e079424381bf094e03ac0378653009600ac23e816104ae05543ba882f018e08ec16ec3d9063906660808f6f254a15bc2b684a72606194c0cc845108fa076c2bb82dc88a33dbc2538451099602e42b94577837e4f14131926a8ae74a94257826f244111460f2845103b515b67b782bf0ada02622b7cf6f01da012c05984a7057e076c2b6c191236115a63c78567a19205fc8a5456398ce29cc5fc412f825e31aa17ec2fd18b5157e32d8657044a185c36b455da32a112494545598a5a02922a3c547023a0acc1cb86a50249154e0098021002252dc05e428d851a083c144455185b60a020b2c0a702c914be29782bf0db652dc09c454f83263b7a22dcc73042a040a0b1c43902c6116a2a6cf3322da0614880454b850a0e3c85f4383823a0e0a2a3c16f041e02822a2cf0522d209748a94543a4aa09747a64541870214f6a398ac28187030c13782591e7114ee32982908a6b12f494d448783ca0244075400d890e0032296d3810019029e053800c83cf079c00645038a060032277c4ef001912be257800c80f301e4006452b929e0032294d48f0019149e522800c8a4b522c006423b84760032290c60f00190a46148800c83ab0754006412182420032272c4e500191466499800c82a7054c00645158e760032071c0e30019144e4a2800c821f043c00644f5921e0032264c6ed0019119ea55800c88a333dc006444b8c7e0032219cc4100191036b05800c88174bc40064407ac2e0032112c22500191016663800c87e75254006432d865a00321ccc52700190e569d1800c8727451c0064391932600321c4c8e700190d8e2be800c866f5004006430f8ec20032186c85300190b7e2fc800c85b7161c00642d18b06003215fc58d00190ab62fd800c853b)) (q (ReplayFast.packedGroup 6 0x44ec09a8efb093e44ac0b884fb1f1d05c609a80e11df504d613e9118816b0afc16880e3093a02d2071c2db1ae102d605a804b01c6197423a847b02ea054c26380fd817a57ac9db40b58096072c15680eb012201bc323895313a6079c05a80fd09a202f423083e8826712a409981cb055a03b40758171012201bc323895313a602d407e84d105b611f2099c4a901da038e0ba920f08c6050416d847d017202dc2b287310a5a02640218103054a0e5c1d98ba72c3502d61f1813280431544076817d08c6008409a80e2804305f40048175062a118c03b80b503ce50440108135017a0044158806b06e60d44ada9394826b02e411e41338eda0d4a088c4f50e6213a407640f985a2000c23182b91711021e02c85150756127c25186fd053d016616680ed01d201641ca852309461cbc1aa812880b30444043805902ca14541d580e901da022416686fd00ea0b6c07c83cf05aa3eac26281150712081a07cc2db01da022418785ad032a0594293840d19c6128424a821901f24b94138928881f306248918271221101d636d80f9093e126427684a300e903e636d80f90ae224ac97340f98db6083c5c380f90ad64b9a02cc51503b60b046f086c300b1021e15683fd061e1b6c1608111059a1454076808901b2123c07483ab027203441af8135042a1dd40279293215e0bfc57d808715ed0446166851505a2119c295836309ca0a2c1b781390222022404280e901a204ca088c51508ce0a2c1b1813903061b6c16f82c1059a0eac088835e859b14541e342c18a2a076c28183f28577551c48e877085471384273902e853f3e548ca919109f64632147c2d124210a16885911107a63fb213dc335027109ae050800684af03b40758d7100e60b3201bc0370a59080e01a80068107020c7a382772551075e280810703ae173c34240a1922e433a047c425188605145c5404380861c7c38c80a08087010c04741638872058c1014241886a05d211acb3f16561b7c58041f7a94623e4a8f82248347068c00680ea83cb193c0e040bb81f202ec1048b070e8e2c2a0e8cef70322415a0d1c1d10122500c06f807300a60384008811d19f20fbc04e841103ca483c0fb86a3126e0aec14084530a2a140c168855105ee1dd4ade873f046a068c003804f1d2e0a8a0d1c7750482068c20980ef0a9a098c7be4241809e08245b2876b171d08d605484f11dee07e60bf8ee483ef500c0e8809107de038406f81e5241e02e4008811d013a02fc20881f705021154229872d0aa20eec2118a3913220bdc0ed834306ca0b440fc8b87046a09042b387b1172d09060278b8f020e0c9471c82c2846b001c1208b8e83f308d4003804f048209ac65e861f03f1090619282c30f62437a11ac209009e159c3d88b4083ef483c64c8e4b0e5a483c14085510a2a13d424e85032a620d940fb823507c202a438e811701e108d614f813d0e0612ec01a912a83ef0d9421d83fb01e218d418f8b3e83cb02e420881e503ee24e4347825a83cb07940fbc3e7294907960f2841112721a8c327807b005e0a0422a85e3057e0f0a0f2c411051e24e435a94a283a3003407641c184b61a4a0d9cac3104a08d20d8c1d50619065e02b8196834f0ab4203820308720f140bd84148327040c1848af482bf07b404c412b85fe0c145cd4111887e085410782a701f255a456f410b854a30b463382d916dd010e389804281431c9495c408fa5561c8498640438e364aa2001c2bf05b6000c00c80890946010c0478399078e0eac16087170e3a4b6a047c6db011e028438a8717255d028695e871d2621023e04c83b3011e066c37e823b27de503c38c823f1381023e1e3892b06160b02021c01909461cc40214075a5224b3497092ef25ae13ec10f83a71f95010e2818c25075a0b6c2b282bf05a2006403e850300760e6414286db093e000c02183c304723234047811d02720e3c03a408f991a10c414286db184a27ac085938f027201d62a584bb2165010e96692e1012e12ec9058c8d14ce010a01dc3c707560a94047803b00ea17342e585cf18ea3234a778102811f0a94247845b07aa040a03acc25054a042c01d8c670a0a069c7168aea807730940858031144e083c05383d5166d00c603a8b8a80330afc018809900060b4416d80ed01d604ac01d8139008e077c08a828b014e047405b848f00320284088800b011e05bc12e814721f644341aa87032229023e08e828b0032044404c8399165a023c1e383ab2a3e1c549e0928a82231c74ae940a1857e0b6c09c848f0a5e1edc142816f028e445c13790f6807704ac15f80310132000c16882db022202841c7803b2132070c0af403b81320e3c13c826f00760e6400883c7008641e201dc6db03260a1451d803a82bf425424e8a3b213609dc0054111825603ac07682bf0132000c1688111011e0f1c1d5871d093645e2088c12b01da03ac04882bf0132000c16881f702221c740ab8175005a0fba088c0eb057e00c404c800305a20fec0888355193212a451d84dc82570afc018809900060b4416d81b302be03ac07687191e8e0fec09581b082bf02841c78ed502be1b6c1428ee6836703ac07682bf0062026400182d105b604e402381df022a029c08e80b7091e06cc29787b7050a05bc0a38ef883671c6438d8f4683631c5c38e8f74832f3d642a78f0883270e3c36d854b050a) (q (ReplayFast.packedGroup 6 0x8541cb845506ba093c1b8836d04f603fa0a1d18302863fe41e9917c83bb09c40ee91a50a8246da0eec1bb05f211fc5a441bb96a6082457e41b393de07bc183830115ea08245a141ad8132000c0cd920f006a023c0ba81dc829b082c186402f8d1e1a44017412d9fc23e342a48fd28253447419292d8804f009c092c49f050100260048a3b01ba2362055c035011e446204dd24d09c2495a013c0790a2a02ac2528027013602dc4d9853126f253bcb09811d01d24ddc043812906b635f204dc51503e601e428a80ab094a0b4406c802702ea0f140bd809b0eea0c7400391290a0615d40b240b382f60f140ba8099016604942ba83d0824b448c88f8723221102ce1cb808f21a1026e28a802700f202ac252817b078a0b4406c81750422026404d83b7072e0c2c945409ba2f24344185808e804f02140d4809b003e022421b831b0166009c11c40b3805a0d5c28a80850352036403c80ab059612e4096877b13820f1c1908531024a02640a680b3035a0234561886f0df206cc217823124a506ce1db93e0811b023421341ad84e2096418381b324cd053601680d9001611949f09347072e0c2c183847f1689049628a8079015612943bd83c70a62270406c82d10aa212e437e953b0a064f8415381250166002c00280e109b206ecada8747085504b621b80850352026c00f8079015612941688551097209340d880e1000a140c0a686fd03c6198c0dd84ef0db62564294872b0b760b8c0968a5104d215041d984ff250505360d880e1049a0a1c113802d086e01e405584a505ea0334052822f09e6000a055c4a1029a02ac11682f30fa619ec21b81ac845b0a1c070830d0b5e0a720a6c2870c9e09d2055c22d043901e60a680790361023612f924a80f3023425c829705361bf40558495093203841f9852b000a01e410ac92701671504213825f04e2492a055c29b052e0a1c05580b3057e12b423984750996085412b42bf85360a5c24882d1073603aa14dc29b052e023415c81a505860afc16883c5242207dc05580b3016e026422384c9072d0b0e046829705360ae414384ad007e11d426585150a2602ac05b8099042a48440fb8397088d0ae624c828085370a5c05c829b0572125424c852307e614ac221897e857302ac0758433047626c214dc72f0cfe08444b6402f850e00ba14bc4930cf20a1c14b802f805e4cb43598692852f125c249864f12fe0fca13ac97f0539085616f950d091605b42cb408d811a05362488280811b0a5c10a814d0c421224246808d0ab606c2046cac5050e13644bf852912b2012414d808d096a08fc11e82bf00560ccc3ff80ff04830dcc12083c4829b0a1c13a802f0cb625fc14d82d11f56053213ac28704e90a5e143867909261954017827589664cb42ad830c837b06f47b2421585021264168921104fd07de200900b19ba1c8c1ee41a9839a189c02f41a5834a57b4005827304ea3d2a0d2c1a51e36002c13e9204834b06947ae82711e810696137955c82730b4425540c983ee528ca44835a809703240478214802f02f411d804b002e094a050c0a108ba3232064d5350e4a1c847ba40a181920284088c5510221028618b80a12be610d46f191570a2a5624156830f0272076c1728281093a115420393c501921bf426e81a51dba150476b41a581420ab41878317086a378c36d80c908aa101c9e295f322ae068414086950a2a562409c81db05ca1df437290a28143032418b851503b60a0422a81f30aa203ac16884972bea03b4050938f023a102c2188d81019e4d6c3ba812303421df488c86e51df5028618b80c901d602fc22a838d05020b442b285510a2a076c5bd8c830142082459340a18a2a076c0a381f51032155c0d281a905ca483c3ba8175000e261c05041dd831a450a064c317022a101428a81db050211540f9855105a2128c24f80e90e5e1cc4064855b0562086c37d8005052e5294ada8431078605d40918321065606cc8954115862e1bf428a81db050211542a880e101120b4425183930e620ac416081dd022a04e4203920f05710b0636d84572856103c3bc8de283bb0a0416886fd0a2a076c0ee82e5081e483ca0281750573048c1958135826a450a158c77510e20aea10cc5070e4a1c8489b42158eea00d477d414f8cae053a0f7c1ef0e1a1c7c95d41efa5521c1c95641b58c4a54ba0cac6350ed600d422f8bd2823304642a88c97032a305c9078c3b09ea32746f194cb086a2fbc1b48b80832b0a040da8321023214544fd8551192e145404c8119294a4e245d881ef194504662a88c5b032a10cc28a8099170208545958281192e04640da4215832a2f8c17e419585fa0e540ca851503b60a0462d8c7916562ec410a8cef0a6620245c093332bc606d61688c9c832b14540ed828b091e0bf462d8c791702083c0ca83f129da119c64b8101014e172c0da41c98a2a1b620cac4291701060e28a8691045a128c0dc8515003619d42a8877102e206ac2518691045a1d740c487eb005e1a7c0b681db04322b14a98833d102207240ca85b7030508668289055209a12ec18b4195801e128c3fe819506aa03aa0cac77d03410626007851503b60f144dd817503461ff407695eb014e269c0c4818383063bea0c4c2c303423a743d880c283071b94209417da4ba4a141318f5682e300443f98c990cea00dc0018522826b) (ReplayFast.packedGroup 6 0x75424f84a325ea4a8c09280970ab614a41eb9304812f487c2178541012e581c25c825b260904961408499094608ec397873127de156c217411f85021264281810705b6128c04480850aca145401e807d078e0f140f38055023e138c95191af089207b208fc119192a2ca4114815b18b1041e1408499094600f428e845525b64b4c08380e10aba40c4271811918b1041e14084a3007a127c96492db08aa14740448fc7097a00e42a08381240a226c9be81d508de0c343208317002208f207bd2a91f7612f494b40e78cb62b12033c067038d03360b881aa819332b40fa403d8a2a00f2057c39701ee00442a3409f8d2e053a041c78f253501fe1bd8b9480f30bac67c407785f612da028cb71088a0882018c1ff16e100a609f802923fe3d5c13792848053022c28584e1241209bc7b0400f8a2a00340da862d0c4a003c014803100a211dc46c8a3b00ee094c28d861c80ef003418c84170c6618b43128077130a03341a4807105d2047a03bc3c5158248bc1f585b90e7900c6254828f06f900a600681b5034a0f1c05287530771003e00681b50c6618b413f83c700520b44052832f001e403c2544029801a06d413f83c50c4a12ac1be80310a1e23640148f3503ee1dbc1ba80990ae205641938562806300340da827f078e18cc31680a50d9e0cba014c00d0c4a0df423b81b5095609fc1e2862d0a1e236479a8dcf03ee02642b880291f564e542b18077074500a614382df02cd006e014826f0505003e26980ec801b0a040068079003612a4006801b001e03b42698730801f003400d80791356145403f800f078a00c402ac2ad02c500c628a807f001e0f1c298838d01320b44234801b0aa21594006808301da03ac04e84d30172236402a8397054a040c28281d7006210a45db830502d1020e28a807f001e0f1c04c801b001a06bc076808301d5026e1528103089a586c08383c8810714c426980b500aa0e5c77481d9219501fe28a809908ea0b4400d800d00f2522407588d901da0694269800302660ed4203877500aa023c01a813480ab07dc1aa819a80a7020c07940299e3a0964798401b80fe00a43448551001a145424e82d100aa003c1e383c5015e14c404d815d00a60494111864f28a2027c366843909ba02642a8856501d60bdc00d409f8a22027c15681b8813f0a1c2df809501d9026e28a8055001e0f1ca78822f01490156168809b074a1dd424e8029001a01e425c80eb2aae137404f803502721c9402a409f813e1b94242409f81ce496c12e8f528137154400688ad044a032400140298052156c00680ec80ff12740174029893a00a426c40558dfa129c254805501ce01fc1558ac310de4f8c2a194a30cca026c7a2809f1e59026e12e924d0136340a02ad45327ca3d3492a865504ba015209cc2870d4609d2092c515001e15641e340f582ae113a057c5bd129214a2029c515001e0f140068079078e12e402984d9013214c406c843702ba0c549a284a91b02137416584a701d6035c07a82450a8a030c0928113015d03d60ae8357072e049407382ab158621bc37c823304ba06140c890fb01ea4222092c71d0185014e02981b080ff145c0734053801a01e406584a70a2a003c1e283c7062a10dc254864f28a20e2c2889453055e05749a2868905a215941438d81099a03d412a84dd0b7e0ab404c801b802a0a940818397020e41aa00ac7250e1a0f82007c01500a6003428a80790972003c092801b049a092c0d480cd29e2265ca5184750f2e05f40058273013201fc0a64125801a01e425c81250d02092c0d480cd024a0d542869453132e12743cb813902fb09bc13c80f3022647f209cc00b1d9e09cc9439285250614f41fc40cd89520fd40d2401b886e09fc04583bf05e2195433b80cc801f003400786bb0dee005428a80790972006c0be813904ce026a0bec17d00b6053200dc279013205f40ee81b2801f014c0068079019614540db94f10c9e353c00d800f040a194c00184a6829b4a140a69286840b0c549cc95c7083204da0dbc00d00f212a40d281af8a3603b200ac515007a005209cc3b3075e2aaa01ec3b3013100560068079019612e47ac8f57007a3d8433684e11e821c441548c5911324f8c00a8480807b3d5c7ac850d1e8204941aa8ed109c6018410f8f5d28a612744cb8f5f1eaa3c6c38e803d036d049613f90150115014e28a817b001a01e406580990272014c9478f41250a0494943405380a63d5c0be827d04de4b4c4cb91fe8273003403c80cb0a2a143409c945327ca127400196130ca21954a07834d2732368c045953105d6526209cc00d00f212a40d2827f08ea236405c824680a706bc0d981dd00a604e41cf8c9b002a31620eec6bb01de01fc0328f2e80a7265c102813f00a603ba0d9cf6104fa09bc13192ed2412265c93241af83663d8496f827d04c606bc976955724c906ce27082a31eb21aec13e955725b50536121928e824b016c25c8242801b0a1c1968027001a0384092814c801b14ac00681b3004e12e407480b903b9078e0b2809883bb03a437e82810e5e01a424f93ef042a00120d9c4a1005d0036006828081ff082411a40ada55a4aec95383d320550036013849f029a145429580850352009c2a880ad0132127c0068079050e12e407080b90c4e0a7409381d50b5a1bdc4bf84af056a00140d981dd0286)))) (q (q (ReplayFast.packedGroup 6 0x23c01a818c8077145401d81e7076e0232021c0430e3e017c2ad95371381017e39081ee809f013c14082d10062038425187310ab6001439786fd007212640428515007a09c405588d10d0208ec01b83c709fa0392027c28105a200c407084a30e62156c002872f0dfa140c01c849905b602240428515007a09c405581431d8e234402a823b040e04bc0f383c700e900c602f82810946013c398872f0dfa00c401c849f0a2a00f40ea80e9053e0c3408a809f01a5017e14084a3009e1cc439786fd0062127c168808903aa140c074830d022a0d54008853326e2210c09182b2809f00c401c8281093e128c0ea830d191a010c38f87070e42049c956403180720a0416d82d1011202142b28515007a01f425c81db00be1c8404181e7010e013c02a80e900620e5c0464031817e02140f38281094614543978355006211240af40318502128c2b2803d00fa025c0648509002200c204bc28105a2128c09780110a1102361528103012e026a027c087050214541e280850106079c01c805f0e42013c25c81db093e0b44251803d053e112404682ad07fa04e418e82c8811b11241408515078a00e416884a3007a05d405981e3058e09942ba90fc810f021404181e70072017c02785150972076c14082db05a2115411d920f1bc603a421a877502ea021c160808d01ce1e0c2b48006811b145416d82f72b79021e907828105a214546f1843502ea08eca6d8455007212e40ed84a3011200441dc8843068a4f84132827120ea05fc87140838072017c39084b905021454041808708aa2eb49c440878a2a076c16d82d10aca01f41e380870075020e01c805f0e42145425c81db0502127c16d82d10946159401e807d01060f1c01d8059053d020e140804f0a2a12e4251845504760f0c03084310e5e529410d405f809e145425c81db0502127c16d8089007a230c02f83c707860e4c02a843101ee52949c480bb28564abc29a8fbe80bf0a04251805f0e5e1bf428a803d093e230c02784b903b600e416d82d1011202140f380e906aa023407b810705620b04041810d09f64ac2086c78f1f7d041e28a83c500aa081a07bd17f22f612f47c9408d8022210c00589c104be023425e8fb081e30a1488640ab801626344e0825f037e493202fc085050212e40278515007a127c461806103ce096c26b81db00be0b6c25180ab0662004420d841d065a4e9434d81ef024210fc35e831081570a0425c804f0a2a00f424f88c300c2096c0ed82d10946484c36b80a52be608ec90787710de605d40f780aa80c314541e383c30862114c9c484110dad013e01c8281093e128c0218731009e3ee40308fb709763ef2030c4fb097e4a62027c03d021a12e4027806101e212fc3c792f908ae13e2078c0f108ae1e3c97f40f184e2485a030c199098213e422b878f262d013e027806104e21e3c07984571fb501861eb82711f5e115cb10404f8f1e3f4422b82711f4d00e6140849f0946041c03081330072013c26c8731191a0a64098848280734aa47dd929701ee0e0401c85411136002c9be845708de192c95e409782b61412027c13300c2041c140849f05a2128c044851503aa140c074830d01e21cbc1aa809726e214cc0088843013e013c09182b3175e3e74150915a8247145411d9389019e10c4091821503c1013e0308281093e0b6c16884a3026a0fdc224804e813f19f404f8037044a0f1a027c13526e203a428a815f04764e2417b8431009e109c4e084c3097a09647d6409780c20a0425180f1093e07541868503020e022404280a1026a112409c812d012d04e6140850305a202241588775057631d402a811d040104b6140849f00c2075418680a109461cbc281849905b60b4411d812d043504d609a91b6825b0fdc1c9823b01d21454af994a5086205d402782f703d604d410481d3171e12f40964135a34a12f47ce40f18502127c03081d5061a140c09982d10112096c1c1813524261b5c052855f082257cc229896f047e03c43b88431022e080a09ac2810a060b6c1688565007a01f41988011026a048421f84490882064c5f68cb2826b004428a8391007504ce14084a3008604cc95480610e1e4c3c24f86fd024d04ce14084a300861bf4030849f0e4a07bc093c1d5061a047e12d93a480c3041c140849909460224042851501c2140c03086fd023e049c95492a3230607bc2718125078e0f140f380550451049e14082d101c2128c03080430ab60014351807b0dfa049c08380850a2a1c9438791b7261e112409283c7124e0c1c3408ff51751049611d86f6823f40ec392902680c3038414084990a06041c16d82d10946018481d9039204e047c11d8405024a1bdc81e84e101de18d4144813d192a019416c8fef203e0ddc61b4125823e08ec14084a301c20184813872f0e624fbc2ad901f04b2404a08fc0e10502128c03090271ffe112428181070112021404bc515023d01861408503020e128c04480850a2a01848db92a90892025c08fc3c7078a079c02a81ec812f0a042518061020e08ec04b872f0e624fbc2ad89c0812f038420284a3236e140c1688085012e0d744689137027a4c3a04bd2a924de2704167855b0376079c001406181c20a04281810705a2128c08f823b080a025c03084e302320ea464d8b7f0cca19cc33881472c0e49f42aa9102812f047c11d82810932) (ReplayFast.packedGroup 6 0x3b400080e305a212a412889ef0736004a01ec4370fa100ce03e80ed000200cc01e82d101c6030201ec0ed095612b401f92110cb20a42019c0330002193ca7840338cf60004327816d00fa03b42ad80eb0122002c67c82e705c201e4038801d0d4601ec28a86fd02320a042a8850301c6125c00c8039005a011c01588bd03be0af405e827b09720b5c2a084e122a900b603e80a909c2054200ec07d01da03ac048800b0a2a0a041688175003a01e41bb9211006600f48bc918f01b6466200ec07d088e000403e8281003a03b404a851500160b4401180e3021e12e423184970c9e006401c802d0dfa150411e836a805b000414084970032193c00e80ed012a1454075800b05a202441f78175086e008c178829307be02dc071810f005a140c16d85650c8e0504369852528fe4dec1c680150135008e07680e305a20944254872704390076076828101c60b44075809100160fbc323800904a203342544009801614540ba843708c60bc49b483df020a03f2000c281000a000407580ed0122002c0048079088d002607680010016007402280eb0122000c0cd872b088e33e403882e705c207a40f38023241e002400788110179008e1688012803b000416884a92422111a000c4a3092e127400c8023000200e400e91852396036c8d840398032467c8bd80db2351007608984f70385000600c8f0f1e0e3c14780801d1e221c0c077864909c20aa40008cfe8047128c07580ed0122125c00c849d0a06002c03c803900463c3c7828eff1e02192438e83810a82226c77e937d08de11ac0848ed5158e09847814023894603ac0768091001601e424b8019093a010c01180eb01da024400580790226070c12286fd202900e624b80190946127400e803900870f648c24039803212ec011d17b04c645a200ecf0f09763c1200bc0c722321c7489d40138eea080a005c433065a0cc406c800b086a004c14094a50436378c00140138016101406884030a2a076c2478043000a03b401c844b00a6004c058828105a2007422a80170006018426e81190046138400d4053801610d428a805508b1010e00580050806101c28a81db01b203b422583e10072013c6868d4f034900e6076840501a2100c21a8407091e05ac0e580491fca156c11580bd2a3a000c3ff935e80170cb4198851503b60364140800501d603b401c86470086015402480b100161b5caa381190046086c00c8dbf003613841f0804f809e098c13791e2809f3c9c12c8f3a8037006c0aa8f4480170cb4140800501da010c02a80b10092011407580390c8e0cc428a81db01b2000c027949b06ee029401180190016030c210400b800a06843d880a118ea04ac25d82ab0015013e140800300860cb42d481cb02d60364198800501da03ac068803903fa191c02a80490162013c69a804505a256d419f8fab09524e643ae863306720292027c3df052a56ec02e945e80870cb4140800501d603b401c81fd01aa034416883310b52145424780d9039608dc0bb80fb0086000c03580a50e5a1a7c19c4043856a3c7a01cc5150a3210e41e28281000a0b4428a81db0a3210e407580bf091e036428a817b0072010c6ec826322f1010e3ba8077030a44a201cc17b034e01dc7814023800a0b44248849707350086075817901d9007628a8407241e100c0bb40198502140c01c8019003a0014778803d00423d6416d82d10a2a03ac78480ed012205fc76f804700aa008c43e80df04760f1a011c17f1dbe483c1a081650a923df41bc84dc8043140c7ac8ef10a2a03ac784817f1dbe0f0c1a080532aae137200fc14703e1007600e80050a060d9c0cb401d85a2006400f8515003a128c9e2824109ba03b4027955e803b00140298019003e00c428a82d104820b6c4e782b7020a007200fc1cf039a007c66f401d8ab6000c02487ff067608f40498625001a02f200cc2810066008c03e801901da007403e80ed01d600840fe804300aa012426e40438a2a11641e24019803200cc0119545003a010c0108515078a0f1c03e837300ae13741318e29009d015e28a83c71c061374027c7ff1b01010e168807d004203ac11d8515019d007600c807d008608ec00e4043804600cc00c93c5221a362c03e849d0a2a0f1c1e283712ba60c8c3ff8068804344341319100803300ec019802300fa12a400c8515055a123c21980eb01da01140688163017a57cc1e2401980fa03b400c910d04fa44da00cc2db1ae2006416880b50cc20082019c03b0046010c0ce803321a9010e011911f006701f407580ed0c8e015a011c023007606140c59190804701f4011846d0066002c281851503b6010425540338a2a00e402d802308da076c25c803304ee020495487e326fa2b0c2289294804701f413780f30a7e008c16d82d104de03cc03e8503030a0604021402384de03cc0a0807d0a2a12ac56380230082076a021c51520ce0d040b0403b8a060a0201cc0051ed64a7c28a80eb235a03b401c850303b602e40a54039830a06448968647216900d607184aa806303b4002c0390d1a00d4027803101c20a0424c85030072127c16884a30a2a029422a823b080a1bdc002855b00060b4c0d640058dee001413880ab015a11c41bb813d01e100d6027803101c20a0424c850300720b6c16884a3010a159428a803d00fa0cc4196804300764e24218877502ea)) (q (ReplayFast.packedGroup 6 0x4628a8099001e001407580ed0122002c00480df009a0054008801f007257aa00fc015000a03b400780111b0214541e283c70d1e046407580910016002406f807307de33e4000828b08ce059400f8375004600a401690f5220a096488a402d830a15247c54029804244c2011c00501d603b4048800b0012037c039801907de33e400084e1004243fc7778263221500860c281472b623d1200fcd570ee21b32008c00501d6002c004804d000204740088106802b001407580ed0122002c00480df00e600640008515002a047405c8216802b002c0048001051a000400280eb01da0244005800901be01cc00c8515003e085c00783ef0a6e028c00a82db177e0074994401f800a03ac07680910016002406f8073009a0fbc29b80010a2a14ac05b80cb02ca04dc10680f5003e074200ac00501d603b4048800b00120fbc00085470dae3e1c0c29144801f115400280eb01da0244005800907de33e40008515005a076c16b828d000a03ac0768091001600241f7851519f200b40ed82d7002a0f941ed800f2b8e037c0398019009a14dc08c843d09c20e1c0c782d105b651fc6cf834f023a04da00ac00501d603b4048800b0012037c039801907de33e4000851508aa00b400781db1d620b5c00a811902f6138401f4015800a03ac0768091001600241f7851519f211540078eb102f600d2007c00501d603b4048800b001233e41f780df0a2a00b40ed841f09be008416d887c80130a04011843700120b440078515000a03ac06b800b02e60c6c1bf803301da191c281823b000200540f383cd076608a406e8036802b14540118437001e0a04168800501d6035c0058173039a0c6c07c85030476107c0018009092e193c0458029023253c2007c2810a060b440048023086e08ec00280eb01ae00041e5801505ae0bc400c8033049a003c08c84e1007a107c01fd11d030a3d5a01ec023086e002400280eb07960bc4126828101ae0b4400a803304760064007869102da046428180ed0c5e0ecc01bcd810051003e281800100161454a51800303ce003a004c2810012008c11d800501d6035c28a82d10a06005400c8033078e079c000800b0a2a003c000800b0d1e00dc103400f801e085a019c23b000a03ac06b802b0006079c0194015886e4e549cb82ef07da1f62004c023086e08ec00280eb01ae03b4323837705e20f7c082828105a2002400a803300564e54316800c802b00040058515000a03b40758647004610dc1bb82f107be041411d82810a060b440048463092e006401c8015072d00e600084ef020d00ce000800b0a2a1cac0cd83970131008e28a80330132008c11d800501d6035c000800b007200d41e081e7007a0d64000800b0a2a00cc04c823b000a03ac06b8023007200d41e081e7045213d40b285f30ae205d401e839702921dac28f82db054e383c45c881f00a100f6000800b0a2a02641cb8229000a03b404e80eb017e17dc104820f161e051421681fb102e219401e852b08ce0acc05785c112ed00f6000820f04122c3c0a2800501d602fc005851502ca05d42b882d90a3e0b6c15340398002002c28a879503ce0ec41d0834b16b900d628a8099000a0004005802105a2125c0ba801905ae00d40c2911d01b6442201aceed1e821c44047402180420312019c0230476001407580010016145408c9557078a05ec01681db00660a2c233816502ea33443ba82d70032138409440338a2a00b40ed869101da0004005808b009208f40088206805b010404540238e5e08ec00280ed0002002c28a809900460b7c168852b08ce0d8c29084ad007e085c05784cf072e25d49554023801614540ba80990476001407580bf000215440258185043201fc107810a803b079405b81c4800f03fc1444001800a00b4011801d09ea001c00080eb01da3c247888f0d0ab6334477e8f0701de0194031826d1dfe3ba49e28f02805b008c003800128a60014786402380021a240118005005703b401a84a8804b01b4124402389ea484400e80050049007600380051e01004e00580eb073a03b2003c4f50026007403e80eb0002002c28a8cd10032008c06b89370056046434782810aa2140c01682f710fa047420482c5014e0aec00380332366152486e4033802601f40758cd1003a00ac28a80010aa2008c06b8937023200641408503005a21f4347800b05ee0b1408e84090576029c135803309c2098c8b5402b802601f4075802301ae00cc00e8cd121e600ac009807d01d6000401180d7126e00cc8c3826322e500ae28a80990032002c09e90cf01de434a011c01300fa03ac66880010c9e00cc00e80ed005600e4011951d09a60702011c0eb001603b404880df008603b4071864f012a1a5c01181710079010e21b864f05e20fb4a28838a807301f4075800b01da024406f8437000200cc009823b0032007428a86fd02321c9c9b4855b05020bc428180e3079600b401c83c7008e079c05e84b90a820914131914c8057000403e803301da00ac2ad808a807b1b4408786d2805701f4075800b01da024406f823b0a2a0f12009c033003a01f407680eb012200040058515002612ac256803f00e6134c6b88659052200ac06f81db047611e49cb803d077a067a009c033003a01f407680eb0122000400582d101c6019c25480df272e004c21b838b07da084a009c07d01d6) (q (ReplayFast.packedGroup 4 0x4c0d1849d005e57aa007c009000e00040058207000a0a0427a84ef02e20944006c02b0e610026004800726ca003400780070002002c28a8217015e0064012888505a2046a007c00726ca1bdc000800b0a2a009c10b82b90031002609280078002002c00280eb01da024400480df00e6003c255802b0e56140c00880070022001407580ed0122002c00480df00e6003c255802b0006140c0cd872b000202dc08b82888023001407580ed0122002c00480df00e6003c255802b0006140c16d819b0e5601341f78cf90a6e000428a8187003604dc1a0811d016e4ca408b816f0ac1003e00280eb0016002402680ed01220fbc67c80df0a6e000428a800f002200ec00a80a300360b4416d8ac7026e029c43e920f134e007a00ac015002200ec00280eb00160024026853700021454003840b002e154409d401780160024008803b002a0004003828b08ce04f49bc8289000a03ac076809107de483c08b801d0eea065400b4015802200ec00581a3000a03ac07680910012037c039801907de33e408c84f500d200549c780a70862269c00f84e121fe442c12c90ea803f43d477b825d2209005600280ed001600440d180690aa2046401d80eb0122002406f8073003201341f78cf90a6e145409b801501e9006e0e8818503f1005600d84e1009d) (ReplayFast.packedGroup 3 0x3b000e002400080050006079c04280eb01ae1bda002c0050002047c003400380060a02002c009016e00c2000c0090002003c00280b70a620162002c00700120a2c2338025000a0034003800501d6002c076809100f20a04004800f0516119c0128019014e04740008727093a000c0f3815301ae01bc0808c87266200441c381830042051c2a495b10825004628a83c502f6269c89281bd2212044c88d400f8516119c003800b0a2a07cc22a93790aa2102c643800502224e3c0e4935b2662004c49b843103110026003800b0a2a0024018800f03e60a0464380050222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33387 : (runProg 6 (evenMask 217) (s33387,get4 s33387 0) p33387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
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
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h60 h63 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z7078 u80 80),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4596,(R Z7514 u104 104),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6416,Z2435,Z2435⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3647,Z7209,(R (R Z163 u8 8) u36 36)⟩,⟨(R u20 Z1013 20),Z4955,Z7628,(R u20 Z1013 20)⟩,⟨(R Z1786 u36 36),(R (R Z5801 u63 63) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2614 113),Z6576,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3881,(R Z7324 u104 104),Z459⟩,⟨(R u20 Z1208 20),(R (R Z5114 u63 63) u127 127),Z7761,(R u20 Z1208 20)⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2842 64),(R (R Z6781 u80 80) u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z567,(R (R Z4251 u63 63) u127 127),(R (R Z7427 u80 80) u88 88),Z567⟩,⟨Z1407,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1407,Z1407⟩,⟨Z2272,(R Z6246 u88 88),Z2272,Z2272⟩,⟨(R u60 Z3055 60),Z6864,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,Z7104,(R u65 Z28 65)⟩,⟨(R Z802 u8 8),(R Z4644 u103 103),Z7534,(R Z802 u8 8)⟩,⟨(R u93 Z1536 93),Z5645,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),(R Z6454 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3696,(R Z7235 u88 88),(R Z270 u8 8)⟩,⟨Z1107,Z4989,(R Z7653 u88 88),Z1107⟩,⟨(R u100 Z1860 100),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2731,(R Z6623 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z495,Z4104,Z7346,Z495⟩,⟨Z1307,(R (R Z5147 u63 63) u127 127),Z7833,Z1307⟩,⟨Z2159,Z6082,Z2159,Z2159⟩,⟨(R u64 Z2858 64),Z6799,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z584,Z4362,(R (R Z7445 u80 80) u104 104),Z584⟩,⟨(R u60 Z1423 60),(R (R Z5453 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2312 45),(R Z6299 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3072 60),(R Z6942 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,Z7165,(R u65 Z63 65)⟩,⟨Z934,(R (R Z4692 u63 63) u127 127),Z7554,Z934⟩,⟨(R u64 Z1621 64),Z5693,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2522,(R Z6486 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z314,Z3733,Z7280,Z314⟩,⟨(R Z1143 u88 88),(R Z5029 u103 103),(R Z7679 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R (R Z5865 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2773,Z6676,Z2773,Z2773⟩⟩,⟨⟨Z512,Z4148,Z7385,Z512⟩,⟨Z1347,(R (R Z5192 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨(R u60 Z2947 60),(R Z6818 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4446,(R Z7470 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5502 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2329,(R Z6328 u80 80),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6980 u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,(R Z7191 u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z994 20),Z4909,Z7582,(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5734,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6535,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3821,(R Z7305 u80 80),(R u72 Z380 72)⟩,⟨Z1186,Z5061,(R Z7709 u104 104),Z1186⟩,⟨Z1983,(R Z6000 u104 104),Z1983,Z1983⟩,⟨Z2803,Z6757,Z2803,Z2803⟩⟩,⟨⟨Z547,(R (R Z4187 u63 63) u127 127),(R Z7408 u80 80),Z547⟩,⟨Z1380,Z5253,Z1380,Z1380⟩,⟨Z2240,(R Z6188 u88 88),Z2240,Z2240⟩,⟨(R Z2995 u124 124),Z6835,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4520,Z7496,(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z5552,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6368,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z7025,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z7084,(R u1 Z8 1)⟩,⟨Z778,Z4604,Z7518,Z778⟩,⟨(R u29 Z1508 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u64 Z2455 64),Z6424,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3672,(R Z7215 u88 88),(R u100 (R u72 Z180 72) 100)⟩,⟨(R u29 Z1057 29),Z4966,(R Z7636 u88 88),(R u29 Z1057 29)⟩,⟨(R u100 Z1799 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2628,Z6584,Z2628,Z2628⟩⟩,⟨⟨Z474,Z4054,(R Z7332 u88 88),Z474⟩,⟨Z1216,Z5122,Z7789,Z1216⟩,⟨(R u109 Z2115 109),(R Z6056 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,(R (R Z6785 u80 80) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z572,Z4327,(R (R Z7431 u80 80) u88 88),Z572⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨Z2281,Z6260,Z2281,Z2281⟩,⟨(R u60 Z3060 60),Z6876,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R Z7113 u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4655,(R Z7540 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5657,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3710,Z7241,(R u72 Z276 72)⟩,⟨Z1116,(R (R Z5001 u63 63) u127 127),(R (R Z7661 u88 88) u104 104),Z1116⟩,⟨(R (R u100 Z1867 100) u104 104),Z5841,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2750,Z6636,Z2750,Z2750⟩⟩,⟨⟨Z499,(R (R Z4118 u63 63) u127 127),Z7351,Z499⟩,⟨Z1329,(R Z5168 u103 103),Z7844,Z1329⟩,⟨Z2175,Z6092,Z2175,Z2175⟩,⟨(R (R Z2888 u88 88) u128 128),Z6803,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z590,(R (R Z4367 u63 63) u127 127),(R Z7449 u80 80),Z590⟩,⟨(R u20 Z1427 20),(R (R Z5463 u63 63) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2316 109),(R Z6309 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6950,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R Z7176 u88 88),(R u65 Z67 65)⟩,⟨Z962,(R (R Z4706 u63 63) u127 127),(R Z7567 u88 88),Z962⟩,⟨(R u64 Z1626 64),(R (R Z5704 u63 63) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2528 49),Z6500,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3756,Z7290,(R Z322 u8 8)⟩,⟨(R Z1147 u88 88),(R (R (R Z5035 u63 63) u103 103) u127 127),Z7691,(R Z1147 u88 88)⟩,⟨Z1949,Z5974,Z1949,Z1949⟩,⟨Z2777,Z6692,Z2777,Z2777⟩⟩,⟨⟨Z522,(R Z4160 u103 103),Z7393,Z522⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨(R u60 Z2959 60),(R Z6822 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4455,(R Z7477 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5517,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),(R Z6340 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6987,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R Z7195 u80 80),(R u65 Z116 65)⟩,⟨(R u20 Z998 20),Z4916,Z7599,(R u20 Z998 20)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6542,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3854,Z7310,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1192,Z5067,Z7716,Z1192⟩,⟨Z1999,Z6008,Z1999,Z1999⟩,⟨Z2810,(R Z6764 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z555,Z4211,(R Z7413 u80 80),Z555⟩,⟨Z1384,(R Z5260 u103 103),Z1384,Z1384⟩,⟨(R u60 Z2245 60),(R Z6202 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3007 60),Z6845,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z722,Z4531,(R Z7501 u88 88),Z722⟩,⟨(R u93 Z1491 93),(R Z5559 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6380,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3361,Z7054,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7088,(R u65 Z20 65)⟩,⟨Z784,(R (R Z4618 u63 63) u127 127),(R Z7523 u104 104),Z784⟩,⟨(R u93 Z1528 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6432,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,Z7224,(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4977,(R Z7640 u88 88),(R u93 Z1082 93)⟩,⟨(R u100 Z1846 100),(R Z5817 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2666 100),(R Z6604 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z481,Z4078,(R Z7337 u88 88),Z481⟩,⟨(R u29 Z1261 29),Z5133,(R Z7805 u104 104),(R u29 Z1261 29)⟩,⟨Z2133,Z6066,Z2133,Z2133⟩,⟨Z2850,(R Z6789 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z576,(R Z4340 u103 103),(R (R Z7436 u80 80) u104 104),Z576⟩,⟨(R u20 Z1415 20),(R (R Z5306 u63 63) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2297 45),Z6272,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6933 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,Z7122,(R u1 Z37 1)⟩,⟨Z883,Z4667,(R Z7544 u104 104),Z883⟩,⟨(R u93 Z1580 93),Z5674,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z6470 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3716,Z7251,(R u72 Z285 72)⟩,⟨Z1127,Z5007,(R (R Z7665 u88 88) u104 104),Z1127⟩,⟨(R u45 Z1879 45),Z5848,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2762,Z6654,Z2762,Z2762⟩⟩,⟨⟨Z503,Z4124,Z7366,Z503⟩,⟨Z1333,Z5174,Z1333,Z1333⟩,⟨Z2181,Z6114,Z2181,Z2181⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6809,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z599,Z4388,(R Z7456 u80 80),Z599⟩,⟨(R u60 Z1432 60),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),(R Z6314 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3169 64),(R Z6959 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R Z7180 u104 104),(R u65 Z71 65)⟩,⟨(R Z984 u84 84),(R (R Z4718 u63 63) u127 127),(R Z7571 u88 88),(R Z984 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5721,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2550 113),Z6510,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3763,(R Z7296 u80 80),(R u72 Z328 72)⟩,⟨Z1155,Z5042,Z7698,Z1155⟩,⟨Z1968,(R Z5982 u88 88),Z1968,Z1968⟩,⟨Z2781,Z6737,Z2781,Z2781⟩⟩,⟨⟨Z536,Z4171,(R Z7400 u80 80),Z536⟩,⟨Z1357,(R Z5227 u103 103),Z1357,Z1357⟩,⟨Z2223,Z6155,Z2223,Z2223⟩,⟨Z2978,(R Z6826 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z671,(R (R Z4467 u63 63) u127 127),(R Z7486 u80 80),Z671⟩,⟨(R u29 Z1476 29),Z5527,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z6352,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z6998,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7199 u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z1002 20),Z4924,(R Z7607 u104 104),(R u20 Z1002 20)⟩,⟨(R Z1736 u36 36),Z5748,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2589 49),Z6550,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z7314,(R u1 Z408 1)⟩,⟨(R Z1196 u88 88),(R (R Z5072 u63 63) u127 127),Z7725,(R Z1196 u88 88)⟩,⟨Z2038,Z6016,Z2038,Z2038⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6771 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z559,(R Z4224 u103 103),(R Z7418 u80 80),Z559⟩,⟨Z1391,(R (R Z5267 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u60 Z2252 60),Z6214,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6854,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z742,Z4548,(R Z7505 u88 88),Z742⟩,⟨(R u93 Z1495 93),Z5567,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6394,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3384,Z7064,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7093,(R u65 Z24 65)⟩,⟨Z793,(R Z4631 u103 103),Z7528,Z793⟩,⟨(R u93 Z1532 93),Z5633,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6443,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3689,(R (R Z7230 u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1096,Z4982,(R Z7647 u88 88),Z1096⟩,⟨(R u100 Z1853 100),(R Z5823 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2713 113),(R Z6612 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,(R Z4092 u103 103),(R Z7341 u88 88),Z488⟩,⟨(R u93 Z1287 93),Z5141,(R Z7810 u104 104),(R u93 Z1287 93)⟩,⟨Z2152,Z6074,Z2152,Z2152⟩,⟨(R u64 Z2854 64),(R Z6794 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z580,Z4347,(R Z7440 u80 80),Z580⟩,⟨Z1419,(R Z5423 u103 103),Z1419,Z1419⟩,⟨(R u45 Z2302 45),Z6282,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3068 60),(R Z6937 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,Z7139,(R u1 Z42 1)⟩,⟨(R Z930 u84 84),Z4674,Z7549,(R Z930 u84 84)⟩,⟨(R u93 Z1591 93),(R Z5685 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z6478 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3724,(R Z7265 u104 104),(R u72 Z289 72)⟩,⟨Z1139,(R Z5021 u103 103),(R Z7673 u88 88),Z1139⟩,⟨Z1924,(R (R Z5856 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨Z508,Z4138,(R Z7373 u104 104),Z508⟩,⟨Z1343,Z5181,Z1343,Z1343⟩,⟨Z2185,(R Z6122 u88 88),Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z6813,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z607,(R (R Z4418 u63 63) u127 127),(R (R Z7463 u80 80) u104 104),Z607⟩,⟨Z1445,Z5497,Z1445,Z1445⟩,⟨(R u109 Z2324 109),(R Z6321 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3207 u128 128),(R (R Z6974 u88 88) u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7185,(R u1 Z91 1)⟩,⟨(R u20 Z990 20),(R (R Z4731 u63 63) u127 127),(R Z7575 u88 88),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5728 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6524,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3811,(R Z7301 u80 80),(R u72 Z334 72)⟩,⟨Z1169,(R (R Z5053 u63 63) u127 127),Z7703,Z1169⟩,⟨(R Z1973 u104 104),Z5992,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2785,(R Z6752 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z543,Z4176,(R Z7404 u80 80),Z543⟩,⟨Z1368,Z5245,Z1368,Z1368⟩,⟨Z2236,(R Z6174 u80 80),Z2236,Z2236⟩,⟨Z2990,(R Z6831 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z694,Z4507,Z7492,Z694⟩,⟨(R u29 Z1483 29),Z5538,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,(R Z7011 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7204,(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),Z4931,Z7618,(R u20 Z1006 20)⟩,⟨(R u100 Z1753 100),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2604 113),Z6558,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7318,(R u65 Z441 65)⟩,⟨(R u20 Z1202 20),Z5104,(R Z7745 u104 104),(R u20 Z1202 20)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6030,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6776,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z563,Z4240,(R (R Z7423 u80 80) u88 88),Z563⟩,⟨Z1395,Z5283,Z1395,Z1395⟩,⟨(R u60 Z2261 60),(R Z6234 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6859 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z748,(R Z4590 u103 103),(R Z7509 u88 88),Z748⟩,⟨(R u93 Z1499 93),Z5573,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6408,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,(R (R Z7070 u80 80) u88 88),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R Z7080 u80 80),(R u1 Z4 1)⟩,⟨(R Z773 u80 80),Z4599,Z7515,(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2452 64),(R Z6418 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u72 Z172 72),Z3649,Z7210,(R u72 Z172 72)⟩,⟨(R u20 Z1015 20),Z4957,(R Z7633 u88 88),(R u20 Z1015 20)⟩,⟨(R Z1787 u36 36),(R (R Z5806 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z465,Z3946,Z7326,Z465⟩,⟨Z1210,Z5116,Z7777,Z1210⟩,⟨(R u45 Z2089 45),Z6050,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2843,(R Z6782 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z569,(R (R Z4252 u63 63) u127 127),(R (R Z7428 u80 80) u88 88),Z569⟩,⟨Z1408,Z5294,Z1408,Z1408⟩,⟨(R u100 Z2273 100),Z6254,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6865,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z7105,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4646 u63 63) u103 103) u127 127),Z7535,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5646 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6456 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3706,(R Z7236 u88 88),(R Z271 u8 8)⟩,⟨Z1108,(R (R Z4990 u63 63) u127 127),(R Z7654 u88 88),Z1108⟩,⟨(R u100 Z1864 100),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2734,(R Z6624 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z496,Z4106,Z7347,Z496⟩,⟨Z1316,(R Z5157 u103 103),Z7834,Z1316⟩,⟨Z2160,Z6084,Z2160,Z2160⟩,⟨Z2859,Z6800,Z2859,Z2859⟩⟩,⟨⟨Z585,Z4363,(R Z7446 u80 80),Z585⟩,⟨(R u20 Z1424 20),Z5455,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2313 109),(R (R Z6302 u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3076 60),(R Z6944 u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,Z7168,(R u65 Z64 65)⟩,⟨Z936,Z4702,Z7555,Z936⟩,⟨Z1623,Z5694,Z1623,Z1623⟩,⟨(R u49 Z2523 49),(R Z6488 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z317,Z3735,Z7281,Z317⟩,⟨(R Z1144 u88 88),(R Z5030 u103 103),(R Z7680 u88 88),(R Z1144 u88 88)⟩,⟨Z1945,(R (R Z5868 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2774,Z6680,Z2774,Z2774⟩⟩,⟨⟨Z513,Z4155,Z7386,Z513⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨Z2197,Z6136,Z2197,Z2197⟩,⟨(R u60 Z2950 60),(R Z6819 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4450,(R Z7472 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5505 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R Z6330 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6982,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R Z7192 u80 80),(R u1 Z103 1)⟩,⟨(R u20 Z995 20),Z4910,Z7583,(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6536,Z2574,Z2574⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3823,Z7307,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1187,Z5062,(R Z7710 u104 104),Z1187⟩,⟨Z1984,Z6002,Z1984,Z1984⟩,⟨Z2806,Z6759,Z2806,Z2806⟩⟩,⟨⟨Z550,(R (R Z4188 u63 63) u127 127),(R Z7409 u80 80),Z550⟩,⟨Z1381,Z5254,Z1381,Z1381⟩,⟨Z2241,Z6191,Z2241,Z2241⟩,⟨(R Z2996 u124 124),Z6836,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4523 u103 103),Z7497,(R Z719 u80 80)⟩,⟨(R u93 Z1488 93),Z5553,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R Z6370 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,Z7028,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,Z7085,(R u1 Z12 1)⟩,⟨Z780,Z4608,Z7519,Z780⟩,⟨(R u29 Z1509 29),Z5601,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2457,Z6426,Z2457,Z2457⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3674,Z7217,(R u100 (R u72 Z185 72) 100)⟩,⟨(R u93 Z1070 93),Z4968,(R Z7637 u88 88),(R u93 Z1070 93)⟩,⟨(R u100 Z1800 100),Z5812,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u60 (R u20 Z2643 20) 60),Z6588,(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨Z475,Z4056,(R Z7334 u88 88),Z475⟩,⟨(R u20 Z1219 20),Z5125,(R Z7798 u104 104),(R u20 Z1219 20)⟩,⟨(R u109 Z2116 109),Z6059,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,(R Z6786 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z573,Z4334,(R (R Z7432 u80 80) u88 88),Z573⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R u100 Z2283 100),(R Z6262 u104 104),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u60 Z3061 60),Z6879,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R Z7114 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4658,(R Z7541 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5658,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3712,Z7243,(R u72 Z277 72)⟩,⟨Z1117,(R Z5004 u103 103),(R (R Z7662 u88 88) u104 104),Z1117⟩,⟨(R (R u100 Z1869 100) u104 104),Z5843,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2754,Z6640,Z2754,Z2754⟩⟩,⟨⟨Z500,(R (R Z4119 u63 63) u127 127),Z7360,Z500⟩,⟨Z1330,(R (R (R Z5171 u63 63) u103 103) u127 127),Z7846,Z1330⟩,⟨Z2176,Z6095,Z2176,Z2176⟩,⟨(R (R Z2889 u88 88) u104 104),Z6804,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z591,(R (R Z4368 u63 63) u127 127),(R Z7451 u80 80),Z591⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5476,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2317 109),(R Z6310 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6951 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7177,(R u65 Z68 65)⟩,⟨Z979,(R (R Z4707 u63 63) u127 127),(R Z7568 u88 88),Z979⟩,⟨Z1627,(R (R Z5707 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u49 Z2530 49),(R Z6502 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3758,(R Z7293 u80 80),(R Z323 u8 8)⟩,⟨Z1148,Z5036,Z7692,Z1148⟩,⟨Z1957,Z5976,Z1957,Z1957⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨Z531,Z4162,Z7395,Z531⟩,⟨Z1354,Z5220,Z1354,Z1354⟩,⟨Z2211,Z6150,Z2211,Z2211⟩,⟨(R u60 Z2961 60),(R Z6823 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R Z7479 u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),Z5519,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),(R Z6342 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6989,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7196 u80 80),(R u65 Z117 65)⟩,⟨(R u20 Z999 20),Z4917,Z7600,(R u20 Z999 20)⟩,⟨(R Z1733 u36 36),(R (R Z5742 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z6544,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3856,Z7311,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1193,Z5068,Z7718,Z1193⟩,⟨Z2001,Z6010,Z2001,Z2001⟩,⟨(R Z2812 u63 63),(R Z6767 u88 88),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z556,Z4212,(R Z7414 u80 80),Z556⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨Z2246,(R Z6204 u104 104),Z2246,Z2246⟩,⟨(R u60 Z3009 60),(R Z6848 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z724,Z4535,(R Z7502 u88 88),Z724⟩,⟨(R u93 Z1492 93),(R Z5560 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6382,Z2382,Z2382⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7089,(R u65 Z21 65)⟩,⟨Z787,(R (R Z4619 u63 63) u127 127),Z7524,Z787⟩,⟨(R u93 Z1529 93),Z5618,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6434,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R Z7227 u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R Z4978 u63 63) u127 127),(R Z7641 u88 88),(R u93 Z1083 93)⟩,⟨(R u100 Z1847 100),(R Z5818 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6606 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z483,Z4080,(R Z7338 u88 88),Z483⟩,⟨Z1278,(R (R Z5137 u63 63) u127 127),(R Z7806 u104 104),Z1278⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨(R u64 Z2851 64),(R Z6790 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z577,Z4342,(R Z7437 u80 80),Z577⟩,⟨Z1416,Z5308,Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6274,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z6934 u80 80) u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z7123,(R u1 Z38 1)⟩,⟨(R u20 Z894 20),Z4668,Z7546,(R u20 Z894 20)⟩,⟨(R u93 Z1581 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z6472 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3718,Z7254,(R u72 Z286 72)⟩,⟨Z1128,Z5008,(R Z7668 u88 88),Z1128⟩,⟨(R u109 Z1905 109),(R (R Z5849 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z6656,Z2763,Z2763⟩⟩,⟨⟨Z504,Z4130,Z7368,Z504⟩,⟨Z1335,Z5176,Z1335,Z1335⟩,⟨Z2182,Z6116,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R Z6810 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z601,(R Z4392 u103 103),(R Z7457 u80 80),Z601⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5490,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2321 109),(R Z6315 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z6965,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z7181,Z88⟩,⟨(R Z985 u84 84),(R (R Z4719 u63 63) u127 127),(R Z7572 u88 88),(R Z985 u84 84)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5724 u63 63) u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2551 113),Z6512,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3765,(R Z7298 u80 80),(R u72 Z329 72)⟩,⟨Z1158,(R (R Z5046 u63 63) u127 127),Z7699,Z1158⟩,⟨Z1969,(R Z5984 u88 88),Z1969,Z1969⟩,⟨Z2782,Z6748,Z2782,Z2782⟩⟩,⟨⟨Z539,Z4172,(R Z7401 u80 80),Z539⟩,⟨Z1358,Z5231,Z1358,Z1358⟩,⟨Z2224,Z6156,Z2224,Z2224⟩,⟨Z2979,(R Z6827 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z682,(R (R Z4468 u63 63) u127 127),(R Z7489 u88 88),Z682⟩,⟨(R u29 Z1477 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),(R Z6354 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,Z7003,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z7200 u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z1003 20),Z4926,(R Z7610 u104 104),(R u20 Z1003 20)⟩,⟨(R u100 Z1749 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3868,Z7315,(R u1 Z420 1)⟩,⟨(R Z1197 u88 88),Z5100,Z7728,(R Z1197 u88 88)⟩,⟨Z2044,Z6020,Z2044,Z2044⟩,⟨(R Z2835 u127 127),Z6772,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z560,Z4227,(R Z7419 u80 80),Z560⟩,⟨Z1392,Z5279,Z1392,Z1392⟩,⟨(R u60 Z2254 60),Z6216,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6856 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z745,(R (R Z4550 u63 63) u127 127),(R Z7506 u88 88),Z745⟩,⟨(R u93 Z1496 93),Z5568,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R Z6402 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3385,Z7066,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7095 u88 88),(R u65 Z25 65)⟩,⟨Z796,(R Z4633 u103 103),(R Z7531 u104 104),Z796⟩,⟨(R u93 Z1533 93),Z5636,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6444,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,Z3690,(R Z7232 u88 88),Z244⟩,⟨Z1098,(R Z4983 u103 103),(R Z7649 u88 88),Z1098⟩,⟨(R u100 Z1854 100),(R Z5824 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2714 113),(R Z6616 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z4094,Z7343,Z489⟩,⟨(R u93 Z1292 93),Z5142,(R Z7813 u104 104),(R u93 Z1292 93)⟩,⟨Z2156,Z6076,Z2156,Z2156⟩,⟨(R u64 Z2855 64),Z6795,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z581,Z4350,(R Z7441 u80 80),Z581⟩,⟨(R u60 Z1420 60),Z5429,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2303 45),Z6284,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z6938 u80 80) u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R Z7146 u104 104),(R u1 Z44 1)⟩,⟨(R Z931 u84 84),Z4676,Z7550,(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R Z6480 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,Z3725,(R Z7266 u104 104),Z291⟩,⟨Z1140,Z5022,(R Z7674 u88 88),Z1140⟩,⟨Z1936,(R (R Z5859 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2770,Z6666,Z2770,Z2770⟩⟩,⟨⟨Z509,Z4140,(R Z7375 u104 104),Z509⟩,⟨Z1344,(R (R Z5182 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2186,(R Z6124 u88 88),Z2186,Z2186⟩,⟨(R u113 Z2933 113),Z6814,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z611,Z4427,(R (R Z7464 u80 80) u104 104),Z611⟩,⟨Z1451,(R (R Z5498 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6322 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3208 u128 128),(R Z6976 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R Z7188 u80 80),(R u1 Z92 1)⟩,⟨(R u20 Z991 20),(R (R Z4732 u63 63) u127 127),(R Z7576 u88 88),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6527,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3813,(R Z7302 u80 80),Z340⟩,⟨Z1170,(R (R Z5056 u63 63) u127 127),(R Z7706 u104 104),Z1170⟩,⟨(R Z1974 u104 104),Z5994,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,Z6753,Z2786,Z2786⟩⟩,⟨⟨Z544,Z4182,(R Z7405 u80 80),Z544⟩,⟨Z1369,(R (R Z5246 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2237,Z6182,Z2237,Z2237⟩,⟨Z2991,Z6832,Z2991,Z2991⟩⟩,⟨⟨Z695,(R (R Z4510 u63 63) u127 127),(R Z7493 u104 104),Z695⟩,⟨(R u93 Z1484 93),Z5540,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z6359,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,(R Z7013 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3642,Z7206,Z139⟩,⟨(R u20 Z1007 20),Z4932,Z7620,(R u20 Z1007 20)⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6560,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7320 u88 88),(R u65 Z446 65)⟩,⟨Z1203,Z5108,Z7754,Z1203⟩,⟨(R Z2054 u8 8),Z6032,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6777,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z564,Z4246,(R (R Z7424 u80 80) u88 88),Z564⟩,⟨Z1396,(R (R Z5284 u63 63) u127 127),Z1396,Z1396⟩,⟨(R Z2264 u36 36),(R Z6235 u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3051 u127 127),(R Z6860 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z750,(R Z4592 u103 103),(R Z7510 u88 88),Z750⟩,⟨Z1500,(R (R Z5576 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6410,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3417,(R Z7071 u80 80),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,Z7082,(R u1 Z5 1)⟩,⟨(R Z774 u80 80),Z4600,Z7516,(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z5587,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2453,(R Z6420 u104 104),Z2453,Z2453⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3651,Z7211,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1042,Z4964,(R Z7634 u88 88),Z1042⟩,⟨(R Z1788 u36 36),Z5807,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2616 113),Z6580,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z4050,Z7328,Z471⟩,⟨(R u20 Z1212 20),Z5118,Z7782,(R u20 Z1212 20)⟩,⟨Z2107,Z6052,Z2107,Z2107⟩,⟨Z2844,(R Z6783 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z570,Z4314,(R (R Z7429 u80 80) u88 88),Z570⟩,⟨Z1409,Z5296,Z1409,Z1409⟩,⟨(R u100 Z2277 100),Z6255,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6869,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7107 u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7537,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z6458 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3707,Z7238,(R Z273 u8 8)⟩,⟨Z1111,Z4991,(R Z7655 u88 88),Z1111⟩,⟨(R (R u100 Z1865 100) u104 104),Z5838,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2748,Z6630,Z2748,Z2748⟩⟩,⟨⟨Z497,Z4108,Z7348,Z497⟩,⟨Z1327,Z5158,Z7835,Z1327⟩,⟨Z2162,Z6086,Z2162,Z2162⟩,⟨(R u64 Z2860 64),Z6801,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z588,Z4364,(R Z7447 u80 80),Z588⟩,⟨Z1425,Z5460,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R Z6306 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6947 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R Z7173 u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z941 20),Z4703,Z7559,(R u20 Z941 20)⟩,⟨(R u64 Z1624 64),(R (R Z5697 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2525 49),Z6494,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z320,Z3737,Z7284,Z320⟩,⟨(R Z1145 u88 88),(R Z5031 u103 103),(R Z7683 u88 88),(R Z1145 u88 88)⟩,⟨Z1946,(R (R Z5871 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2775,Z6682,Z2775,Z2775⟩⟩,⟨⟨Z518,Z4156,Z7388,Z518⟩,⟨Z1349,Z5211,Z1349,Z1349⟩,⟨Z2198,(R Z6140 u104 104),Z2198,Z2198⟩,⟨Z2952,(R Z6820 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4451,(R Z7474 u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5508 u63 63) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6334 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3280 64),(R Z6984 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z7193 u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z996 20),Z4912,Z7584,(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5737 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6538 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3824,(R Z7308 u88 88),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1190,Z5064,Z7712,Z1190⟩,⟨Z1987,Z6004,Z1987,Z1987⟩,⟨(R Z2808 u63 63),Z6760,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z551,Z4195,(R (R Z7411 u80 80) u88 88),Z551⟩,⟨Z1382,(R (R Z5257 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z6837,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4524 u103 103),Z7498,(R Z720 u80 80)⟩,⟨(R u93 Z1489 93),Z5555,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6374,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3353,Z7029,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7086,(R u1 Z18 1)⟩,⟨Z781,Z4615,Z7520,Z781⟩,⟨(R u29 Z1510 29),Z5603,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6428,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,Z7221,(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4970,(R Z7638 u88 88),(R u93 Z1076 93)⟩,⟨(R u100 Z1801 100),(R (R Z5813 u63 63) u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6592,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z476,Z4062,(R (R Z7335 u88 88) u104 104),Z476⟩,⟨Z1254,(R (R Z5126 u63 63) u127 127),(R Z7803 u104 104),Z1254⟩,⟨(R u109 Z2121 109),Z6062,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2848 64),(R Z6787 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z574,Z4336,(R Z7434 u80 80),Z574⟩,⟨Z1413,Z5301,Z1413,Z1413⟩,⟨(R u100 Z2286 100),Z6266,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u60 Z3062 60),Z6926,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z35,Z3510,(R Z7116 u88 88),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4659,(R Z7542 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5659,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R Z6466 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3713,Z7245,Z282⟩,⟨Z1119,Z5005,(R (R Z7663 u88 88) u104 104),Z1119⟩,⟨(R (R u100 Z1870 100) u104 104),Z5845,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2755,Z6644,Z2755,Z2755⟩⟩,⟨⟨Z501,(R (R Z4120 u63 63) u127 127),(R Z7362 u104 104),Z501⟩,⟨Z1331,Z5172,Z1331,Z1331⟩,⟨Z2177,Z6096,Z2177,Z2177⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6806 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z593,Z4370,(R (R Z7453 u80 80) u104 104),Z593⟩,⟨(R u60 Z1429 60),Z5477,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),(R Z6311 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6953,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7178,(R u65 Z69 65)⟩,⟨Z980,(R (R Z4708 u63 63) u127 127),(R Z7569 u88 88),Z980⟩,⟨(R (R Z1653 u80 80) u88 88),Z5718,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6504 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z324 u8 8),Z3759,(R Z7294 u80 80),(R Z324 u8 8)⟩,⟨Z1151,Z5037,Z7694,Z1151⟩,⟨Z1960,Z5978,Z1960,Z1960⟩,⟨Z2779,Z6704,Z2779,Z2779⟩⟩,⟨⟨Z533,Z4164,(R Z7398 u80 80),Z533⟩,⟨Z1355,(R (R Z5221 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2212,Z6152,Z2212,Z2212⟩,⟨(R u60 Z2962 60),(R Z6824 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4463,(R Z7481 u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R Z6344 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3284 64),Z6990,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7197 u80 80),(R u65 Z118 65)⟩,⟨(R u20 Z1000 20),Z4919,Z7603,(R u20 Z1000 20)⟩,⟨(R Z1734 u36 36),Z5743,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2587 49),Z6546,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3858,(R Z7312 u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1194,Z5069,Z7719,Z1194⟩,⟨Z2032,Z6012,Z2032,Z2032⟩,⟨Z2817,Z6768,Z2817,Z2817⟩⟩,⟨⟨Z557,Z4219,(R (R Z7415 u80 80) u104 104),Z557⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨(R u60 Z2248 60),Z6210,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3025 u63 63),Z6849,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z729,Z4536,(R Z7503 u88 88),Z729⟩,⟨(R u93 Z1493 93),(R Z5562 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6386,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3375,(R Z7056 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7090,(R u65 Z22 65)⟩,⟨Z789,(R (R Z4620 u63 63) u127 127),Z7525,Z789⟩,⟨(R u93 Z1530 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6436,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R Z7228 u88 88),(R u65 Z227 65)⟩,⟨Z1091,Z4979,(R (R Z7644 u88 88) u104 104),Z1091⟩,⟨(R u100 Z1848 100),(R Z5819 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2682 49),(R Z6608 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z485,Z4087,(R Z7339 u88 88),Z485⟩,⟨(R u93 Z1281 93),Z5139,(R Z7808 u104 104),(R u93 Z1281 93)⟩,⟨Z2150,(R Z6070 u104 104),Z2150,Z2150⟩,⟨Z2852,(R Z6791 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z578,Z4343,(R Z7438 u80 80),Z578⟩,⟨(R u60 Z1417 60),(R (R Z5309 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2300 45),Z6278,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3066 60),(R Z6935 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,Z7124,(R u1 Z39 1)⟩,⟨Z908,(R (R Z4671 u63 63) u127 127),Z7547,Z908⟩,⟨(R u93 Z1582 93),(R Z5682 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R Z6474 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3719,(R Z7257 u104 104),(R u72 Z287 72)⟩,⟨Z1131,Z5010,(R Z7669 u88 88),Z1131⟩,⟨(R u109 Z1906 109),(R (R Z5852 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z6658,Z2764,Z2764⟩⟩,⟨⟨Z506,Z4132,(R Z7370 u104 104),Z506⟩,⟨Z1336,(R (R Z5177 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2183,Z6118,Z2183,Z2183⟩,⟨(R u113 Z2921 113),Z6811,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,Z4403,(R Z7459 u80 80),Z605⟩,⟨Z1440,(R (R Z5493 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R (R Z6318 u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3205 u128 128),(R Z6971 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7183,(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R (R Z4720 u63 63) u127 127),(R Z7573 u88 88),(R Z986 u84 84)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5726 u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2552 113),Z6516,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3767,(R (R Z7299 u80 80) u104 104),(R u72 Z331 72)⟩,⟨Z1160,(R (R Z5050 u63 63) u127 127),Z7700,Z1160⟩,⟨(R Z1971 u104 104),Z5986,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2783,(R Z6749 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z541,Z4174,(R Z7402 u80 80),Z541⟩,⟨Z1359,(R (R Z5234 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2225,Z6160,Z2225,Z2225⟩,⟨Z2982,Z6829,Z2982,Z2982⟩⟩,⟨⟨Z692,Z4487,Z7490,Z692⟩,⟨(R u29 Z1479 29),Z5533,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2339 45),(R Z6355 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,(R Z7009 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7202,(R u65 Z128 65)⟩,⟨(R u20 Z1004 20),Z4928,Z7612,(R u20 Z1004 20)⟩,⟨(R u100 Z1750 100),(R (R Z5752 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2602 113),Z6554,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7316,(R u65 Z434 65)⟩,⟨(R Z1198 u88 88),(R (R Z5101 u63 63) u127 127),Z7735,(R Z1198 u88 88)⟩,⟨(R Z2051 u36 36),Z6022,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2836 u103 103),Z6774,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z561,Z4235,(R Z7420 u80 80),Z561⟩,⟨Z1393,Z5280,Z1393,Z1393⟩,⟨Z2255,Z6220,Z2255,Z2255⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6857 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z746,(R (R Z4551 u63 63) u127 127),(R Z7507 u88 88),Z746⟩,⟨(R u93 Z1497 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z6403 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3386,(R Z7068 u80 80),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7100,(R u65 Z26 65)⟩,⟨(R Z798 u8 8),(R Z4636 u103 103),Z7532,(R Z798 u8 8)⟩,⟨(R u93 Z1534 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2499 49),(R Z6450 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3691,(R Z7233 u88 88),Z247⟩,⟨Z1099,Z4985,(R Z7650 u88 88),Z1099⟩,⟨(R u100 Z1858 100),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2719 113),(R Z6618 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z4096,Z7344,Z491⟩,⟨(R u93 Z1293 93),Z5143,Z7823,(R u93 Z1293 93)⟩,⟨Z2157,Z6078,Z2157,Z2157⟩,⟨Z2856,Z6797,Z2856,Z2856⟩⟩,⟨⟨Z582,Z4351,(R Z7442 u80 80),Z582⟩,⟨(R u20 Z1421 20),Z5436,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2304 45),(R Z6294 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6940 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,Z7159,(R u1 Z45 1)⟩,⟨(R Z932 u84 84),(R (R Z4690 u63 63) u127 127),Z7552,(R Z932 u84 84)⟩,⟨(R Z1604 u127 127),Z5688,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2520 113),(R Z6482 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z298,Z3729,(R Z7268 u104 104),Z298⟩,⟨Z1141,Z5027,(R Z7675 u88 88),Z1141⟩,⟨Z1937,(R (R Z5862 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2771,Z6668,Z2771,Z2771⟩⟩,⟨⟨Z510,Z4146,Z7379,Z510⟩,⟨Z1345,(R (R Z5186 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨Z2942,Z6815,Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),(R Z4440 u103 103),(R (R Z7466 u80 80) u104 104),(R Z612 u80 80)⟩,⟨(R Z1460 u84 84),Z5499,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2326 109),(R Z6323 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,(R Z6977 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,(R Z7189 u80 80),(R u1 Z99 1)⟩,⟨(R u20 Z992 20),Z4904,Z7579,(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5732,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6528,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3816,(R Z7303 u80 80),Z343⟩,⟨Z1172,Z5059,(R Z7707 u104 104),Z1172⟩,⟨Z1975,Z5996,Z1975,Z1975⟩,⟨Z2787,Z6754,Z2787,Z2787⟩⟩,⟨⟨Z545,Z4183,(R Z7406 u80 80),Z545⟩,⟨Z1370,Z5247,Z1370,Z1370⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨(R Z2993 u124 124),Z6833,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z696,(R (R Z4512 u63 63) u127 127),Z7494,Z696⟩,⟨(R u93 Z1485 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6362,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,(R Z7014 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z7207 u104 104),Z141⟩,⟨(R u20 Z1008 20),Z4935,Z7621,(R u20 Z1008 20)⟩,⟨Z1763,Z5798,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6564,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,Z7321,(R u65 Z447 65)⟩,⟨Z1205,Z5111,Z7757,Z1205⟩,⟨(R (R Z2055 u8 8) u36 36),Z6036,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2840,(R Z6779 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z565,Z4247,(R (R Z7425 u80 80) u88 88),Z565⟩,⟨Z1400,(R Z5286 u103 103),Z1400,Z1400⟩,⟨Z2269,Z6238,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6861 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z767,Z4594,Z7512,Z767⟩,⟨(R u29 Z1501 29),Z5577,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6412,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,(R Z7073 u80 80),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R Z7083 u88 88),(R u1 Z6 1)⟩,⟨Z776,Z4603,Z7517,Z776⟩,⟨(R u29 Z1507 29),Z5593,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2454 64),Z6422,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u72 Z178 72),Z3671,Z7212,(R u72 Z178 72)⟩,⟨(R u29 Z1044 29),(R (R Z4965 u63 63) u127 127),(R (R Z7635 u88 88) u104 104),(R u29 Z1044 29)⟩,⟨(R Z1789 u36 36),Z5809,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2617 113),Z6582,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z4052,Z7330,Z472⟩,⟨(R u20 Z1214 20),Z5120,Z7788,(R u20 Z1214 20)⟩,⟨(R u109 Z2110 109),(R Z6054 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2845 64),(R Z6784 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z571,Z4318,(R (R Z7430 u80 80) u88 88),Z571⟩,⟨Z1410,(R (R Z5297 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u100 Z2279 100),Z6258,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6874,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7112 u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7539 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z6460 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3708,(R Z7240 u104 104),(R u72 Z275 72)⟩,⟨Z1114,Z4997,(R Z7656 u88 88),Z1114⟩,⟨(R (R u100 Z1866 100) u104 104),Z5839,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2749,Z6632,Z2749,Z2749⟩⟩,⟨⟨Z498,Z4114,Z7349,Z498⟩,⟨Z1328,(R (R Z5164 u63 63) u127 127),Z7838,Z1328⟩,⟨Z2166,Z6088,Z2166,Z2166⟩,⟨Z2867,Z6802,Z2867,Z2867⟩⟩,⟨⟨Z589,(R (R Z4366 u63 63) u127 127),(R Z7448 u80 80),Z589⟩,⟨(R u60 Z1426 60),Z5462,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),(R Z6307 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6949,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,Z7174,(R u65 Z66 65)⟩,⟨(R u20 Z942 20),(R (R Z4705 u63 63) u127 127),Z7562,(R u20 Z942 20)⟩,⟨(R u64 Z1625 64),(R (R Z5701 u63 63) u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2527 49),Z6496,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3739,Z7285,(R Z321 u8 8)⟩,⟨Z1146,(R Z5032 u103 103),(R Z7689 u104 104),Z1146⟩,⟨Z1948,Z5966,Z1948,Z1948⟩,⟨Z2776,Z6684,Z2776,Z2776⟩⟩,⟨⟨Z519,(R Z4158 u103 103),Z7390,Z519⟩,⟨Z1352,Z5213,Z1352,Z1352⟩,⟨Z2199,Z6146,Z2199,Z2199⟩,⟨(R u60 Z2958 60),(R (R Z6821 u88 88) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4454,(R Z7475 u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5510,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),(R Z6336 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6986,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R (R Z7194 u80 80) u104 104),(R u65 Z115 65)⟩,⟨(R u20 Z997 20),Z4914,Z7591,(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6540 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3830,Z7309,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1191,(R Z5065 u103 103),Z7715,Z1191⟩,⟨Z1996,Z6006,Z1996,Z1996⟩,⟨(R Z2809 u63 63),Z6761,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z554,Z4210,(R Z7412 u80 80),Z554⟩,⟨Z1383,Z5259,Z1383,Z1383⟩,⟨Z2243,Z6198,Z2243,Z2243⟩,⟨(R u60 Z3002 60),Z6843,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4527,Z7499,(R Z721 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6378,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z7087 u104 104),(R u65 Z19 65)⟩,⟨Z783,Z4616,Z7522,Z783⟩,⟨(R u93 Z1527 93),Z5606,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6430,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z218,Z3677,Z7223,Z218⟩,⟨(R u93 Z1077 93),Z4974,(R Z7639 u88 88),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R (R Z5816 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2660 100),Z6596,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z478,Z4070,(R Z7336 u88 88),Z478⟩,⟨(R u29 Z1255 29),Z5127,(R Z7804 u104 104),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6064,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2849 64),(R Z6788 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z575,(R Z4338 u103 103),(R Z7435 u80 80),Z575⟩,⟨Z1414,(R (R Z5302 u63 63) u127 127),Z1414,Z1414⟩,⟨(R Z2291 u124 124),Z6270,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6930,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R Z7120 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4666,(R Z7543 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z6468 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3715,Z7246,(R u72 Z284 72)⟩,⟨Z1120,Z5006,(R (R Z7664 u88 88) u104 104),Z1120⟩,⟨(R u45 Z1873 45),(R (R Z5846 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨Z502,Z4122,Z7363,Z502⟩,⟨Z1332,Z5173,Z1332,Z1332⟩,⟨Z2178,Z6106,Z2178,Z2178⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6807,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z594,Z4386,(R Z7455 u80 80),Z594⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5480 u63 63) u127 127),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2319 109),(R Z6313 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z6954,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,Z7179,(R u65 Z70 65)⟩,⟨(R Z983 u84 84),Z4716,(R (R Z7570 u88 88) u104 104),(R Z983 u84 84)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5719,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2549 113),Z6508,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3761,(R (R Z7295 u80 80) u88 88),(R Z325 u8 8)⟩,⟨Z1154,(R (R Z5041 u63 63) u127 127),Z7695,Z1154⟩,⟨Z1967,Z5980,Z1967,Z1967⟩,⟨Z2780,(R Z6736 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z534,Z4170,(R (R Z7399 u80 80) u88 88),Z534⟩,⟨Z1356,Z5224,Z1356,Z1356⟩,⟨Z2219,Z6154,Z2219,Z2219⟩,⟨Z2965,(R Z6825 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4466 u63 63) u127 127),(R Z7484 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5524 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z6995,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7198 u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z1001 20),(R (R Z4920 u63 63) u127 127),(R Z7606 u104 104),(R u20 Z1001 20)⟩,⟨(R Z1735 u36 36),(R (R Z5746 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2588 49),Z6548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3861,Z7313,Z406⟩,⟨(R Z1195 u88 88),Z5071,Z7720,(R Z1195 u88 88)⟩,⟨Z2033,Z6014,Z2033,Z2033⟩,⟨Z2820,Z6770,Z2820,Z2820⟩⟩,⟨⟨Z558,Z4220,(R Z7417 u80 80),Z558⟩,⟨Z1390,Z5264,Z1390,Z1390⟩,⟨Z2249,Z6212,Z2249,Z2249⟩,⟨Z3041,Z6851,Z3041,Z3041⟩⟩,⟨⟨Z741,Z4547,(R (R Z7504 u88 88) u104 104),Z741⟩,⟨(R u93 Z1494 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z6390,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7091,(R u65 Z23 65)⟩,⟨Z790,(R Z4627 u103 103),Z7526,Z790⟩,⟨(R u93 Z1531 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6440,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R Z7229 u88 88),(R u65 Z232 65)⟩,⟨Z1095,Z4980,(R Z7646 u88 88),Z1095⟩,⟨(R u100 Z1852 100),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2708 113),(R Z6610 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z486,Z4088,(R Z7340 u88 88),Z486⟩,⟨(R u93 Z1286 93),(R Z5140 u103 103),(R Z7809 u104 104),(R u93 Z1286 93)⟩,⟨Z2151,(R Z6072 u104 104),Z2151,Z2151⟩,⟨Z2853,Z6793,Z2853,Z2853⟩⟩,⟨⟨Z579,Z4346,(R Z7439 u80 80),Z579⟩,⟨(R u20 Z1418 20),(R (R Z5312 u63 63) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2301 45),Z6280,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3067 60),(R Z6936 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z7125,(R u1 Z41 1)⟩,⟨Z926,(R (R Z4672 u63 63) u127 127),Z7548,Z926⟩,⟨(R u93 Z1590 93),(R Z5683 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6476 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3722,Z7263,(R u72 Z288 72)⟩,⟨Z1138,(R (R Z5011 u63 63) u127 127),(R Z7671 u88 88),Z1138⟩,⟨(R Z1920 u103 103),Z5853,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z6660,Z2768,Z2768⟩⟩,⟨⟨Z507,Z4134,(R Z7371 u104 104),Z507⟩,⟨Z1342,Z5179,Z1342,Z1342⟩,⟨Z2184,Z6120,Z2184,Z2184⟩,⟨(R u113 Z2927 113),Z6812,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z606,Z4414,(R (R Z7462 u80 80) u104 104),Z606⟩,⟨Z1442,Z5495,Z1442,Z1442⟩,⟨(R u109 Z2323 109),(R (R Z6319 u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3206 u128 128),(R Z6972 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,Z7184,(R u1 Z90 1)⟩,⟨Z988,(R (R Z4730 u63 63) u127 127),(R Z7574 u88 88),Z988⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5727 u103 103),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2553 113),Z6520,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3774,(R Z7300 u80 80),(R u72 Z332 72)⟩,⟨Z1167,Z5052,Z7702,Z1167⟩,⟨(R Z1972 u104 104),Z5988,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2784,Z6750,Z2784,Z2784⟩⟩,⟨⟨Z542,Z4175,(R (R Z7403 u80 80) u104 104),Z542⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨Z2989,Z6830,Z2989,Z2989⟩⟩,⟨⟨Z693,Z4495,Z7491,Z693⟩,⟨(R u29 Z1481 29),Z5537,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2356 109),(R Z6356 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7010 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z7203 u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z1005 20),(R Z4929 u103 103),Z7613,(R u20 Z1005 20)⟩,⟨(R u100 Z1751 100),(R Z5792 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,Z7317,(R u65 Z440 65)⟩,⟨(R Z1199 u88 88),Z5102,(R Z7742 u104 104),(R Z1199 u88 88)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6024,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6775,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z562,Z4236,(R Z7421 u80 80),Z562⟩,⟨Z1394,Z5281,Z1394,Z1394⟩,⟨(R u60 Z2258 60),Z6222,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3049 u124 124),(R Z6858 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z747,(R (R Z4552 u63 63) u127 127),(R Z7508 u88 88),Z747⟩,⟨(R u93 Z1498 93),Z5572,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),(R Z6404 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3390,(R Z7069 u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7101,(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R Z4643 u103 103),Z7533,(R Z799 u8 8)⟩,⟨(R u93 Z1535 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z6452 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3692,(R Z7234 u88 88),Z267⟩,⟨Z1101,Z4986,(R (R Z7652 u88 88) u104 104),Z1101⟩,⟨(R u100 Z1859 100),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2720 113),(R Z6620 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z4102,(R Z7345 u104 104),Z492⟩,⟨Z1304,Z5144,Z7825,Z1304⟩,⟨Z2158,Z6080,Z2158,Z2158⟩,⟨(R u64 Z2857 64),(R Z6798 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z583,Z4356,(R Z7444 u80 80),Z583⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5442 u63 63) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2307 45),(R Z6298 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6941 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7164,(R u65 Z62 65)⟩,⟨(R Z933 u84 84),(R (R Z4691 u63 63) u127 127),Z7553,(R Z933 u84 84)⟩,⟨Z1606,(R (R Z5692 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6484 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3732,(R Z7269 u104 104),Z300⟩,⟨(R Z1142 u88 88),(R (R Z5028 u63 63) u127 127),(R Z7678 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,Z5864,Z1940,Z1940⟩,⟨Z2772,Z6674,Z2772,Z2772⟩⟩,⟨⟨Z511,Z4147,Z7381,Z511⟩,⟨Z1346,(R (R Z5189 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2188,Z6131,Z2188,Z2188⟩,⟨Z2946,Z6816,Z2946,Z2946⟩⟩,⟨⟨(R Z613 u80 80),Z4442,(R Z7469 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5501,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R Z6326 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6979 u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R (R Z7190 u80 80) u88 88),(R u1 Z100 1)⟩,⟨(R u20 Z993 20),Z4907,(R Z7580 u104 104),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5733,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6534,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3818,(R Z7304 u80 80),(R Z352 u103 103)⟩,⟨Z1174,Z5060,(R Z7708 u104 104),Z1174⟩,⟨(R Z1976 u104 104),(R Z5998 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2797,(R Z6756 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z546,(R (R Z4186 u63 63) u127 127),(R Z7407 u80 80),Z546⟩,⟨Z1374,Z5249,Z1374,Z1374⟩,⟨Z2239,(R Z6186 u88 88),Z2239,Z2239⟩,⟨(R Z2994 u124 124),Z6834,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z714,Z4519,Z7495,Z714⟩,⟨(R u93 Z1486 93),(R Z5551 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6366,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,Z7022,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3645,Z7208,(R u20 Z149 20)⟩,⟨(R u20 Z1009 20),(R (R Z4936 u63 63) u127 127),Z7625,(R u20 Z1009 20)⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z6572 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z3879,Z7323,Z455⟩,⟨(R u20 Z1206 20),Z5113,Z7760,(R u20 Z1206 20)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6042 u80 80),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2841,(R Z6780 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z566,(R (R Z4250 u63 63) u127 127),(R (R (R Z7426 u80 80) u88 88) u104 104),Z566⟩,⟨Z1406,(R Z5288 u103 103),Z1406,Z1406⟩,⟨(R u100 Z2270 100),Z6242,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3054 60),Z6863,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4595,Z7513,(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6414,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3427,(R Z7076 u80 80),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33387 ok33387)
