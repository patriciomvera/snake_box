import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1974497) (lf 91269531746326) (lf 57349)) (node (lf 99517413531813) (lf 1144021519950659638) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 1116992774420742184) (lf 680003) (lf 680003)) (node (lf 843843) (lf 1117010369022967884) (lf 843843) (lf 843843))) (node (node (lf 1122313) (lf 3277107) (lf 936839987864404006) (lf 1122313)) (node (lf 3020251147) (lf 1144046259834699888) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 1117004869317263404) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 11007123492) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 96216999387275) (lf 3260777) (lf 1098992666073038928) (lf 96216999387275)) (node (lf 64325255864341) (lf 7822284257551779889168) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579089) (lf 9371954891426951331886) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 7674674271766769500168) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 10671546503) (lf 10671546503)) (node (lf 9150449853405433594024) (lf 7822230222052832739358) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 48934106603593) (lf 9371954895824997842998) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386258998) (lf 6125057700878335901710) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1204363) (lf 3482023) (lf 6789149506826970382372) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 13423370312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 9371900844932887904296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 16644833376) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3506497) (lf 114362497499206) (lf 13490004101)) (node (lf 11068532865973856059404) (lf 6641584550441164013584) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12175328511995280900106) (lf 8855446056262632734764) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136905372803273) (lf 16375832692) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10035389073414974177288) (lf 3309943) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759972) (lf 9371864802941729341456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 1117002670830846004) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171752) (lf 9076734907762302648328) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12416376981) (lf 783720904101576748) (lf 12416376981) (lf 12416376981)) (node (lf 1548349) (lf 105563719991326) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 9371864829330008408128) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 101164599672846) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 135250937036836) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 14227767363) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 7379508371979579588652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 9372026971011221946454) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140957195) (lf 3293515) (lf 16509747288) (lf 1140957195)) (node (lf 61026049777679) (lf 1116987275251908624) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 8855256906177794457646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 1044949473161969744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 756694357259911184) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 6715371534432717832222) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 9371909858729212428340) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 7231862344203410636812) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 810743601377476654) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9371864810638310735902) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 1117024661869035584) (lf 1843421) (lf 1843421)) (node (lf 16712114361) (lf 82473304375316) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 9076689887159191650340) (lf 2617368583)) (node (lf 92919941079177) (lf 963886879429279828) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 1116992774689177644) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 747682759824424974) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 3391835) (lf 936856480538820676) (lf 112711552868493)) (node (lf 3557187603) (lf 7822230214356251344912) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898083468) (lf 9371864819434403758126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 7231862342004387381256) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295670933) (lf 1008895936393117712) (lf 14295670933) (lf 14295670933)) (node (lf 1405158271937331240) (lf 8855211861385427648542) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 103367511432038939215151174) (lf 1117002670965063734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706483601589) (lf 7674728317161321299980) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123158188507280) (lf 1080962877555081268) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325151) (lf 1117024659587334174) (lf 17114325151) (lf 17114325151)) (node (lf 53332555800657) (lf 1117009269242888264) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114783983) (lf 130851816718356) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 108861718052886) (lf 548871)) (node (lf 125906229469349) (lf 12885426211) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 109962437656616) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1117024662674341964) (lf 1892581) (lf 1892581))) (node (node (lf 9740205138888510980100) (lf 3211577) (lf 12348751928) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 6346391609265000529936) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 123156845821996) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 891803996086911014) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911367) (lf 3162479) (lf 9003056057440805912656) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 7527172381168909221904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898653896) (lf 100067638165556) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773485231) (lf 882780299661443080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 963877533244899358) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751533025017898) (lf 9371756724247253647390) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1549287205854937160) (lf 7527172407557188288576) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905775538391) (lf 7305649321597894688782) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1089541) (lf 3178761) (lf 8560036937906308562980) (lf 1089541)) (node (lf 96218610196615) (lf 1008916280780783688) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 1144050656069271592) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 17047683198) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490266249) (lf 3195205) (lf 130855172161606) (lf 13490266249)) (node (lf 130303739125901) (lf 7527028265980833103888) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 9372026947921477763116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579048063176) (lf 891813891691561016) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956877) (lf 3219847) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 131951059927056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 1117004869854134324) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 1107960283043397640) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220745) (lf 864785690750451747) (lf 1220745) (lf 1220745)) (node (lf 4094074925) (lf 8855301933377975222302) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 131954281152576) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363702) (lf 9530179598) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 7896017206044386557996) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 10402988040) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020038157) (lf 3211601) (lf 130857722298476) (lf 3020038157)) (node (lf 131403384971431) (lf 7084333429808762830864) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 105564793733166) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749316948012) (lf 76974940848136) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1220629) (lf 878301992559493136) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 7895963155152276619294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 9372026952319524274228) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 91268860657676) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288081174635470862) (lf 918829986595848227) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523341879) (lf 131951999451166) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 7822338331533634011208) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 7231862348601457147924) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 9076843009546522525732) (lf 4765048839)) (node (lf 128104447402121) (lf 136353670258772) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 7822284272944942678060) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 10403086356) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 1062957271447437380) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 7084369458605781860368) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 131953073193006) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 7305658325498614562824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650327059) (lf 136352529252368) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 7084333437505344225310) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 9371864823832450269238) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205973) (lf 936825694213242892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 352291) (lf 864791188308672547) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 7379472340983537303592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1144050658216755272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148553160883421374) (lf 936830092259754004) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 129752439291926) (lf 1138821)) (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 8265060171711282511912) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 131955623329876) (lf 1876131) (lf 1876131))) (node (node (lf 9740205152083120300036) (lf 3359035) (lf 135252279214136) (lf 9740205152083120300036)) (node (lf 8633859947400709554314) (lf 7084261372214724771856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 7896161321232462676012) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 12349300792) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206245908618) (lf 3457393) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322573477) (lf 8265042144118633463824) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609772716176) (lf 105565196386356) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1080995317913796782) (lf 8560181037701221892104) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145171) (lf 1144003926154002462) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 100066161770526) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 8855337980866691924032) (lf 761931) (lf 761931)) (node (lf 140204444672183) (lf 9076536752677232869390) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 107763145932836) (lf 4630585349)) (node (lf 127004935774343) (lf 954875276826345507) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 95669054717996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 9371954912317672259668) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3162439) (lf 129756331606096) (lf 9597722763)) (node (lf 846771849111306380) (lf 1116985076228620304) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 8264952088618760306734) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579047833768) (lf 891820488761327684) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697043081) (lf 3408255) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508519) (lf 1117009265484791824) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045637) (lf 131953475846196) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175177961) (lf 81373255860236) (lf 16175177961) (lf 16175177961))) (node (node (lf 101165137297544) (lf 918841537910636588) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559213) (lf 8855337962174994251806) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8855392024062220468288) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 891790797451083790) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 57727112241161) (lf 16107724912) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 9371756731943835041836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 85221278679048) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167489029) (lf 3359063) (lf 7305793459875714990136) (lf 5167489029)) (node (lf 855780147877691534) (lf 7822203192758487072784) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 9371810776238875213870) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 6789041405042750504968) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704425477) (lf 900809545336029200) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651826838) (lf 9371702681051725103134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254355) (lf 105565330604086) (lf 65426915254355) (lf 65426915254355)) (node (lf 1675403390463279188) (lf 9395961868) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14966579343) (lf 1008901980485435427) (lf 14966579343) (lf 14966579343)) (node (lf 12953575607) (lf 8855392005370522796062) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 9371864833728054919240) (lf 8523604055) (lf 8523604055)) (node (lf 1941725) (lf 9076536755975767752724) (lf 1941725) (lf 1941725)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 114360350015526) (lf 13355786375)) (node (lf 828755251310133384) (lf 1080981571400237142) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 9371810775139363586092) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 828747553654112278) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3514795) (lf 8781587036667273412678) (lf 1171471)) (node (lf 16308920467) (lf 7822239221555506102288) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 8265096203806836424750) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574827) (lf 108860778528776) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10256632915856606773254) (lf 783715955963707422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136901614297257) (lf 7895990176750040891422) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116066455) (lf 16644489270) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 1044912086343942156) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 95668786282536) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 16644669516) (lf 1843423) (lf 1843423)) (node (lf 2089153) (lf 90170020102166) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7674737329858134196246) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 16644374568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 131955757547606) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 3350935) (lf 127556503011396) (lf 9731907717)) (node (lf 59926403915789) (lf 8855148803294062952464) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 9371900847131911159852) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789388457) (lf 1269848) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 112159850332176) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 1116998272784269364) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 8560226073697495678984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 918826693899681832) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 1116992773749653534) (lf 1466539) (lf 1466539)) (node (lf 12765696389844770111562) (lf 7822338327135587500096) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 7674593210272011567118) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 127554355527716) (lf 2483200005)) (node (lf 127005875298439) (lf 136353133387852) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8855446079352376918102) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3293511) (lf 15570108504) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 7084324422609508073488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 7527091332868290822190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 936857584546742342) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 92369916026920) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1117015862554656784) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1117009267900710964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 7674521151578461880332) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 156134677839884) (lf 136350985904172) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548461) (lf 7822338308443889827870) (lf 1548461) (lf 1548461)) (node (lf 761941) (lf 1117010368217661504) (lf 761941) (lf 761941)) (node (lf 16712130793) (lf 8560226076996030562318) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 891802892078989348) (lf 1543577607)) (node (lf 57728185999369) (lf 2031811) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 100067101294636) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 10403020812) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3277145) (lf 7674737355146901635140) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 6715425569931664982032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 7822338317239982850094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177957) (lf 666607517547266056) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 9664225296) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 7527046288075924013086) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 1116998272918487094) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320661) (lf 134149814779916) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1843359) (lf 864790095440904244) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 8855401012569777553438) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 131954818023496) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 108861583835156) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 134151559610406) (lf 11208417415)) (node (lf 1044936279962468488) (lf 1080987063388209187) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 112161729380396) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 85222218203158) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3309923) (lf 8781695123058330501190) (lf 25840603750411)) (node (lf 31339638579221) (lf 9371765723749927010320) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 8855401021365870575662) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291503) (lf 130851011411976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777044239291965446) (lf 878301993499017246) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136901614280873) (lf 7084360459103108497438) (lf 136901614280873) (lf 136901614280873)) (node (lf 1108003719927611542) (lf 9371900852629469298742) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260759) (lf 81373390077966) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 55528894308389) (lf 1080963977066709046) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 8264952085320225423400) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1117009269511323724) (lf 843877) (lf 843877)) (node (lf 17114734785) (lf 738672808166719510) (lf 17114734785) (lf 17114734785)))))) (node (node (node (node (node (lf 155653) (lf 1974465) (lf 7674593214670058078230) (lf 155653)) (node (lf 95119098552453) (lf 900827140743299136) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 105564391079976) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 9371909871923351961676) (lf 843811) (lf 843811))) (node (node (lf 22541129293831) (lf 3391797) (lf 107764488110136) (lf 22541129293831)) (node (lf 7181017131) (lf 139654621061246) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 9371864818334892130348) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 11141341222) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387271) (lf 3309929) (lf 1107999865461997648) (lf 96216999387271)) (node (lf 64324987297813) (lf 8855301925681393827856) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 1117024660661076014) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090799) (lf 828737104132898824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282224791) (lf 10603749406) (lf 12282224791) (lf 12282224791)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 1117024661197946934) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 90169483231246) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7231871364596804927524) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 954873077803057187) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 8855446054063609479208) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 139653010145376) (lf 1990819) (lf 1990819))) (node (node (lf 11342585993) (lf 3522881) (lf 13288276038) (lf 11342585993)) (node (lf 11068532865973856010252) (lf 6715371526736136437776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 1117015864433705004) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 16375570548) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1225023080250851340) (lf 3342711) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424759956) (lf 116557896908816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 112162266251316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 1044909887320686600) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237129) (lf 810742494416699427) (lf 1237129) (lf 1237129)) (node (lf 4362575925) (lf 7822284265248361283614) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 116561118134336) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 107761669537806) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 7231952429390097743908) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 14228676692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 7527082324569524437036) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1144050659156279382) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020005387) (lf 3342667) (lf 129757942218856) (lf 3020005387)) (node (lf 11142112669538808283150) (lf 9371720687753653223440) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 1116992774823395374) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1098992668690514000) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 783705503086960656) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 7084306415907579953182) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 8855446060660679245876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 7305649320498383061004) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288063580368977934) (lf 819750800632234030) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523358271) (lf 116558836432926) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 9372026958916594040896) (lf 14832804045) (lf 14832804045)) (node (lf 136905641238713) (lf 6125057704176870785044) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 1044925280483475492) (lf 4764852231)) (node (lf 128104447402149) (lf 963886881576763476) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9371765739143089799212) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 10403037198) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 3490139) (lf 8560226106682844512324) (lf 112711552835717)) (node (lf 7717953587) (lf 8855247882485865283600) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 116559910174766) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 7305649318299359805448) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283269) (lf 1080943082922598416) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405158271937314856) (lf 1116987276191432734) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 103367511432038939215151126) (lf 7822338321638029361206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 882782498684698636) (lf 16712114405) (lf 16712114405))) (node (node (lf 1335331) (lf 136351522775092) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 9372026940224896368670) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 9371900862525073948744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114783935) (lf 135249863294996) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 114359276273686) (lf 155659)) (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 7822320299542938452008) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 9372026965513663807564) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3277113) (lf 127555697705016) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 6420178585559972954128) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 131952938975276) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960348811304) (lf 936839992360697894) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 1062977062656868440) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 109960827043856) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 8264961099116549947444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140203773452463) (lf 8560172030501967134728) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905047) (lf 1080971123556745246) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 7084369466302363254814) (lf 1564861) (lf 1564861)) (node (lf 1549291054346977352) (lf 109964048269376) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 136905775538359) (lf 738668410120208398) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 872488965) (lf 3211529) (lf 9002758795676143108132) (lf 872488965)) (node (lf 127005338443943) (lf 1080973874818842696) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 6715398563727063498796) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 9371909876321398472788) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454313395251101828) (lf 3260741) (lf 135253218738246) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 92368640737296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1144050656337707052) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 936849887965347896) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 16644177936) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 9371864822732938641460) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194345) (lf 6051171644292049518604) (lf 16175194345) (lf 16175194345))) (node (node (lf 1515669) (lf 864785697394393132) (lf 1515669) (lf 1515669)) (node (lf 499765) (lf 1116998271307874334) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 16644571200) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968232630) (lf 135249460641806) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 13221601413) (lf 3162391) (lf 9076626836764408348708) (lf 13221601413)) (node (lf 57727112241189) (lf 15033172035) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 8264952087519248678956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 882790748243132424) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167521805) (lf 3391829) (lf 134156391448686) (lf 5167521805)) (node (lf 131403384971407) (lf 7379481334988652527632) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 7822284274044454305838) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429734148748914294828) (lf 6789032397843495747592) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 3556941843) (lf 864770297587589136) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651925158) (lf 8264898036627138740254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1144050656874577972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 7674593209172499939340) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777367054) (lf 918829992434565166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228243487) (lf 16644292638) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 7896125307828606435400) (lf 6510338135) (lf 6510338135)) (node (lf 2007277) (lf 7305649324896429572116) (lf 2007277) (lf 2007277)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 101166210285606) (lf 9597689991)) (node (lf 128105521160357) (lf 136353670520916) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 7896071249239915102252) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 828747553519894548) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401546) (lf 3408225) (lf 936857580050448454) (lf 918828891648401546)) (node (lf 16308936883) (lf 7379517363785671557136) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 16644423726) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 747672310840082440) (lf 15906480301) (lf 15906480301))) (node (node (lf 47830836371475) (lf 1144003925214478352) (lf 47830836371475) (lf 47830836371475)) (node (lf 136901614297269) (lf 7527055295275178770462) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 116560447045686) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 8560226075896518934540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 417827) (lf 864791194952532022) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 7527046293573482151976) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 116561923440716) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089209) (lf 8560226080294565445652) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 130851950936086) (lf 1204357)) (node (lf 8412526040113757855906) (lf 963875879145439267) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55530505150469) (lf 9371864816135868874792) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925351) (lf 16644735060) (lf 1925351) (lf 1925351))) (node (node (lf 9731907719) (lf 3391803) (lf 108864805060676) (lf 9731907719)) (node (lf 1417261) (lf 7526983229984559317008) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 8265096202707324796972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 13154607172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 783713206245908614) (lf 3482023) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573461) (lf 8855337954478412857360) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 7822284277342989189172) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 9002902895471056437256) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 100615985488007) (lf 1144021518340046878) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 7896026205547059920926) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 1117002671636152384) (lf 1007709) (lf 1007709)) (node (lf 136905775440087) (lf 91268994875406) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 108862657576996) (lf 1409392645)) (node (lf 100617059360903) (lf 954875284275494988) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 7822203208151649861676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1117024663211212884) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3211591) (lf 130855843250256) (lf 11476770955)) (node (lf 1062952877763674276) (lf 9371702673355143708688) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 8855247898978539700270) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 936856485035114564) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508503) (lf 9371900831738748370960) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 16644472884) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 7231790286609372577804) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 1581245) (lf 1117002669354450974) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 1117009268706017344) (lf 6510321749) (lf 6510321749)) (node (lf 16712130805) (lf 8560181040999756775438) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 8781532974780047196196) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 2031651) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 7084369473998944649260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 74775045799944) (lf 1892455) (lf 1892455))) (node (node (lf 5167751181) (lf 3490135) (lf 7674737348549831868472) (lf 5167751181)) (node (lf 1071961176664260774) (lf 8855220860888101011472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 109962840309806) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 7674485120582419595272) (lf 15906726093) (lf 15906726093))) (node (node (lf 5704687637) (lf 900827137522073616) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 6420241643651337650206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106587159) (lf 7822284278442500816950) (lf 48934106587159) (lf 48934106587159)) (node (lf 1675403390463279156) (lf 127552744914956) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 8191210140077751713934) (lf 136351120121902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 1117009266424315934) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 116561655005256) (lf 6376054815) (lf 6376054815)) (node (lf 1941693) (lf 91269397528596) (lf 1941693) (lf 1941693)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 11140792358) (lf 10134610055)) (node (lf 1044936279962468516) (lf 136353803845667) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 109962706092076) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 882790749182656534) (lf 16040911047) (lf 16040911047))) (node (node (lf 17043571204107) (lf 3539297) (lf 9002947965552190685254) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 7896026197850478526480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 1117009267498057774) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574823) (lf 114358336749576) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256777031044682629126) (lf 810737553727979550) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 8855220868584682405918) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951430) (lf 139650191573046) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443416757) (lf 1062926485121859596) (lf 16443416757) (lf 16443416757))) (node (node (lf 1466531) (lf 963870386754863158) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 7822203205952626606120) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 139651667968076) (lf 15101305041) (lf 15101305041)) (node (lf 17114800369) (lf 6789140491931134230550) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 936831191771381782) (lf 1204359)) (node (lf 1368103) (lf 918844280247222307) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 139649252048936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 16644751446) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3375425) (lf 129755526299716) (lf 92918464454789)) (node (lf 11068316684945203691532) (lf 1116979578670399504) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249731208) (lf 8855401020266358947884) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899593) (lf 15570526312) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361898509) (lf 3162487) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 7822338300747308433424) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 9371810779537410097204) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 8707800026287440527368) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551422750854) (lf 11275624488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 9371765731446508404766) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 7896125303430559924288) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 747675609374965774) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630683653) (lf 3326223) (lf 129753378816036) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 1144026466477916236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504451858498) (lf 9371729710346070769708) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 107598678076773038304034852) (lf 1117015867252277334) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 13624500363) (lf 3342663) (lf 15838576728) (lf 13624500363)) (node (lf 1062952877763625100) (lf 94567664025616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 7822239238048180518958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 108862053744710) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 1597475) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1117024658647810064) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 9371900851529957670964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 6125057699778824273932) (lf 1990771) (lf 1990771))) (node (node (lf 156136825323532) (lf 136352529481772) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564735) (lf 7896125284738862252062) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 9371909865326282195008) (lf 761933) (lf 761933)) (node (lf 16712130745) (lf 9076734911060837531662) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 8560181053094384680996) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 17046986878) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259987013) (lf 7822239236948668891180) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 9396248588) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3293529) (lf 891820484265033796) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 7084360451406527102992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 7896125293534955274286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 82472499068936) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283283) (lf 13087408144) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 94568603549726) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254295) (lf 9371810780636921724982) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641320629) (lf 135249326424076) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1581201) (lf 918833285130780707) (lf 1581201) (lf 1581201)) (node (lf 17114325175) (lf 1117010365935960094) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 16644636744) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529118) (lf 114359142055956) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 135251071254566) (lf 13355901063)) (node (lf 1044936279962452104) (lf 136354475016227) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 7822338316140471222316) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1071941933532561430) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3539301) (lf 1044949469739286608) (lf 25840603750407)) (node (lf 64324987412517) (lf 7379562399781945344016) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 1117010367009701934) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541573222) (lf 134149546344456) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 7379508364282998194206) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553853078) (lf 8855401025763917086774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260727) (lf 7305577264003856629774) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528357404677) (lf 1080971125167358006) (lf 55528357404677) (lf 55528357404677)) (node (lf 565315) (lf 7379517376979811090472) (lf 565315) (lf 565315)) (node (lf 876645) (lf 9371900864724097204300) (lf 876645) (lf 876645)) (node (lf 2040049) (lf 8560027923010472411158) (lf 2040049) (lf 2040049)))))) (node (node (node (node (node (lf 155655) (lf 1843393) (lf 101165136543766) (lf 155655)) (node (lf 125905692598437) (lf 918839882200645667) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 1117015866581188684) (lf 876579) (lf 876579))) (node (node (lf 40133315338247) (lf 3424565) (lf 108863999754296) (lf 40133315338247)) (node (lf 11745468587) (lf 139654621323390) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 116559775957036) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040680) (lf 828753601303609382) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96217938927759) (lf 3342697) (lf 8707908152260916215888) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 1116998270368350224) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178546321) (lf 9372026949020989390894) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058031) (lf 7305793433487435923464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429708439) (lf 13087522846) (lf 14429708439) (lf 14429708439)) (node (lf 499755) (lf 8855247890182446678046) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 9372026953419035902006) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086115580952630) (lf 6789140487533087719438) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7305658340891777351716) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 1117015864165269544) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 16644964464) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490069641) (lf 3547567) (lf 127556637229126) (lf 13490069641)) (node (lf 95119232770189) (lf 7084306408210998558736) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 9371954890327439704108) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 16510050422) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1225023080250851336) (lf 3449251) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002839869819446395028) (lf 117657408552976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 7822338320538517733428) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1071931485487562760) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1515671) (lf 810742501865848876) (lf 1515671) (lf 1515671)) (node (lf 4362575917) (lf 7896071241543333707806) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 117660629778496) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 108861181181966) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 7305739405685070168100) (lf 13221568645)) (node (lf 1384489) (lf 14362001475) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 98967589650476) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1117024664016519264) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167489035) (lf 3457357) (lf 130857453863016) (lf 5167489035)) (node (lf 11142328850567594852390) (lf 6641611572038928285712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 9371765740242601426990) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 1107999867945271376) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14161436819) (lf 810737552788455440) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 7379454321087469649950) (lf 135802505322663) (lf 135802505322663)) (node (lf 990909030104334484) (lf 1117015864970575924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 738667310608580620) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081172555022350) (lf 864786796906020910) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 1810645) (lf 1144050657679884352) (lf 1810645) (lf 1810645)) (node (lf 16712016057) (lf 90169885884436) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 1098968476817227812) (lf 2617434119)) (node (lf 101716168335497) (lf 1008922877850550356) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 7527136367765052981292) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 828747553117241358) (lf 7986798631) (lf 7986798631))) (node (node (lf 774698310208405636) (lf 3539291) (lf 9002947964452679057476) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 1116991673298485264) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 117659421818926) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 738665111585325064) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087049461892) (lf 1080971122617221136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 9371720695450234617886) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 8855355989767643299894) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114389) (lf 891789697939456012) (lf 16712114389) (lf 16712114389))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1144050655398182942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1117010368754532424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114718431) (lf 7674728321559367811092) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 10067050518) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7896107275837910876200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1144050658485190732) (lf 1990885) (lf 1990885))) (node (node (lf 9740205152082650513412) (lf 3309881) (lf 129754720993336) (lf 9740205152082650513412)) (node (lf 15772016811) (lf 6641539514444890226704) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 16644407340) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960214593576) (lf 91269867700262) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 711647915559436422) (lf 3342703) (lf 1071984262045827160) (lf 711647915559436422)) (node (lf 134702591025331) (lf 7822320286348798918672) (lf 134702591025331) (lf 134702591025331)) (node (lf 1080987069898653840) (lf 7379562419573154644020) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144046262788374758) (lf 7674737322161552801800) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 100615985488019) (lf 136350381883422) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 7379517371482252951582) (lf 1548467) (lf 1548467)) (node (lf 1549291054346960968) (lf 7822320312737077985344) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204444672231) (lf 8560027918612425900046) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 9076545771971115532324) (lf 1409359877)) (node (lf 100616656707719) (lf 13690830883) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377182341) (lf 7084333445201925619756) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 8855446078252865290324) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3293509) (lf 13959364688) (lf 1006739467)) (node (lf 130304812884133) (lf 8264898028930557345808) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 98967723868206) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 101165472350264) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940559) (lf 3359103) (lf 14026940559) (lf 14026940559)) (node (lf 65425170178103) (lf 139647641436176) (lf 65425170178103) (lf 65425170178103)) (node (lf 48933972254741) (lf 116560312827956) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074449) (lf 78074720927756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416360585) (lf 900827139401121836) (lf 12416360585) (lf 12416360585)) (node (lf 499757) (lf 9371810767442782191646) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 139650862661696) (lf 1663131) (lf 1663131)) (node (lf 9150697582724241866934) (lf 7674674275065304383502) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 31338833174537) (lf 15033983072) (lf 31338833174537) (lf 31338833174537)) (node (lf 963880284776317062) (lf 8855247897879028072492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 891797947497889800) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 3424597) (lf 135255903092846) (lf 42334217707533)) (node (lf 105015105872015) (lf 7527055287578597376016) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 7896071250339426730030) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177963) (lf 7674476113383164837896) (lf 16175177963) (lf 16175177963))) (node (node (lf 5704425491) (lf 864780748316999696) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 8855193846986918133790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 7379562420672666271798) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1108019665060905138) (lf 101164465455116) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671546511) (lf 11677491246) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 139648580960286) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 8855355999663247949896) (lf 8523620447) (lf 8523620447)) (node (lf 2007261) (lf 738671708655091732) (lf 2007261) (lf 2007261)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 107763280150566) (lf 10134560903)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 8855301941074556616748) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 747682760361295894) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3473761) (lf 8560226107782356140102) (lf 918828891447050372)) (node (lf 12282388627) (lf 7527091316375616405520) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 139649654702126) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 101164197019656) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47830836371463) (lf 1144021517400522768) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526455) (lf 95668115193886) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 123157516910646) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641074869) (lf 9002947933666353479692) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1351843) (lf 900819991971561526) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 8264916056523206393896) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401323098192) (lf 123158993305676) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089201) (lf 9002947938064399990804) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 134150485868566) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1080969474624847936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042021381) (lf 117659019165736) (lf 55531042021381) (lf 55531042021381)) (node (lf 1990887) (lf 139652204838996) (lf 1990887) (lf 1990887))) (node (node (lf 11342520455) (lf 3506491) (lf 114362363281476) (lf 11342520455)) (node (lf 24741897609229) (lf 86871082516496) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 8855392013067104190508) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915945) (lf 13288824902) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 783713206178758790) (lf 3195253) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 1117002668414926864) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788341934) (lf 9076689871766028861448) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118208171532423) (lf 774711505823563816) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 9371846814931498893376) (lf 778315) (lf 778315)) (node (lf 136905775440055) (lf 7231871352502177021966) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 114360215797796) (lf 2483134469)) (node (lf 127005875364007) (lf 1080976071694614604) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 7895990184446622285868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 9372026969911710318676) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3227975) (lf 134154378182736) (lf 13624254603)) (node (lf 1062944631225090188) (lf 6641602564839673528336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 9371756733043346669614) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 107762542116932) (lf 1925227) (lf 1925227))) (node (node (lf 14026940553) (lf 3506559) (lf 14026940553) (lf 14026940553)) (node (lf 65424633258007) (lf 8855401004873196158992) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632900) (lf 139650057355316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177937) (lf 7674512144379207122956) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269907) (lf 13087637548) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 9371846796239801221150) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 9371900858127027437632) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 8781541969884674048014) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1105927) (lf 3440925) (lf 9002893903664964468772) (lf 1105927)) (node (lf 57728185999397) (lf 2031779) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 7379517379178834346028) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1044920334828765192) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 891813887195267128) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 1116988374763552784) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 9371846805035894243374) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 81372987424776) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981059645083369476) (lf 918841536031588368) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 6641602572536254922782) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 8265006136212335362102) (lf 52232775720983) (lf 52232775720983)) (node (lf 13724904574675183108148) (lf 129751768203276) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302673) (lf 1144009973803499566) (lf 1302673) (lf 1302673)) (node (lf 12953575583) (lf 9371900839435329765406) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 117661166649416) (lf 8523603999) (lf 8523603999)) (node (lf 16443613373) (lf 7674593213570546450452) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 127554489745446) (lf 11208351879)) (node (lf 1044928033423917192) (lf 136353804738646) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 1117002670293975084) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 891797948437413910) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204103) (lf 3162467) (lf 1044943972181147718) (lf 17043571204103)) (node (lf 1482805) (lf 8855256889685120040976) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 9371900848231422787630) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 9127526408) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291965458) (lf 878300893987373086) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953526453) (lf 1116988375703076894) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 8855392018564662329398) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150688575524852891828) (lf 6051198666989325418510) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 1116988376374165544) (lf 1581245) (lf 1581245)) (node (lf 1843421) (lf 8265096220299510841420) (lf 1843421) (lf 1843421)) (node (lf 17114800353) (lf 7231862349700968775702) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 8560226081394077073430) (lf 1335431)) (node (lf 30239724216359) (lf 918844288233209928) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 7896161319033439420456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 139652339056726) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499205) (lf 3408193) (lf 130855037943876) (lf 110510650499205)) (node (lf 11068532865973856059428) (lf 9371657637358869921808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 1117010366875484204) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 15838961772) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 8855355968876922372112) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 7527172400960118521908) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 8781587002582412951560) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237141) (lf 136350717468712) (lf 1237141) (lf 1237141)) (node (lf 1400987) (lf 7379562407478526738462) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 8855355995265201438784) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 8560036925811680657422) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 130852890460196) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 1144026468625399884) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664485213765386246) (lf 6715425585324827770924) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906709733) (lf 9371954913417183887446) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3195211) (lf 15972810840) (lf 7453250302387237781643)) (node (lf 1433647) (lf 7822194185559232315408) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7896026214343152943150) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1044943975603830854) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 734173610343907344) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9372026932528314974224) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 8855401024664405458996) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395))) (node (node (lf 156136825651220) (lf 1144008874291871788) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592311) (lf 8855355976573503766558) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 8855446067257749012544) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456441) (lf 1044913185855569934) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 8707755005684329529380) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 17046683715) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 40136939708425) (lf 8264961094718503436332) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 828747552983023628) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743109) (lf 3342681) (lf 9002902928456405270596) (lf 95117487743109)) (node (lf 1466419) (lf 7527082309176361648144) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 8855355985369596788782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 675614716802023432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147925125) (lf 954870333050617872) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542185) (lf 7895981169550786134046) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426781003799) (lf 109963377180726) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662549) (lf 7674674273965792755724) (lf 16443662549) (lf 16443662549))) (node (node (lf 1843345) (lf 12080021539) (lf 1843345) (lf 1843345)) (node (lf 12819226783) (lf 9371909846634584522782) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 139651399532616) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902398014) (lf 127553281785876) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 828753596807315494) (lf 13356032135)) (node (lf 1400875) (lf 136354475565152) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 8265060173910305767468) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1107970730551590934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81604190059559036492267526) (lf 3178857) (lf 1062963868517204048) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 7527136352371890192400) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 9371909855430677545006) (lf 114912724066449) (lf 114912724066449)) (node (lf 110621361578709332567834670) (lf 135249057988616) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 7527082316872943042590) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 8855446061760190873654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 6051207674188580175886) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274378863047984037892) (lf 136351656992822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 100066832859176) (lf 581699) (lf 581699)) (node (lf 942181) (lf 8265105227498765598796) (lf 942181) (lf 942181)) (node (lf 2040033) (lf 8707601875600417259542) (lf 2040033) (lf 2040033)))))) (node (node (node (node (node (lf 286727) (lf 1144050660901912768) (lf 107762206408726) (lf 286727)) (node (lf 99517145063557) (lf 918841539252813888) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 7527172394363048755240) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9371954907919625748556) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740061023700435124228) (lf 3178809) (lf 114361557975096) (lf 9740061023700435124228)) (node (lf 11611234443) (lf 6198817656675055681552) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 117659287601196) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 882796796832153638) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938911371) (lf 3178861) (lf 8781695128555888640080) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 9371810759746200797200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 1144050656471924782) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735727) (lf 7674728314962298044424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159239) (lf 954870333990141982) (lf 12282159239) (lf 12282159239)) (node (lf 516139) (lf 1116991674238009374) (lf 516139) (lf 516139)) (node (lf 12691792317210438565960) (lf 1144050657008795702) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204444672243) (lf 7231862345302922264590) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 747687704002871332) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 963880284506996808) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 1117024660258422824) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 139654083887216) (lf 1876069) (lf 1876069))) (node (node (lf 110512261177481) (lf 3178821) (lf 129755660517446) (lf 110512261177481)) (node (lf 130303739125925) (lf 7379454313390888255504) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 1117024660526858284) (lf 15772246155) (lf 15772246155)) (node (lf 136904835670185) (lf 882806692436803640) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1225023080250834952) (lf 3187075) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857884217955877012) (lf 123154966773776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610195) (lf 8855355988668131672116) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194349) (lf 1098953083654438920) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416376969) (lf 819749701120606252) (lf 12416376969) (lf 12416376969)) (node (lf 532541) (lf 8265006123018195828766) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968363734) (lf 114358739402766) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 828752497295687716) (lf 10000375941)) (node (lf 31338833174565) (lf 14362894422) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007083520135) (lf 7822230229749414133804) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 1144050660901109872) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957189) (lf 3178833) (lf 134155988795496) (lf 1140957189)) (node (lf 96218744414351) (lf 6715398548333900709904) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 7527136368864564609070) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722466349) (lf 127553751547992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 7527028273677414498334) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 1117024661063729204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 9076536751577721241612) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081174635470870) (lf 900815593925050414) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 1810637) (lf 112163608428616) (lf 1810637) (lf 1810637)) (node (lf 1121531563521933496) (lf 6789140490831622602772) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 1107975676206186532) (lf 4764917767)) (node (lf 128105521160359) (lf 1080980471888609364) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 105564659515436) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 747682760227078164) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3318163) (lf 1044942872669519940) (lf 918813498284261508)) (node (lf 12282405043) (lf 9371756716550672252944) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 123156980039726) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676909) (lf 91268592222216) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 136350381768720) (lf 1237015) (lf 1237015)) (node (lf 101717107974313) (lf 6715398556030482104350) (lf 101717107974313) (lf 101717107974313)) (node (lf 118211661586583) (lf 1117004869988352054) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 8560181039900245147660) (lf 16712114357) (lf 16712114357))) (node (node (lf 319523) (lf 1144021519816441908) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 7084324435803647606824) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1117024662405906504) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114718399) (lf 7674737328758622568468) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 127553416003606) (lf 1106053)) (node (lf 125906229436549) (lf 13087801408) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 7822338313941447966760) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 123159530176596) (lf 1876163) (lf 1876163))) (node (node (lf 9740205152083120300038) (lf 3326265) (lf 134152767569976) (lf 9740205152083120300038)) (node (lf 15771984011) (lf 6715326490739862650896) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 139649520484396) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 1107976778201088038) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783705509597364358) (lf 3375473) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 7896107262643771342864) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898621072) (lf 7527136372163099492404) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9372026984762366017710) (lf 891787498916200456) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532435) (lf 136352529367070) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 7527091324072197799966) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 7896107289032050409536) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 8781388847497343172622) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 101166076067876) (lf 2483101701)) (node (lf 127005875314855) (lf 13691805772) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 7527055302971760164908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 1117015867118059604) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3342661) (lf 127557308317776) (lf 5033287691)) (node (lf 130303739076749) (lf 8855193839290336739344) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 7822230230848925761582) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1107986673805738040) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 8855391997673941401616) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 123157382692916) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194321) (lf 6789041407241773760524) (lf 16175194321) (lf 16175194321))) (node (node (lf 1515657) (lf 918828892922937388) (lf 1515657) (lf 1515657)) (node (lf 12953559221) (lf 109961766567966) (lf 12953559221) (lf 12953559221)) (node (lf 999920077649821850) (lf 8265096213702441074752) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 9372063017957162926262) (lf 7674737325460087685134) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 13221666949) (lf 3326231) (lf 882795692824231972) (lf 13221666949)) (node (lf 57728185999399) (lf 16107462768) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 1116991675177533484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 936833943771676680) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020005381) (lf 3539285) (lf 135256305746036) (lf 3020005381)) (node (lf 131403384938639) (lf 95667175669776) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 8265006131814288850990) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 78074452492296) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3556941829) (lf 878307490117713936) (lf 3556941829) (lf 3556941829)) (node (lf 9076626847213796245654) (lf 1116985077168144414) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 7527136373262611120182) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 114358605185036) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 963865983540641827) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 8265096195010743402526) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 1117004871196311624) (lf 6510338079) (lf 6510338079)) (node (lf 2007229) (lf 8560027921910960783380) (lf 2007229) (lf 2007229)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 108862791794726) (lf 11208302727)) (node (lf 128105521160329) (lf 1008923977362178134) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 1116998272247398444) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 10403102742) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401540) (lf 3490145) (lf 8707800060372300988486) (lf 918828891648401540)) (node (lf 16308953267) (lf 100065222246416) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 7896161322331974303790) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 107761266884616) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 774708756708950046) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 7822203200455068467230) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068439) (lf 131953610063926) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547861) (lf 9076734909961325903884) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 1116987276862521384) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321425) (lf 131955086458956) (lf 15101321425) (lf 15101321425)) (node (lf 2089185) (lf 6125057705276382412822) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 135249997512726) (lf 1597573)) (node (lf 8412526037914533249156) (lf 136352328081472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 131952670539816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 123159664394326) (lf 1892547) (lf 1892547))) (node (node (lf 13490004103) (lf 3522875) (lf 13154058308) (lf 13490004103)) (node (lf 59926403964965) (lf 7822131135164449013776) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 1117009267363840044) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 13959913552) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 9371846788543219826704) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 8855301945472603127860) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 936823495189987336) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 900812295390167080) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 8855256897381701435422) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 112163071557696) (lf 1007711) (lf 1007711)) (node (lf 136905775308983) (lf 7305658328797149446158) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 11006574628) (lf 4630618117)) (node (lf 127005338427527) (lf 1080976073842098252) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 8264925065921484406828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1144050659022061652) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3260743) (lf 135253889826896) (lf 11476787339)) (node (lf 1062952877763674252) (lf 6715389541134645952528) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 7084369475098456277038) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 1044942876092203076) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 3539327) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 1117010364996435984) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 8855392017465150701620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145169) (lf 82472767504396) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269899) (lf 1008900880973791267) (lf 1269899) (lf 1269899)) (node (lf 1548469) (lf 112160789856286) (lf 1548469) (lf 1548469)) (node (lf 794717) (lf 8855401031261475225664) (lf 794717) (lf 794717)) (node (lf 136905775554745) (lf 936826793724870670) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 9076680879959936892964) (lf 1006706695)) (node (lf 57727112224777) (lf 2031683) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 7527091331768779194412) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 738675560435449868) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 3211609) (lf 936849883469054008) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 9371729694952907980816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 112161863598126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 7674512142180183867400) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12147925139) (lf 10939924496) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 8855301946572114755638) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114419) (lf 130851279847436) (lf 16712114419) (lf 16712114419))) (node (node (lf 1581215) (lf 819754099167117364) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 123158724870216) (lf 15101321431) (lf 15101321431)) (node (lf 134156258083004) (lf 101165002326036) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 130853024677926) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 1144031966183538774) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 9371846803936382615596) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 936833944711200790) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 3195235) (lf 1071965570348023878) (lf 25840603766799)) (node (lf 31339638579237) (lf 1116992772810129424) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716465226405969936) (lf 8265105211006091182126) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826438324271) (lf 127552476479496) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044238822162438) (lf 819744752982736926) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416622761) (lf 9371729702649489375262) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951382) (lf 1117009268034928694) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 6124985643284297842702) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 1008906383028650038) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581241) (lf 9371729708147047514152) (lf 1581241) (lf 1581241)) (node (lf 1843409) (lf 8855392030659290234956) (lf 1843409) (lf 1843409)) (node (lf 17114800321) (lf 7305649325995941199894) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 91270471270436) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 13422362659) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 1117009267095404584) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 131956428636256) (lf 1925283) (lf 1925283))) (node (node (lf 11342520453) (lf 3473729) (lf 135253084520516) (lf 11342520453)) (node (lf 11068532857727317475340) (lf 6420223621556246741008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5167996939) (lf 9371909854331165917228) (lf 5167996939) (lf 5167996939)) (node (lf 128108474212521) (lf 15973179502) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361882121) (lf 3277175) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 1117004867438215184) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 8855337974269622157364) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 9002947931467330224136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659209) (lf 1144021519011135528) (lf 10134659209) (lf 10134659209)) (node (lf 855787295240175770) (lf 7527136360068471586846) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810635) (lf 1117004870659440704) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 8781397854696597929998) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 134151425392676) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 14227767331) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 7084360466799689891884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 1117024663345430614) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3244363) (lf 16375513176) (lf 1155085)) (node (lf 61026049810447) (lf 8855211853688846254096) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323595) (lf 8264961095818015064110) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 114359611883600) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 878288798419763216) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1144050654458658832) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 1117010367412355124) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896947) (lf 6789140486433576091660) (lf 7986896947) (lf 7986896947))) (node (node (lf 156136825651212) (lf 1144021519279570988) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592303) (lf 1117004868377739294) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1117015865775882304) (lf 15101305037) (lf 15101305037)) (node (lf 16712114409) (lf 6051207677487115059220) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 9002902910864219226148) (lf 1543626759)) (node (lf 101716168335525) (lf 17047249022) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 8855256905078282829868) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 698140415144149006) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787525) (lf 3359067) (lf 9076689904751377694788) (lf 112709673787525)) (node (lf 3691421747) (lf 98965710602256) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1117004869451481134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 90169080578056) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295408773) (lf 963877532305375248) (lf 14295408773) (lf 14295408773)) (node (lf 1405154423445291048) (lf 8264916051025648255006) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 65426780905495) (lf 7896107283534492270646) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 7305793435686459179020) (lf 16443662517) (lf 16443662517))) (node (node (lf 1843393) (lf 954862087988478004) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 8855446048566051340318) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 7896161336625625464904) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 129752305074196) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7305793449980110340134) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 1144037459110920227) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 8855355984270085161004) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 747687708499165220) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3211625) (lf 1071971067906162768) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 105562780467216) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 8855446057362144362542) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143666995246) (lf 7305739390291907379208) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429642899) (lf 900827138461597726) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 98966650126366) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348821) (lf 1117015865104793654) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 82472901722126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 1144014371850010678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 8264961092519480180776) (lf 614467) (lf 614467)) (node (lf 942183) (lf 8855401037858544992332) (lf 942183) (lf 942183)) (node (lf 2040001) (lf 9076536757075279380502) (lf 2040001) (lf 2040001)))))))
set_option maxRecDepth 524288 in
private def p33785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c02a80090002460c8ce8f9b1eee3e74296862d1686106c7cf88a90ce6203c22988d70a9e16228cec1cd0221460e242917d8cda4652436c13f073d033632a862d000e00048be8689019a24140fe881d903a21b205ec1b70179450e2968b438012000431686552369070e19591432362070c08b81d90a1a1c5c28583dd023e020c042805900b6017402b80550012001c000919d201240047bf8405090a07bc1679183201e404c31686550d0e23fc40788671152106420d84b3019a14b4295901103fa3f0480a8ff1009a191418e8219055a2d0a8d8c11f010a46c28dbc62d236b1a248ad841aa36714b40659162a363102c02c805b00ba020402a8009000242848059071080a06740f7867b1fb642b48ca8453048214b424d854f04c640d431c858922be106a8d7c5f703c146b648091ab921623628bfc74505e5070e2fb81c29807045c2a785710ace032c02a885d22fe16bc60191a9817204328d0c3011a7145fe7ee90b90a5a458a8a1c11f00b2016c02e805700aa45fc8a191a0a34f101422651a1a33a402a8a1c05900b6017402b8055228646748c451438956020c042805900b6017402b8055233a40248a19000a33b07340c28fa5230e3e4a8cac405089d45fe08f80bf0386045c205805b00ba015c02a917f0bee42841969070a313402420291aaa2f719cc33d82d28387070c5cec11703c10cb620291a88387075c08b80bf010a020c08f832d0192032c0e1485d921e398a413c5c70b5d12fe10180268387015c02e805903be102c195805b0102015425f81c307620a1415881ed10ba465428641c383be2d6463e81c3235a16dc8b744bf80ba01640ef83d308160cac02d808100aa209c1d88285056207b45ce84bf10bb428483884050cf645ec22744bfa29a1b8c205805900b6017402b808100aa143c25f885d2012450e8ce8f7e90bb0a1415881ed10ba450a25fd14d097e1b5c37486e3050a0ac40f68e8320de0b4c1cf84050ce61c343f2862505d646228a1c2410cde19ec24b4b9d86fa06948d3485da29a12fc14282b103da450c5ce82030456098c24b840508a605fc2b68027036e4622413c05900ae077c5ad81c310ba209c47491ad234216dc64451ad8b9e32228d3d00922e640028cdd19b10b946862f48c88a3331bbc16b517ba2f6126a8cac3b10e6a45328b7d16f10b9300e1e28faa973b09e4242906e96f31ae43864b43850a06cc0e6810720164024800850d004e19ec1cf86d105e218921e2c65722b90cb608f8083010a016402d805d00ae01546019195078e0f141de8117017e46645ce8b4316d203245ab828522820cb48d08b79033a07840658b9f09f2107c7ed81531745467e12186750cf21fa28ccd19f2332100c8d391aba01240048d4c67b089d469e0e68185089a3e928d2c6790481468e0f78242865b424c8038405034a0cb28ccd19f234207348cc51a1a01611fc804519f9f46073480351999f4e11fc7d2432da12641b480390830cf60cb42298571213d45fe27c917f1f4e12940864c03a32a0f1c1de8ba1077a0f148ca8cc9010a4654064811f010602fc065840b077a300c6c58c671b2e0a148a08d11233205240a98da30b8615142d486eb09bd466602c80572332016402d805d039a402c8049001233b1214167900f22fa404a8cdc92f11d146667bf819d1ef1465e0ac815f004d465606483c7078a075c5b680bf01960f1c5ad8bb723270ec48c8c6eb2299463e14282d6a31b170c2a2518b880a114a8c4c285229a0e7c26685af0e9605141795187880a19ec229518583de19ec1215183a01a07347d45181915224a4444517f8b7e13e426c517d8caa4572424c90b109145ee1318240a2f316fc26c4885910a211a8bbc009000216348af8416a2eb24a445451738cf60902468c92f11a145c68a288ea90f324ac43c516f904e45b647485e891a723c4469516b915a239c43551698b8e137a8b3c3b122994596353849aa2c70024000841722c316248afc8a9110b24a446b4853910a249442a481f903e214c0de515d8012000431684190d12456e454892911fd243e0d981b702191c8e4878722a2b30a1416951578cd61aa2359c2850dd2081415946b18d62182435951558c2a186c386492d8c12182c386490f925a24bc487491182c610ac2a64821904224428a9c35322a30e6416d514f83e207cc1cf514d850a0ada8a5c4a50b5d45261dc86eb0fad048e410883f0245451e44e91459256214a420c8a10246208e4118840a2870ed414282012282133c159514184020ed415848839256220a4a9c407081216ba4a8c95312a2009a89fc5150ac544f6071820b057144ee1739139850a0ed41cf51378c9610d289ac92710dd1c5688c83ec8e271c4c30987148223044400c8112a267226c1f35131926e228e1f38825904a228a897c80b11ea181a43fc91310fd21f6497887c827b04f4013512d8a2e151a13bc20704ed44ae1e083eb22530724893c89b224b24bc42e51238392448649a886391e2218a88fc92f125944761da82b2a2370fac88cc92d125e226a88bc5cf179544561df8859874e0fac06488a1037e208c42c5113819206fc41ec12310a624ac41e43ef87de32040658ac087df03240698b1e87db0fbc1c183eca22316dc1d381bca21f173c1e081c68bdb128c26b45eba21e38922c7c5ed0b1e17aa887c4e91be1) (ReplayFast.packedGroup 6 0xf1408780110042001c02c80850106403c8a18fc10caa002406685250a563fc480a831d02c90f16003805900ae3dfc0418085058e0b3432a8e6f03de457400480cd236612cc2958ff11f82404480a804d063a191410b8219044e0ab41cf813f22fd001e08f805d078a42841e2805b00ba001c837453d8a7a14fc2d746fd8bbe07822b7c5ef0a1d001e1e2805d00ae001c7d241c38cde0902003c05d078a001c74a8055022e07340e1919d021a0b34010819b067e0e7c08b83f5235d070e05b82c70215001e2a783c50386020c042811700ba06740d2818b1fb2428c8d99093233a0b3416382cf00ba3a540e681ef00aa04348d48011000e19bc2458f99048235842f786a30a1d001e02e90a9210a3f6474a81ef0102015485280072066193c2b78c010482085410b867922720c443e3456f8c9e42a485286552146421474a854f03de08ac37e8f950bde15bc8558c03110e222c4058815123624043c185fd0d111bf6201851d0a2e189437e843691b318fc355488d867a1eb2004c009000246da423c2ef073d20662e184dc838b45bc0e2456985ce0d2a1e2c19d078a101408f8083010a045c02d805700aa41c47e990731f6a14b48c19075168646cc83b854f1eed0f1633d8569078911361db83b904310f161e2811f089a425402b8fa70cf607bc0e18083010a045c0408055230a090416782cd2006069413d8051215a069485790b30caa073474b840508a646a42a7856d0ae2159c2d788190e2e1ce434591b512021494413c81511b2162240cce970b5e1fa42fa90ad210e206440387cd0f8d2066028864f07c60d84413888d086e206429288db0b11113608f8057078a3e9c08b919d023e015c1e28fa7039a3a5c33d81ef0386020c042811701020b1c1668f9d0672089c19f9087073e102c2028055033a062c7ed90ad08a214b424d844d206a190c42382f504260ab41d881e12162177c2599176908f0014000884706bd3e761e291b08ad3101402a85689ef319ec42ec4050ad3062c229444d8c720024000852d05fa106c8c0835e878b045c02b8055078a398c2b4844d1f4515a602b83c50cf60214202805508a63ea42a7819d23663de21e2c67b080a070c0418085022e015c02a81cd233a46a442e919508a60b3c23f856d0ae2159c1e2909f213a16bc2f99183213219740e681a5210615a428687170d16240440a888b18070d8447ac3e303c115a62f984cd2136078438c83e30d160d84480890b11150f1602a867b080a114c08b919d059e07342b8856d0a9e01548c18083010a015c0ce8c030be615a41e290bd23663f822b4cfdd236642e21e2c1170caa0f148ae84ab0966143439a90ba878b045c2b483c5095612cc8d9850d0e6a3f7a2b4d1431fc5070e08f805900ba070c2b4900900b2402c02c805b2002016402a867b1f3a401a2b4c11f00ba23d4850805b00ba23d42b4906e9f3f100c0f68051004d3e66201848b0c82406421a8c418a2e16ba2b4c8f5022e017402b8569233a3e922b4c8f500ba015c2b48fa4800f0bf40034569859e0b1c15e8568908f055442388888dfb13243604007800e000432a862f1f3d15a602e88f5034a42140ce8fd90386424c20190a9039a07bc1958083010a045c05f8055021a46a40088021033615a424586410cde406421984350482132428b854704c6429c3609033056a189417e82990ec231022b4c54f00ba428c0d284031d2a0cac0408055214a19542b48f950bde15bc85586fd214e191c264850d086e1c5c292868b235a16227cacf950b5d15a620185690a2e42ac37e90a70c8e132421b4f958a9e100c0f7859d0be6131c2b9850d0cf21c5c120868b04f624043278815086e2364292858891eb070c195811f022e016c02b805511ea46147ca919d1f313e561959185022e46747ca8e61089b11fc2029195089a1824309856d0ace40642d784bd0952004421950198be6131c28548f591ea070c08f805b203241c28dac64709a210da80cc11700b6015c02a8fb5880a41b47418f9308fe073408691a9232a113400886090ada159c21984350b8616ba47ac1c3023e020c042811700ae02040ce81a511ea3e9c02a867b212a3f6c8568fb5215e400e2409194910b00140008884908f24a44234fb5859e42cc84381cd065601540f7867b04820af433f827b0c9e01447da4909924e24227eac3af03c13ed674b840500aa114c8d4854f0ada15c42b390b70b5e1bf485884d1086e149429f8589216a236c180862b0e7a1d5448cc819123123d60e18083010a045c47a4f9f8d1207fc7cb88fe91eb015433d805711ea3e8c7cec47f23293e6e3278051086523d602a867b057a101402b81cd059e21748c191a9232a114c23f856d0ae2159c84e9099213e16bc2f986fd2136133439a850c8dfb197400480070c521c6435b868911fa202c47a89090c0e1dec37e4f7b91ce22b27bbc67308a5070e0e1832b023e016402d805d00aa3ddc7bd9019230a400a7bdc11f00ba0674850811f010a045c02d805700aa46147cc90811faa073408580210336153c8d94f7783860cac02c805d1eee402419581c31eee016402d8055230a40027bbc117033a3ddc8ce8f7a910b055444285889f2f24a44334f7b8106021402d805d00ae01547cb8fb11ef607bc121852d0cea19bc7da8b431f653dde02a9185080a020c042811700b6)) (q (ReplayFast.packedGroup 6 0x10fa269c64709a544ee1eb913a84cb01bc13291f290eb226443a48b9849e22e291ec6712479491635c8624923300ec445915b23a9213e3c18919109d02461278091201f403c34451a583de0d1c8d2524388a622ca913d22702ed47ce0f791f2a48314d447588cb9256232a8eac3fb0c5a47528b9c03101191d0e8a383e48a470ff48b941438e8616bc0a18522a47f15646ea441b87f6106a45cc1e70cb622e2903c3b7073d47a60f39207058247a291ec7e10f4d48ee08c808aa37318ac8dc523783de48da91cc02d011945ce2ac8440867707bc19d9172a46f0ce48b951f38cf247ca91ac6b90fc21c32919c07d230d46be8d78830a41315ac90448a98b86151a005c00b01fd1996126805b0cca22a21e2c5cd078921be180824d066221bc0484835924e20d2448c92f11220e22426c84d121620b28fac66d23e948c63a087a6916b22d490352238ab2488a917c73d115948b635c87250dd910f61fe843ca457186c388522387fa09343339223065e47b22fec3fb0bf9113e202866d0912113a490c1ef22e522a6048873d0f06246443a454d8f2e0d3a0e1c1ef038515262a4859d0a9917f6296803b0b12235c46d892911ce22a4490841b0bfa1e0a90cc069243148a609d852d02ee1624913c84f11322372912c7970af110d62018434a447478422048b581fe20e445a52218cd61aaa90fc5a90b4a15ca90ec39905a147de24791f6a43700ec296813b083605dc453884b924e212a45cc32f0445134e201804b09a522b645c88ad0f0548668f391e10123079c0485217915214b449488d70b19485609d8176a427185c30c8026a4230ff419b91cf23da47868f088b8a41f073485e520d915224a4415808ca417101431e804b0902134e26a84328987134c26185aea3eb19048fa52098aca16ba903c65f087d481602380e6a4071c34900c7870c4947fe02e91e6a3fb0d041a2839ea3f71c948f8492389021ab248cc899124523de49488f70c0d22b64738920848307bc1204751806214ac7ef8751123222b28fcc66d090247de32086aea14f079c02d80918cca429a047c6b90dd900060478001012147d624086a8a3e70cec12051f18d721c42808d14510bd1e16146839e8f03404445445ff8f0a17fc3c051ef80623f7a8f6c1e70cce088a042c66f010947ae1fe81e70cce088c220832b0a9e1eb28f4c8b923c208828f3c3fd0cc6155c22051e5809e06c2342c68510e9472632d832f2392403c8ed51e3a2ea22ca8f0c8e710e5477e2d284d6a3bb19c43f0917f0c361c3a8edc6290d113f7e1fd86350a56106a2bdc40509063f7a2bcc5790b4615ea196c07d0659476628b8576a3af1d043258624a3ab14b420d5137880644da8e9c04722c5241619b91c88d0b22644828684a3a3471445b51cf8cc6157c22051cd811a20be473882e86a319dc0388450869f0d3c1c98350a39718fc3e186ae9237079448d51c983ce471a41cc91d1071471e32d80650445112e202844a90e321c48e2c90b1099470e03b844e8653081c0b1832586520e3419251c18f9217341e787dd237f44840e3517380fa45ca8dec1850bb615da8ddc48b0c821aa2108c1ed009208427abc3c10b9e20527a9cf531e9e1c747ab487b922621ea8dcc6590d1108663278218a36f02c4072488785fe221a8dac3d7069146ce3118026a36343fc87d871921f946be44c890483fb079401a829903f946b63a0917ea16702c408540e9816203a23d7c7410ee91eae3d586150f5d42c685890b30e3242ba121c1ef0cf2090a8c4c3d3231d4606087828701620ae244bc9370712229444b517f8ce21f843d4517785660aec14380e6a2c702c4073515d836e039a8a1c5190e9924564948914a17b02c408650a983e20a1c013500780ba401a3f3c7e707e2201a853c3310445427e333843f87fa10fa84ec869122f242c48b509b85ce0e7a83bc1ef0cea189280cd13510514056045886790ce4046494882aa01f44d447e500787fa10fc801c08b116322c449388289fc30a14168492589ea2aaa466c92511993f7e02284348e8f18943a385ae9fbb19a43554fd98712226c49788909f6b0efc1f34fa5874e0fa220cc3fb08313cce01a803d1e6510ee1fe843a9f3b249c4584f998b4216b426c4f9583ca07f27bbc2d10e21300e1fd862d08da10625a1c711050a0e7a3a1c7430b5d246e17e862f007207fa445c62d08e21a22443c1e700ca0cbc110886f86be21bc493888681df06142ed81d281d703ac00880ee902b16442f3480f8b86107c26c480d8ede1d74312480b8bd216461f584bb91de23c445044b7896e164425d45e38b6616142f145718b8a1d943eb453f809e10c2229c00d101e20320e8c07b03a10f162f487df0637447c47441d1880a15c433b8452839f0f7c3f441138c8210ba066c64304c61ab2042c1ef0672099c12040098c5e07f2003c05900ba001c8048007023e0164805800700b2016c80080090cf607bc202800700b2016c02e805700aa3dfc8c490132306114c23f82cf200e461411f836f000e0164042900d0a9e46cc7e080571efe015408b82cf021e02dc0108011022607440e7808104f640342a78e6f01060d043d1839f0e260c6c394816520221494259916281070d342bb82e70a2e0592004c67b080a001c08b805900b6017402b80551efe46248c1845308fe403c2a7900d200e) (ReplayFast.packedGroup 6 0xcdc2ad8870966b196c7a388fd226a06a432d8b3511723fd448c8fbe9e8f1a24345862b0c5a1c7482a90530e821ecc91e4b35a092196c59a4f438b7e135a0adc15b028d3d0601b91129e7f18d420d4bfb97f640ba79dd0630ab641a2795d0370ab641026afc38b06a51a3634680fe94470114320843291e319ac3de86ae812341845118091007e068c4788d5f1efa3e2c7c4855900ce06a409781af1eea286c7c28f81065e199c90a91d10881357e47890611446024401f81a3035204bc0d78a1b20663fc481b80630ab210f445b91c5205e407c7e2832f242923c68308a23012200fc0d1903511e201bc6af8f7d1f1a3e2c7c486590ab2019c22088b71f3a46ac47e858b025e02ac587824509ea1a2a6afc8f100de41845118091007e068c81a812f015609148198ff1206e018c2ac8b0f087a22dc7ce9039235623f434584f50b1523c60d79061144602440d181a911e23df47ba8f851f1a3e047c5924b1f1123c64788ff3208a48fc82348f19abe37544789211204923c602f832f11e247a4127905b1f9e427c2ac8de5916e471490a48f1865e46e482d90591f9623c482e92589abf3fe47fb8fbf1ff63fbc127865b213e24647ce8ff511fa134c8ed8ffc97f70cbc8dc4b35a0863f1c8248919208d2bae39586a8944741849114a1b84d201bc05549298cd61ed4918491f95ea05bc59a4839925240ba346c8391021024634681a3206a247c0488f2b1f0e3df47c584af1abe3e242ac8dcb03523dd42968bfb1bbd024681a868d123e068c048905f03522bac81b805f206a48fc8268f431f960fec01b80ad095e04ec2968417114e202450d8a2317f7170c2a285a909b12bae7fb925d1ba9024681a868d123e068c92b90350d1a247c0d1807106a211440d481af069e024402f8aeb209e418c83390271bca411a575c05f17f62bac08d8f411e7e3d1c6f28f3a97f741a4814833724b52bae57590431f8e412c81083fb0c5a0cdc5fd4aeb95d6408c7e1902d07f618b41998bfb8ab6486a575c32f049e2fec0518aea81233fec7f98ff51ffe3fbc3168061012137963168090923f247c03889132392413c23690629abf3df4038835108a23e447c083370ab6357c6f2925f86e60d3a92ecff90aae3ffc3dc8ddaa4b7156c6af491d84d21ab2346d061123a068c92b468b8d1a17e434552579baa40cc7f88559206d492e127832f0ab221c2908c559204d47a68239063049e409a8f0c541226d418603891a69e8b37940b78d60923b40d448e8f4520be3e2422f8f8aa0bf01c44894f45a49601bc0388095012624740d190351e8a046c0d481af20be418433587b523ed4186908834f20c13d167a1845f1e8941868f491e120b241842ad8b24a3c3117c81391e115dd492e48e8913244740d49119032a0cb17740e9505fa4220c9482f845f1e8a3f349259064a0bf3d0c7e5905f2497046c1808adea447117c81b5211a08a117c82351e99ff2117c7fb491da06a47a4038891ca3d7129405e515387ae454a8f4d035234e24728f0c32f06623ffa8ebc4af0831473e08d8f3ca39311dc2359050a0bb134c82e51b9a13e47848f6519f8c7a1aa2889c4af180524be32384329257455491e491d923a41642309062925340e4127901e924f19d411f491f923e416422b904e923f11ac22f904c923b11dc22f905a88a319ec22849138cda1142488c06923d5050e4a981428ea311cc3a8490b875a444a048c65b012123ee32f91e891f301a491148f1849e4722477c1ef233d239e201925691cb11948dc466586621992437c05b10dd238e20191d691c301a490841e587fa473a004c1e50011237e2e1891083ff07940ff441787f6105a20ec3fb083908960f38224843f079c10f444187fa1102110c1e704411f763e487dc8fb71f243ed47df8f921f7a452c4712495216e452885a9087229442148bf91e222fa44cc8f111dd206e44c881a911f2264447483b913220ea418c899106122064738880902f239c40b48db91ce236a462c913118921de4898876907f244c41f48bd925622f2409c92b1025230649788c085cb242c17248c39216247a44ac91d1129224e49488929013249c404463b91f618ea303c8f90c0d166647285989183237c2cc48bf91c6166245ec8e10b31128646184a0912b22fc2504893917a1282440c8c109410e2644a83889027224c1c442e591020b92006c81300192046408800c901320240064817902e003240dc81b001947fe339844aa3db01a48f64351880a0d428e1c46723fd18ce20291c2843307b410c41fd8c6607f284fc069213d3cce01c8f3281df06cc077491b84aa246a29fc4030a7d11360f6844c8227100c08940cd8cde03320a3c1b5028d0a460f88290847f07bc11f423d83de08f2254c4070951085e0f68216842707b4109421583da085211dc1ef047510c62018430886f100c21b4451880a1142179c1f305e5074e0d981d28867100c219442f880610ba8d2c0792349021603c8084a30b01f48c24f9b88063e6a8a4c5c722914966812904d0cb6246292bc4cb086549561cc83950695494e1678712a4a3145c2b9500f82f6009a48cc47112310aee3b288068447196c0f3900f04450ad615a838f0575493e2419194a38f03e40b8487180ca079c90a8871238d475623891d4a49b01c48ca524b80764752924c071248f19cc8ca51e3a3c6))) (q (q (ReplayFast.packedGroup 6 0x45448782bd022e4062976c21503da183c01352eb87820fa24d7c1b5036e26bc4d88026a5d3120c2408274825704ac08552e780ba022a972c117121d4b8e1168278904f155c41391e6a5c3034c0df52df844e4b761b78278a5b705841bb81b08db7161458a46cf8d9e1b6c31252d9881210142ba52d78bb61e5c0cb8576a5ab08ac33e52d38d7a16ba0cac18f032a009a968c4fb0dbe171c28b841f256e150c2f6880ca59f17343e485b711794b3628b8544a5970a2c16b52c98806101c26b46cd8db21b3431252c78ebe1dc431252c58c2a18243ba52c389361254336918aa5831b7c26f52bf8b6e4ac295ec5b7256245c42f352bb8b6e4ac495cd1710bd1210e42188f2a56f1a3c95ac44309254ace2d485a50aed0e160e482a3a336179a14fc2a3070a0a7a958c3ad019206fa1eac3d507c2201a957d0e31e321174876408f8e52023a93dc38f071608a493d42d9845209c216ac2d9072a0b52956c6df09ad4aae113834ea5471e8c9514d219a420d5c6b052a98cf208f2953c51f028d4a9637a92a0a547062c1a652a1879e17543ef523f8e9248fa8ccc0f123314a7e03c823a84271924109529d84fe0a8294dc23323694a6636e86d10c494a5e1e187dc9f6b0d747da529584020ba418f40d781ba035a949c091069d4a4637a87de81af035c013528f8206066a946c5a509b94a2e3238434a5131ddc0b3834ea50f16a426e528582c2151a941c64b08654a0688f87dea4ff146c0a3527d849241d293dc10305a1233e42d88cea4f30ac493bc649042d49d63e582b2a4e7080419052718a2e15d2937c075004d1c8e37a8722a4db1b8c935c0e1056d1c8e39187dea2470f3c89187dca4d319dc225526787320aca932c5170a8516561ca82b28973165425c52638efe1f72469c8d31269498633b924ca4bb150c027892ea4b7059c3bb834ca4b3089c168525780f6469a458c05b08ce199c04688b108814586296803b22c2106a925c6432487010c10a49238c82248a91dc63f247504f6039813ca40f1dd41739206a47f04fc179458980ea162291ec86b105e001e003808ca47719a439587bf0d55483603b9246a3ab00c49068fde8f0300b491c878123a93cfe2998f3e812301d4048522b8cb6222a914c61524553e4601684731f21475e44d83ea8c9f193c8eb4317809a0c5a911c74505e5486e026864d063a085a90bc04b086148462b6918aa41f193c0288436a3d31afc14851e18c36182c3ba51db8056015c91d4007800e00028ebc05108693df67be81fea3a304a490740e98c7210647ca84ab052603a2473c6410916239a8e7c04f23c1239e02588e69f1f098c7c750578c82415a18bc26b0c860c5c10b511385fe444a8e4c63f0f7e1aa28e3c07b22f946e631c8418a0b319b482c505b8cc200ac08c905aa22718dc0ff509f8c72475a834c65f0056047c803506782c20c8a831c4a30d814186173834c9efb3df40aa505f8cda12048e5505d8cc2016c08e905b858240660459019044141662428632a0af120421950558cf608fa829c65f00ba00ac08f9051887e20ce458808881ab20cc06a504f80760bf40ff504b8c9a085a824c2e707ae0d32822c59b0aed410e1da914ca05b038426d502982c244b2812c17f028d408632182149fff00f431c8f9105fa22bc40e81fe9f2314b420d4aeb8cd22baa7c7c66f0c86090411f8217227608527c6c64f042d3e2e32782149f13148c2ac8827904e22da7c3c13b015a00cc7c2c3fd2486148a7c0c07122f93df642488689eeb17dc28744e180b6094491c44db89b6167c27045fd8ab2198c19985fc96731f844954b37966e2ce46f2c57f1661249e37187388b130b3c33a91a281230b3c49340639f3a10fa030c06100de018c04891871f1102460318061012211540548f8b0b123e3c32f81a31efa019c2ac8523116e471403781a9035e3dd47c2921506560ccc12086791f2116267c580a907fa01bc22a867504820cac0d481a31eea3df40338559242a471445b85230bf2196490d8f8d091e3e1a291c0670a45088e47485e680c701842c4826900de19bc120832b012211540d481a30446018c81b8ff11bca3f125fdc5e7117a23aa2c4cbfb00c640d421c809108aa124c0228fff239e40e481b8659087e22dc7ce91ab11fa3e0481d864709aa10dc29281a3204216226f2c5591bca10f27ffcbfb1ffe40da810c5591fe13ffe04880a5164a3ff62ac8ffb83463fc27fcc71d20793fde173831e9feb0bbc8a14bfb97f640ca7f9c28d0c493f362a0843697f70184037918681671afc05982908d07456c341406180c23e0a59ac92d1fb9018680f809108aa068c59a81af206a3fc41fe81a900c2123c333909f206222cc45b88bb238a46ac43a8fcd0ab23f2c7e24b35812240d40d781a303520184111c4892065018622a883900c23fc45fd901e80c3407c41c806108aa40dc819848304462cd481c4fef8cd218f439286aa9fa318f43554fcd80c2079c0d781a30352411c7fc8fcd065e04ec01d8225238e114a7e7c4f51c313f2e29685889f9318fc33587b50d553f1e1ed839e9f8746ac45b4f47a3ce155c7a34fbfa28a44427c0c6290e3e1a0a7a3c8b72356162a79dc673231522e603288b890e3485c4524223844641448348ffb1e763f3c19b92288447196c438862d1232088c7df83371fa121c67fa90571f92) (ReplayFast.packedGroup 6 0x3a0401a8391073a0ac430f81ef013a044c4d7863d025609140d684550d4a1bb4255833d1d2e3e64974848f1d2a392402e823f023e20a4045433d88aa07b4740848b090a3a4c74a8639047e229c20c41ad83da0e441ce82b10c3e18f40d687330dda1aa42648e9303da3a041c885a1073616ac8e487c51d42150c74883210a560bfc4ef41ad83de3a0c0f68e8107220e74158861f0c7a0e5c1cd87310dda1aa47cc84350eca3a843e287b91d220d2c1908ea505fe0cc44eb412b825639240d6844f1d2906b604e8113135e18f40d6845508be1ab43998e96835b04ac7248e5903da3a0401a81ef1d060e441ce82b1013a044c4d7863d047e229c19e82471d2206b4749909f1fbe3a5c7508491239506b608985a10b5647dc24787c3086a06b42a3433d8b5a16844ca899701a6123c24884d9133108fe0f78e8300d2199c0f68e81036a06cc89a8f9d0a46479c2208e6f1d4a153c0cd833d06563a4412391ec825739640f68e81006a07bc7418391073a0ac404e8113135e0204124805b132a2fac06980c908aa26644a084fd026e3e64240890f1d29044e0da81b7242502764d78e59073a0e5c00b80150052044c749812b048a02747248e9908e60fec11f86690cde19b43358e8305a63a54752805b189220cc8e1423f9c923a4c74c84730e6618f435686ab090a1ad474a86b900ba08fc3a892e501111d46239882b105245d47ce91ef23863a843da8ea4847f017473180ad0232398c1ce83971d3e0b5c45a823f05823a0a1fdc1131d2602747248e9908e604ac1228029002a005c4d7863d1cb23a5c7cc84af123a0fec35c8fef0d6b189439d87571d4218d43a843fb9d323a4c1fd863d0b420e6c2d58e9f0e621aac3df87b91d42150c3a68ea50c6a14ac7ef873d0c4a197451888a70d6a44ba48ec09d022619b448e8e95092a31ea48ec39d072e06dc0d986690cde0b4c08a409d935e044c09582451d323a4c02180411cd20e441ce82b11cb216842d5852d0a8a247474b8f99095e11ac6218dc90192027458d491d8c7a169c2d5873309221ab4336866b1d2a3a942b984590aae377a095c1131d2600a44d7863d0b5a0e741c885a11d3204ac39286b90cd22474724804300820ac47408e690dda18e429684ab09b2107424888af0d5a2074137904f1d2124760958669135e18f400a80170d7218943928e9902263a4c0148e5908e624748c18e95000e2fce02e8473105620a48ba8f9d23de479c75087411d4924760408e991d2639642d085ab1d2e3e64257891d0dda39a40298545040614b4607491d88e600a40268e81213e22bc41880068257044c7498e99025639242398029135e3964003882b22ea47bc489c7cb1d4104ae74c81131d2626bc31e8e59073a0e442d085ab008601041588e690a8a14b44898733092204ac337891c82573a7c1ce83971d060b4c0958e6305822fcc619809b01922b42489c1131d263a640208e690a5a16ac2d085450086396474b8f99095e303c7408e69073a0e441cb839b036e06cc04d826904de0b4c748831f02160bf4731811b15b9044e4d78e59073a0e440288045009e0ac47408e491cd2244c0894c7b9d2e39242318e59023e04dc5854c49836e06cc08b81190216398a089c0451c9200a474c8c49022619bc336866b1d063a547528557116131260228e490c7a1154210848b09023a5c74a9053245a3a7a089c0451c92013c0288e810b4216ac6248733099246ec08987650a8d312674c80290c7a3a5c08f8479000220ac7cb87310d5247243e28ea122263a425f5c63d0e621ab2489c5a70b56091412982491d223a0c8f980850cde09047528e6f0656016474c85770ab648548e288b723863a542408912935f0e741c882b7135e3a7472c8beb1d2601147248e9918921154233847d18f531260228e49009e39a474c80511d020a6401485a70b5648f4122825704a609248c38e9b1d223a0c8f980850cde3a942bb8e6f0482156c648815306d2312291ed23d03f9461e0228e4900a23a0402785a10b5610942a38be904ae094c1248e9b1d223a0c33791ca97d7396474e89af005216b42d085ab081618c425984df17d60a647408043009a39247348e990a8a11cc7c8852d115e372441880c9000e0224122805d00b6016474a8e831cde461c221818b048131ee9798e9a97d716842d6840b09be396474e84b3135e0e441ce82b717d60134734840b0b4216ac63d8e989ef711cc74c4beb8b4216b420584df1cb23a7425989af00520e441ce82b71886014c0d58e491d0212cc3188e9104a607f45f5886b04f63dec20c845508ba4bce8be8e9498873a040208e6918860bf40d78e9098870e441cd8c42a5e3016404352ef88aa0002621cc43035e0c7a63dc5450a5a31ea487c667121d4bb69768eb908f23aea976c46308ce3afa973c5cf0709406602c9214825706dc0d9812a943b19bc11f49b1836e06cc08a49af87220e7415b85ad036a16840db8e9d1cb226c47408299135e137c20189b3004d26be7408299036a06dc4d784b109663a5c7498403004e07bc3088e83086612342458e4904ea09244ca49b19cb23a741c8839d056e16b40da85a1036e07b47cf9019004e137c7498245080a12cc31880371d2a26c4064895525da287420c80a7115e392441892e6a5db116c22e8e9b04da392280cc1b5036e4bb2487c1b70366)) (q (ReplayFast.packedGroup 6 0x18f400f806503da1aac36886250e9a486c0d846b580921ad24f9c0651c92019445a89f31d011ebe31e87ae93e719bc31e824504a63a443d7c7c50f5d22d67418e8104923922005c00b02ed1ad632482af042901960d181a90d6a2fac0d782450b4e16ac03288b5091e12242ba89f31d2a39bc74c81b7036a01bc0f780270ab2291a4f9c5a70b5615d40d7839707360d247378a61065e3a6474a8559012e06d40db89f313ea009a530c5ab0b4215140da81b71cce3a347448a611d0d22d612281af17d601946198a1b015601ac0388e831cde169c2d58575035e0e6c1cb8349073a0cbc1688e991d2a398c2ac88b515e501966078065143601bc097800680cb3a140328c33825e024c0034c0f9d5a39ac73881b50b4e16842d581b7091e12242a28ea70aea3aa4530c52d0ab2298c5308097004d0196738806503ce3ab473585a70b5602ac03580711cca15d475485590cce303c04e84d31d56397422f8f86981f3ab473585a10b561514753852d08b2377a35ac6b517d7003c01f80068d6b3a6c0d782450d6a3a0c1278e908d6b06d40db81ef00de1ad40138007080a04bc5c9849301552e4e267915c9467169c1ce839705b616ac2ba8e791cbe39b473a8e7b1cfa155c1608ce494631ef4910461f836a06dc30e861f004d277e2d381670b5615f41cb839d05a2398c74a8e831d3e3a94160855f19c926c631b83031ef9132e02584cb22b926be0da81b703de01f401349ad8c7200f480a8f948c0301dc24c421f88aa022207ec1e7106a44d4110821f01fa18040b48808933317540e4499780ea04524aec16f0efe39f24a8ce9b08d23a5249cc47508fa3ad248ec07d20a9246e43d889e921f06cc0f048ff9d06094474d48fda24a44ca47cc63d0d590306003839d0b4e0e5c2d58e590182398c08c8e4900da01bc0388e6f05a23a5474c85750ab206bc45ace831cde0e5c1cd81b31d220d241978b9301ee32f2060c05500d601dc03a80731c923a547418e6f0056079c3338e9908ce23e474880c103563e1409d8e688f8722d43e1845b08e23aea45aceb11d6e119475a47c38f863af204ec647008a123404e47c388b23b1a3dbc37303161e5c1a647af8e621aaa35ac1b5036e100c0228026867b0e741cb833c8c5f0ddc1384523831606c219ec2d313610ce619c846708ba3ad219cceb108e63aea132c02f0056395a12fc05d2006470a11fc95f0afe25720d3c82b010d00de3938671246900d635c9076800f26bc72c80371d363a640d38e91006a3924015825908fa001c415882f22ea3e5c481823f080610147498e950cb2222a11fc23f1d2618b47ef922b11161ad47508e830ca6195475286450e8207bc9228e9e847f06d40db8f9f067a3a04013862f03de1a2432d8e82806b00dc74d8e99034e3a4472c89af073a0e4412f826503da07bc1588e811d0609cc01a862f04aa196c4cb8689132a23fc47e80d322ea08fc20c8e9509063a4a132c0371d363a640d38e91135e097c13281b5036e009c20184051d263a5431681a9034639a4737855922c10996022804300823a4c7408e6904aa3ffa12fc4710f6e22d20f1c403080a125a0d3c265006e3a6c4d78e99034e22d40d28e6f036a06dc0d781ab1c9239a402c813b03c6009c20184051d2a125c2ac8a2683c73964724802b1d360e741c881ed03c607bc1588e811d0609d412584e1132a24e412f42659cb200dc74d89af1d32069c45a81a51cde0e740da83910b4e06dc96c802703da078c0f782b11d023a0c01a824b00ca06bc0d58e4904ea39a40038995127204ec12fc82b0186114a0d3ce99006e3a6c72c89af0b4e16ac014844f0f5e3a0c12f8ea5034e39bc2bb826508aa11942288e9484cb156c1328339035e392219cc44f036a06dc12b8e811f3e01347498e691f22457c7e54265889e148c35a41a79d4a06d42d385ab0366069c19c819b1c9215cc23e9237048a001c8d786b484bf113c01482651c9211f412f8e930f86069473748b588aa11c423b88a59d263a5c419c64701391ebe3d7847d08e239243dbc0451d251ebe3d7865b089e39643448523805223fc4819175105e148c0038e488f5f092c1288e810086392212fd1f3048a097c0038e81105645d47cb8fdf083607fc750852505ea19143db87ae8f87016423e844f005201440278e811cd2095c91c882b1f2e07fc18189128d6b195c3444523808a010474988a51cd1113e316862f1d26014474043fb84160ac219ec051009e3a0448d8e68835b017402d80591d2a3a0c91b8e6e825706d40db8621236502762648432806f39644d785ad036a16840db809d0256009c2018e93006e3a5c26c84af1d32100c74985a10b561f2c75085430a5628ca01bce59036e06d404e812b004e100c7498037080a3a5430e8621022626bc31e839d07221ccc74c8459035a0ac474086ed0c7212ac20c88a7115e44d47ce883107f639248e1833d1d4a3a443de86ab048a099c4888e8287f706d40db8491135a032409a8950867b0174129808c835b101474a84031d263a6422c80370c4206b42488e4907f60174355824504d6098c7488e83067a48644148ea5226a3e7448843fb880a3a542488e4900ba100c7498e9908b200dc0db81b30ea2022408b8119021a398a19ec24d011906b622c86ad0d520334122826d1d0639240348751011904ae74c8e5903da) (q (ReplayFast.packedGroup 6 0x399c22f85fc8117457474e81b701ca1b5c074808b0bf3277c519444f834615da21fc1b7055e039219ece811d2600f421f42659d1640d47628eab1cee3ae47618663110d097e0988b92844300f431c8f94835b3a7c0358e63058202545f840e9836e039437180e681170e741cb8f7680c71f843434029803a007c31e86b90e4a19a431286a90e1a0e6c2d5878723921d32004c0290012019474e80631d2a06b41108e9704ca03a474f808b000e113c12f408b9d3a002431e80e91d3e022c39282650052018c74a81ad00ca134c749843f022e0cf221fc0651d3a06dc07380e509560a4c1578e810c7217e2074ce9d04ca022c1108e970052018c74a81ad00ba01940db865f20d2401c21f8e59022e047445984d301ca398c8ba8f971d260abc0748e8084cb00ac1328e588bf310648b58f9484bf3a9412f811d1cc601d40398e8311c239ba12fcea50cc6401a045c2211d2e3a7401480631d2a06b4004808100ca3a6424a808b01823964015906904be3a7c752844f8e4a19a491a408b9d3a00a40318e95035a017403281b704ca1354076915d05260abc08b8e81011620ac7cb8f950bf2401a110ce9d0052018c74a81ad00ba002431e8065036e1ccc1108e93089e3a640188e9500ba169c2d580070182022c12f88290ea22fcc75291351f3a19ac48886ab1d0608b403c85750f590cf674c803100ba022c12f875122ae3a92110c48b106506b622a845d08c62292031c0291d3a018c74c847908e63a5c3948e9280c7018c03b8e63072e101401489af073a0b44741805b001219b40328e9d0442396482d81ac8443018c1cb8405005226bc1ce807705a23a0c02d80090cda3a740328265011a20a489a8221035b47ec74f4063880a00a44d78e8300b600240328e9d036a06dc003802704ca482c0f68e931d0218e47bd808d105645d47cb91b91f2a12ac3874029801e001c0258e931ef6003c00380471cd20124740804b1d2600240328e9d005223fc7488fff1d3100a619e8e95001e001c01480090102019474e81ad1d063a5c3308e9f20ba018c73146618cda005400b863d0d721c943c0433d801e001c0238e6900923a040258e930052005400b8e9d001218f4032805d0cc23a4447f881d1d063a7c19e88fb1cc523fe33782670f5d1986330886ba39a21aa439c1292179207635c87250cd21e0631292350d0d198631c904e835b19b40078007009218f4399848511f21aa41bf827080133a740d6800908aa134c330400980123a6a267c1ed0092009a227c4cf172603b408b8293055e26b47404009835a0024007804b008e01947498e6900c6398c02b87811d31018e09481b3217900264398063080a06b40328e9d135e0024227881d11fe241404548ff836a06dc02a805b004e07b473f481d835a21cc004844f00c610144d7808100ca07d413a89130116015c47f444f9d3a06dc08b80e5089e45ac40e48ff91fe022a489ce9d120b20ac8ba881c91ff06d40db805500b6009c7308129128100260318405135e21cc0d68065036e03b48ae8293022e23fc004886b105e022c02d80570252398247fce9d036e03b41578e8090e706b41328e9c80c706b40328e9d036e3a5402e806304ca022c41591751f2e113c40e80ed0096011c7498e691e7e244a40ec4ab099e135474b8c031d25113e0328e9d05260abc0048e8084cb06dc132406380ba3a740db811700c600a401880e709aa3a4a031c11700ca3a740db806301ce2e4c07284ab09aa3a5c14982af1d26300c74088af103a0022031c1170cb201940248e8100c6012c749844f0cb212ac8f1841880c703ac149800900c62192387c29301d909960148031005e3a4c74084d5055e03b20d6c1ad04ca3a52343c39b0b561f2c3a642659d3609940158e5884cb11a432c80c100ca401a0d6c1ad000e01f4387839700ee0e74168800f00ca3a74343872904ca3a0a394c47f1065099674f8265000e0154060822110e620bc045866192723a6a110c66104420b04731470f872e001c03b839d00fa0b4402a80651d3a06b4343870f1d3e3a4c7418e631d36396423a905a8e1f11fc06646878d7219cc3948710835b0e5c0038077073a01f4168807b003a019474e8e831cc63a6c72c8e6f1d2e196c015847b20ba476c74f882b105220bc35c867322ea44d44818f41120a3a4c75288e31d4218ac34387170fc21c3a066c4c91f35019674e8245019a019447f89510d6a001c03e81ad00c9254674d82571d0101960328e48835b033411e824512a23a5474d81ad04ae1964740843f0d6a22ec0608e59106200ac044423d9d36096474840cd848a18f44f981ed0d6a001c00f823d0cd6033435c872524063fba066ce9f00ca09144f986b51c9227d40038a6100fa3a545798455019a1ccc9764af38cbe019412289f30d6a392472c802b000e0154060905093eb08f43358317848a1eba11ec23d00ca09144f986b51c92001c03c81a514c108f611e83970cde169c33487e913ea27cc122863d0d6a001c007821700ca39245308319062e16ac33690210b42151c39886b107ee201c8a4920f0bee12524fac0651c9219bc3e28a60847b09143d782450c7a27cc35a8007001e085c00f80651c9207b41ce8397073616ac1a689f514c201d411e82d70d7218943ad874c94c33a0c1268e9093eb0e6c2d589f3048a1ad4003800f2042) (ReplayFast.packedGroup 6 0x17e2680c70b0e123a5a2d8ce2106f616c41738767076e24e419181490fd6340471883a7077e16e479f81bc8b633a0c7108767076e478c68091ef194a09fc06483a707d6445444e85b110f21f5c36182a0a3df0e9c3b391492372381a8f1c7eb1c41476e3b582090649474e37182b49bfb13b46fe51cd8b5215d28e5c3d70366060c387839f058e10fa8ddc3a7077e46e679f85f8a367174c8955199840e0c928c3c6e50fad45ae1ef870b05a6458633c8e62992705240b081bd037216e40648c929c5f328c47f8e2e98fb171c2e28c7c853f1f5c19286c3053d44fe3b98c32907b032c41e51338f960c927bec3eb113a45147be4949874e25226fac0a90a1531f61d38df50bf223fc63e5123874e17e2859c5b9037d38162fc8e04a13f24842bc5069831211142bc5065a37e250282dc94124b6071a82ac64f20a716742d484dea0a305841748f9ea09f07d41925015877a3cfa807c1a3087e0782803c1f31d31400e1de87429fff4a848cc89989fe7166c9464fef921e44ea7efc289073d3f361da820d0ed60c8273dc5d51cf5208e4118124914723ec4514fcb8302403a091c12310c13e7e0bd927e9f330f9489381c69f2f08041394f91879607227c5c1b505d244e2758c1091d613e1e105815d06493e1643d88569f0330941ad8d7e9efb17e46f64f7b89f6249a7bbc20b22c53cfe8a383ea9d8b170c7354ec3a24a475a75ec41f09b53aee1928eb993ea152275bc3b507320c3c1584eb587320e3c1ce8e8a9d670e641c783209d63041c0134eaf82ae009a756c4991d57132424b4ea9821208a416d4ea785d61d3274fc32106463a7602682149d370ef41f54e9985d2009a74bc3b52272453c17586249893170c20f8c490a851e6e3d0879a9047208c4504e9385a63a1c16b4291894612941484e8f85160b6a746c04b09353a2e8a78ff3073d3a0e1df8e829d1327d424b4e8780ea0902742d14707d93a0e1de8cbe9cff069421f4e7d85d60e7a73dc0f7039137d62fc8df49cf3183430487ac9cef303c1934e75873e453c14486248c034604300806b230139ce02584369ce301ac21f4e6d8936124c038918a9cd7107c26b4e69816e0a42733c20b05693996185839e9cc717741f087e89cc31c2c312479b8f36189272fc28920c539761f4889d1cb345142fc4e578e12418a6efc3d9073d2fc63528bf09b930d541f64c9182de31ee2e981c6989316a426b4c4382c21522619c41f0a91303e1cc82b898070c3c15c429f83ea0a7a3cac78b0f2a18925f9c2dd06452fc60548beb840209ea5c9c3b5041a2c3e14282b28e0b1c0c38286248e470f3439143c58f920f12438c47110e12bce1e692908f03172c3c0408b8c6e022a540c3db2545298601692f09467171c9604a298baa448a511c3b524e5138623e84e085cb07ac172489587fe2252449c3ff112512861ff84a091030ffc4404a1b875a25424a0c5d5128124461e48910924719b449149fb88e647ba189c6732421079603381e484bf0c4c12f41ad8c9606b24d7c405135d27d60288f8a93e709b492549df891e288a228c07d08a108660288218935b0f3c892911f0baa25040e3877702ce15da4c5c3df0e1608ac8ac495f8b6a13a42f449518b764b824a4c5bb07d2451c97044d39f36134c1584941879e1f7249cc3b702c21dcc1914913844e46d2488c5d124c524161d283e491ff16e495848fb8baa449488f81c706661f722fcc5bb0bf123862e685e6914b08ac3829158910f172c2db85e690670d6c1f6482b8bba0f843f4837303064a4c21f481d8b9e1f242f483c511d21bbc892918901e207223e1c5e70f0f0c6c3ee47818afe44fa3a8c3d724b11ca62cd85a30e4b1db4942470f83060f641a4468787320e3410082b28cc30b4c16b80b124dd18e61da9267064117f61ca838b0dc60ada2fcc0cb037d133e3c69200887f0f84832433d898213442d742658252474a12fc13f244506b60278fcc8227123c7c040e9836a06dc267408b860607fa014c0730229002600480291c9101960328ebb1d7211ac758406580ca3ad422f8eb280cb116422b8ebe805330cc5f58e9d00521154032800722ba10fc26a833c80cb025c014ce9d0b4e16ac0458007018201c4036857500523a6c74a8e6f1d3201942ac8b0e80cb1f0c04e8e9708c211dc75d40298116001c0328e9d00520e5c037839d00d60b440d68e8281172fac74e84d30116044c038806f00d601b407487c30cd219ac2fc40e984ca3a72045ce9d17d6134c21f808b04be02ac0748405135e06bc13940e99d3a10fc074425f97d63a7421f807101d31f0c19e408b97d6457474e81b701ca1ba407486ad012a3a745f5825f01d245740db80e50dd21aa492686ad04de286c0da85a7072e0e6c2d581b30116009c3dc85730696066c2fe81df0fee18e43308e9709e613d451445fd836606d42d585a70ae60e5c1cd834b03363a7407481e10fea17f431c866109e63a5a330c1b3127e257c4a4895d12d918e60d9898b14e227ec4ae8a808bfb3a742698265887e0cf2045ce9d036e03948ae86e901d21aa4269843f00ca06d41c885a7072e16841cd85ab03661efc3dc8543064215cc1a581650336022c85982bd04ca19842fe8e751ce639b473e8e791ce2116490c45fd8c7217f2330c9ed128e13cc4fc4639865e0cdc75745fd9d123a347438e851d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x49543a84c05874644aa5fccd0b17fe2fe41ab8c04a3b70de48ed526f802249ba9c7c1af24714e36008800f02191d1e4a98746a7170d746df538985e60e7a9c3c4970a1d4d86139936104e14e161bb8207013e09c29c1c74905e54e062e28542a66f05f499b53298eda419a73dc3cd1cf54a8e1eb932890a70b7c429528d84fe0ea440950658c121924951486187ae089c1e785d5122641941a542fb90f2204c17d829c8587217c430881310fe0b7494682c2a6ff080c9b4537da24e0f929bdc3b9073d4db62e184df26da13729bcc64b0ee9480e34c9202a6ef0dfc351827890a70eac4299320a6eb452437587e10f3e397c4065373817212a29b8c0210036043a9b7c78f23b14db620f850ea6d71e8c8ec536981c60ac29b3c74b0a3e0bca6bfc3b90dd64c748a44d459b7e35146bf536585de0d2a183c2df060d4d8e11383d722b144c61e19130a6c302a4354535f85e20e7a483d125223e3ffa0bcc5d11c2d05d61d383ea800b241c4258179000a05d29aec1830b8e06cc2ed851723b21e942d784a3101946e61d391b8a6b71d948a45359a28a4c8299cd14526714d5e101809f04f54d560f681ef04e5214e0a98852a6a7080c07182b4a6a300fc073534f85da0d326a2c3571a894d362ed91d8a6970ef41e18d80a68f449488f8999254203c49a35349815206c2420c84107d9174e2e98e3ca68f1bbc16d5345830610fa9a1c7410f514a7611a9152853f0f6c14f526f801e043a7c2c3d924dd254694e8f8512a14d063a092c50f510b26113875105aa0e64164533f8d4e09e299dd33b0ea14cf608b88f4a6770e644895339913a4a1299bc2ed122524161df8904a66b0ef448240b7859602da40dc14b029e206a415c79110554cce11982d0a6630bb41cf532f8092190c10b532d8eb2450a995c1a909354ca6892911f20b60e647ff53278f2e062c2a6891d0af13af627d8ebca64b4bdc2d4880ea647010c0d85321875616e498fc15303793ffe1e78ffe99230f1c6484f8d82f60bca0a0c14105e535560288f8c9a174c7c685835d1aa94c7e1ac835b1a29214e42983088ed31da4312531d856e0acc024904aa637008c00a80e6a63310242018542a62f1d9c2e38e9ea5230124023831e9f5b4a4444d4f019eba3c0408c8faca62b0e9414e4e618e12398274fc3b71d3e1f5a989cfb71ed2046478b531186460134190530f9e920cbc79b530d804a005c072530b8326214247dc3c911f62142984c5d5079e071a983c3b70ee617143eb5305879e23ea4ccc3cf13314c0e9768043063d3a3e30b86711d1e009a980c44309310f961de83e4a5ff190c31f8324a5fb1bbc07882d4a5f7186c30987aca5f3145c97bc41f23194bd633c87aca26344c43ef42c98fc20b22410c1f103de0b4a390c8210e414236846902f05323d32979c2d705a601d485e52f184ae3bb2976c31f255208523edc6ef0fb50b26164834aa433145c2e1841f0a85064e88f92190f920f1c892911f13320cd4078889104fa0b5a0c6c193031a009a974cec900f20b4219ac3c90baa250419a81c6a3d3011c02483249d930b5c1688675048131062e18c40816f02dc8f44e499d92392408c811d1e9d4b968a292b0a5c3446496cc3a507d538161ec8e04a5834464488505b8baa0f3c892911f20b54aa618f864d0645377e1738dde871339ec43183889d3f0c843248e9ea54709cc13d806f23450a46148839ea53703dc51452938b8e1b7c3eb5291a23e2502150cf8505414a3610d834aa33305748cc528587860faa93ec5db03a549ce2e184d6a4df176c0cb81d2a4c719e43d4525b84aa41d2734ce69073d49662cd85449da3047c768524b8bba254a8fdc66923f542ce1d390b2a47348e481c927d1ded48e691c825104ae407a922c06b00de0b4291ec187253548b61cc831105650a6e916829aa4733b7c1258ee6a46b185c30e870ca45b1ffc7105121876a082c890522b8cde1aaa832c77702ce4192910c0cb0375486637792a0a42714743c4875b1d4d48460cf8322a37f0f3c2ea91bf2541482e22d8f0c9cbb0f3c72e4e7185ce0d22036c06d1ce1103620690e09e5b125c2854ecf834609c2724cecf1e5a047c7d3423d847a3922764cecf1d92046c77952038d221892900cfdd0d5647ee33587e8a3ef075c08851f38ba60f3c488816f237d3a6e1e58e9aa3df05240d8429b8536369a890c03f0561397614282d122b203c43778e5d1331405633782d29fdf01bc1204fa5a28a06ea7bec4550d110a6e1f1829a9d371bd473d8e5da2424a82680c3df1a0138be2e88af29c0f0f7489c4b938dba2e4a702c797032e0d3211dd2a9230a08ec03c85788d9742743aa429f8f461fa214dc3a705360f0c14f835506f63e9444e91451c0a1b2c14d829f06aa0dec3ec88070b8e0f0c7d2889d228a0edc36f87d70ee638ba14fc6cb074e0a6c1e183eb113a38843b3829f191132963bb89408d9738843b3914905360e9c1e18f7c8d93207c44e45fb8d9617ec3644c93874e3972607c76d10f7058419245b1876a303c18f429b9c4216c43f58ca5074a0edc3b3837b01920a7c44e8e071b020b9c1918321192607d442b887b05360e1c1f54e0786f61d9c3f58ca5053e227463ec3a51d350a7e06483a5076e451443c8c7d19260a7a2d8ce210b621fac08b8e071fde3602703c7672292381c741c3a7202a) (ReplayFast.packedGroup 6 0x392c2f74e4d9e0a11c47884339a1b6403420283391c9a17ba19cd0db201a100c20283390bdd436ea348f090bdf101c20485ee9e13101420190db1e123c3c22b8f16a1b7101420190db080a100c870845d21d551a62028403067239428cdc5cf078e466a964c6a1092517ce2df92c880cb101420189530bee01922f7c5f30bde16baa31c4052141403680684050806518aa33c4052145482e23a920aa8cb100c84b5463a8c23c1422f8f06a8c311ac22c8f0ca1b711bc23190daa01b11cc80653db86d24f6a4ddc1e903d6204a4b4c969257a26ea25ac8c509694c6652185c32631517e1e183e894e302a435549538be217d44a94a678b96291a11fca67047e29c2533c57f14ce08fe27a80a5047d51760528494a8b7176c9d3500d880a100c23c846721b11076299841c9d1b00fc7464f41a182157c80646839e8211b434147558c12184c37641ff8f721aa201ec637007a07fc3aa40878232021a92cc51724b249c2833c77320cd4a0e2a292830a8d371e2748dc6a8b313942778deea8af42bc12a9086a8ab19dc4714aad85362ab2a29c4eb1c1151463e286aaa89f02fc15b48858aae2214413544d8cde0d2a853c24d214d512e6ee86f51bb1512633c87a6a88f01dc08754459a42364aa21c66d04f145ce23a9172a88301bc0218261015550fe3259428a87b19a433a82748eab14ac31a87548f07155c33187828d13196c344543b8cd21cac35653b38dea0f12897c3c10b9e202a84ec3d7276530461da91391fbe1c421cbc39b072e0d22273c4ef09ce30420ffd09d03fd435632f912ea1a3435486884731dfd50e679f9110a74715fc4434ee38b9a4e8c94b4ee19dc21164771459f8b52167c2a154378b36150aa1ac5d724e150cea198b1309ca2c72a19c4f109d63732a18c3c90f0f17343c3542f8b86150a584c4ef09ea2c22a16c4510f2e2482a15cfa511d550a62de912ca0cf0b9c1b49066a84f1d9ca0250638da6418aa12c6e50ede1f5a44bc7c904fe225c5795423875606f20e5c3cf03954cde1e687c2983b307423a8469212548862dd92209d530f74754513f82c244fa8d6c36f266d05e62e68178a3331ecc8d64f9f86ee466272bc1591f3d0e761468e56811700e4045431380f60c4a1c8c39d00121b0c1c882b6903b0f3c40e46619042198207ec05f01f95086212815b004d507e1e48cb6a82f0e9ca0b535f836a4d7a940c5cd2502179a662c3c3077e0ef466253e7a7ce4ee4a0ecf0908da3c8aa0dc3ad037d50660c592249d7305843b68eb9181d2e2e5c58911175928965318a270afe2892607c37b181d298e2c1858514c5505e3a181bea04b055c81250719de60924838506d9dde41b41269082a82b17342e785cb17b94e6607b9398a82717342e78a9c999b32dc66891f319993e4607b8f90a823006400780e4a337466c2f4540f879e0f12739c4d51ce5503614786c0983b426422e90a4981b42e477a82592111302e60e8c0b0afe303260ec5850b063072a05c3a710154fa678493e91e4550262d4859f0a8d501e1d681bca80b0edc3eb53a3a74624d23c3c7870bd14a0694088e8a807173494b540187260e2c19053ff8b9a0f0c40553fd8b1e12ec1f653ed83da4fb27bbc3b505663ddc15b53fb87860f128f4d1e922c54fe61cc82e71d254fde8c28278a4cf039c10592672521056e28d815a8ec30bac3b053f588ea43826efc1b31bbd4fce3709306a7e316dc48553ef874e06fa9f3d3e721ce117487a53ed83e20aca9f5d3e71e124fa622d8f0ea7cf11a423a90daa7cb16d42d98d98a7c7193c26d53e18d860022812c51f204905ce4268172a7bf0d540d853dda7360fb29edc18b1ce1301e27884eb1b9d2aa65548c07154d14fe7cd842f0a7e192c19253d99de6093483853d78d22468a9eac63f0c860c829e9c6410869449e89392d8a7a336840658b06a79f2f4c2bf8bdaa45b0ed491653cd85d2066a721ce430afe38da9e5c3b7258e1f5a3e1c5cd0f854f2681b907304923bd29e3c5c709ad4f161d392eaa77b07b49de41c58b9e07127a2c5831e89037e06f802682b70ba40ad52438c92490a812c2e920494f0e8d282d4998f331c2fc8ac88ec31d848a14d8989d636229e0c3b5064539d61da8e74a77f367c50d8c6e9d5f011c75753bd83de09c29ddd14514354ee687590fb08d23c5a9dbc647085d39ce3238e72a76b0e4c1c58326a7372eac9cd8b4ea337466c0e342a38b9e0a8c0e353b38f361fa2732c3151cc93f1e1738fc6a763172c2f353af839a06c2554c4f109ca2aa29d6c399071e0c9a9d5c3b5041a18fc1598639073206ac1935075a75641ac83a82591dcd4eae9d58ef7049e3bb29d5c251049a422a9d4c1af06494e569ca8db8a74f06142ba530fa61e3d329d2c07300ea39c274cd14f1d320e7a7cbc3771f2d4e8e44c85e88db71b6c598406b80e601ac0d8462f840218ba9d0c5cf07824e7e2f4919b03914e766d985851b254e6e1ad8b9891fb23f40e4539987964b9a9cbd073065e4032603c4eb180d4e562bf8db2870b173c1e083849047208c1f645618b961582310c6210c2e1eb27ffd11f224a0a141eb8ffea7230dcc05186952721451e00d800f02c91da63ac876892a3286c8a392d88e43034c363895084271c84499421193ea084c10884daa727061c119834ea72308bc13c52558a3e4e0a685c371044e)) (q (ReplayFast.packedGroup 6 0x94774810f0806299c2f14403949a25b400b84050806124c01e91b11455178e0ec8a4d0fd625b400b8e630c4229940ea86170c1e1aac9b18968815f16dc50780af074e44441bd83b70ece0524191832505ce28042f183bd06b6267c10092d9137d392e44d92ea946713d49fe456f9072201a203c0bf080e100c5328a330add25fe2db85e70b1e25fc7254f138b6e238425d8edc9e133efc4754eff8b8a2892770c7971c99261620292970eee15e40b3910f13091a0e31686829dbb0e9ca2f4a0f9072283a503c3d1140d29c61b2856894d717345794a5189ea28f61e693b2945f0f4c8ac4a218b9a17ca4bfc5cd12fd281e1b2906094070fdc81c8ef704a6422a4dac3f704f525f697288ea90731ffc52c424b9072092c123925a92db29ac2bf8a74912f0eb41e6889692b717342e58a7687131f241e7838892ab16dc2f4494f920e45b249fc5cd257918768389034849741ac125908a8adf28f4065896c802f005c0f1c5311499005e37789b5002e16dc9fd86ef03c626d400b856f127e18742db8a070b9a0f142f483831db918764aa861d129d24fe00b89b503c61bbc49f456f802e26d437781db03aa16dc9fd940f12f9005e0f18017145e1394510401792b615bc00b495b92b6078c2758a2e936b005c4bfca6514bd24fe0eb81db127d18762da93fa8a670f241e244cd8bbe142a057c0af14d9078e00b872f0a6504d60948006825b0f0496c408f817e04da00bc61d0c2e1c347708a7109c614c4526803d1dd2005c2e384fd144a280c584897e802f14c45388ee11dd204cc09a812d003e133430e86170e220f7c28481e3002e29443078a71011e04cc51789b50d8e034c7aa4017803e005c1dc828505623e3c1684ee983c214342e38a249dc31fc491a4edd9cb223aa390c3ad0e41264e2e685cf132529c691a87eb146f115c4c0c405080629c24b2c5c709b124fe2db85cd078a17a41c183cf11d624fc72c898090d321a44b284eb146d29c624a86170c1e10142018a7109253b661e0817490d313a44344ecf86ae0e8c9be8c909c9b0dc49554e4b94a213d44ad4b098b6e2c22621c3a30b6a44ba584c3a7225d29bea1984e9161111a62348f0694cb1fcc52c4a63918a23b2523d3bb11d5290e1df83ea944b06cc9254a239d9e0d22467c4050812516a299c5c70a6514e699088cf0a71284617389e693e31b8458749e78ece254e1db83229277100c20489178b8a1512486c68714452206173836507a20d221bcc37904020c92434c4f512a921961e6928090770f0c3e1466586ba0fb211fc03d0cca101420185e70bd2138c24a8a25080a100c27192c9047d19965138a25276117ce27585e88bdf059c88745e387ca0fa41e18a008b031db4621456f880a100c282945c8a67101c20192ac84db09b410b453183ba17dc20385c1080614c426c8025002e17cc37580e48a63254c00f801722ba001a266c133000d115e01e8a2086733d0485141fd8bae15d2098c1350a1d01961e98fe0807b04c4032845f007a07f420190948443243441d80fe83fb04c40328465007a100c84c873708aa14cc7ba4065807a10142019092807b04c422c846b28c60194098847108b200f422a8405026a429439b850e8263100ca3383390a6200f4266826f04d2519c122908920e604c4432913523da068c9cb4131880614c401e84cd212e09b481b84572176091411081fd05263d44098930c8a530b3c08744cda8ce100c294445788ae133439990b88a6704d401e44cd807a04d42038533099a102436180090b5e11542b74457a8ce100c22b4533807a04d4361800908aa1cd42f7851085930f6c1644531802e007c01e84550156101420190a3026a0ce2294d0b908af116c84b4339a15a115c84b41cba1c2116c87d402f805e444c31b82ff10d2245c3a940af93ce054ca11403d815e00f40e5845d28c9072e20290a3015f100c202803d183a0ce422a86170c1e119c23980af0d521ab40e590d10f72472486f90dd149a1cf4122847308ce101420185830b0a199483f8263209a00bc31b911305fe1b2a0e5c403080a00f460e84550c1e185c05787c50d5102be2018405007a072c39b8c1c807b072c01e8737015e10142018e4d07f311642328f0a83ff1d944f841cba01a3c22057c40508064fa201ec4550c2e1014201803d015e4fac8e48f22815f00f4725840508aa185c22c847123923c4201ec339007a153c05789f10b0102be057931908aa3c2419c8508815f3c9c72585331db211543078617080610149f58f230d5200f43dc8f29080a3c3c2af819d1db900f652389f10c2e00f42028f0909c63c9c7878e531c960ce430e8409142212ac0ff8f290ae615e42e485d90bb6059c3868f25149a290c39e86630c6a14a42988a5114be0fe437885e31276261430388e9224a23040e580af110107fe01e8403080a4fac79184550c1e185c0ff4a1188aa14224f8c40308124e0201ec3390806102401e93810b0100f6307861708aa1014725845908e23c443548f130806102401e85430b361ee42b9403d8c1e185c22a84051c9611642388f110d521ab4295837f28323bfc4f8803d14c6284201ec245080a11642388f1108060d5c3dc8f150e7a0cc401e8ee904c63b82531c45521b516065318a6f0b02299286dd00d0672076c2874e4b88063bba19cc40321b6403419c845908ce) (ReplayFast.packedGroup 6 0xac48a0820b061e44ec76481c503be02048a78f8b131e03c414d84cb0806139e27a8bc888070f4c1d7913b050a45041878ec90562082c07881c50102077c14d914f1f16263c88b840289970c742e78403824a20fc4768954863b13d471241c587a60ebc8a782850562082c7c5914122760c3c764898f227228940808311208619240f284031d0e248433c87c7063a12640e286e308660fe46ed41c5863a12643e380f104161924375843307f220140d88167099629bc2db81c51765132e14d8b10863b1cd418e440387a60ebc8a782850562082c7c5914122760c3c764898f2272289408083112086192473e8a2f0e4e29b44c48037063a1bac24c904307a60ebc51787270dde41d414282b1041619248a081e5086620141fc8aad08062a9a187c3af050a0f4c73e81e5061e01ac22b440389ce2aa472e84030196304a18ec5f70a1a3aac287430fa31201d451741e5850a0ebc1e981e51d6e0e441cf41e587a63e2c14283af008e1984299911d041a0804187831d073e03a450184cb28761cac22a8fdd0f7206747488e951d4a3a8473786630e7a0ccc0f244cb87a60a14299911d075e0c3c1cf80e91406256c0709245008e3e2c33085ad0bee132c3979386940701dc03e82d08b5b0a14299911d075e0f4c187839f01d216844ad85ad09ae491410680470932058421a495b87a60a14299911d075e0c3c1cf81b703b6499a299c6c3001244ec1e9828512b61824374826505a214cc12081db1d690fe660e93e728c20fe4782453392b618f40d48bea84ab280c299825525e114ce76f8259205d139e5a28b4d168e2d445a08b4b09ce16d4299495b87a61b0c0048285075e39f40238f8b0cc21ae44ad806502521bac8b1482185ae20844c7499584e6092c4ca4eb58032003c0734eb18b023e6c607426184c23fba757c2e706d20c8a74cc3bf12a13a5e1e08ec31f213a2e1e083a722353a1614690629ceb160c278858e8a77102c29d4121817e04820c7c51f031e15da730c79f0f3218926e3d1191db923862db88e09a03173c7c84457850a115a37fc285231e115e168914d08ae0ac2110c2210dfd1b261d386c91db914e62dc81530a710ab615382ad073d334e33587490c492a16199832f20f528c680b833120011ef60508097004d1a2651887bd1cf10946316805b04a245cc8d786888a5301d429440178162011c00b4a779d0a4ac253ac077234d29b635c86730c49021e02b802b010d299e2eb9250915b1f1439b86b083cb07942af88ac94cb1eb47e387a694bf012c739843714b3192c3eb413d8d7602d42544017802e04f2526c017213928de00b94209457005c73a4a27802e4f2a512c017200d284600b8e98941f005c7574769802e1da2500c01726e9063600b818c937f005c9ae499f802e3f2a4c9c0171cc1263e00b8eb09313005c6804987802e3a5a4c2c0171d15260600b8eb48f37005c3cd4661802e1982267c017099d03a600b80e8806b005c01a497f802e4a62382c0170e091e5600b8794832b005c0ca4979802e465a366c0170d9925d600b92d08d9f005c367496d802e4b1a06bc01701ad25a600b90a892b7005c83b480d802e2032312c0170c49009e00b802687fb0ff486a4613a32a184c254493b80e2493a136c04304d9233e00b93bd240521be33782691fdd21a602e84671e8d0f9e7ec83e690734a3444e4621a896334a30bc3c1074e16dc307cf3f037d178e27a880a897f005c15b82b3016212fa2b7c01707ae0a14173913b1f1606dc1c89291004e4e94999453187320e3c18f44b38f721ac206fc01701b2037a258ce7326f21f5a22bc0170c9200d2204c01701d2001a203d4591b8e3732202c4ab09ca371c6ec44039e6a3b347b68f5d1ede21bc7a5403d807a100c7b484ad1ec5100e25884b321c100f687e8f73095e43a200fc5b703fd005e01e84030a62293400f87eb14ea005c4508899110d005e5078017003e1fac76c898e807b007c2ec87eb002e1014204857502ce00f44c784030a62293450783c10545100e00f87eb002e263c2988a4d003e1fac201896d0b9e283c53285b712760524888914511d617a42718a36880714c452685cf003e29943f58a0f080a10242ec857502ce443c89288e908ae2604271803d0bd108fe0a4911083ff0e9c40a41e386d241220bac3552545007e00f8a58807b14c42db8a4c803f007c44d8a0f004a297a00fc03d141e297c1e18531149a005c4c98405224a447ca018777003e443c0b385790b6e0e9c0ba8a270ab620520bac531149a283c2db840514be447ca018777224a007c88781670af2005c4c9883903fe08fc47588f3228a20948888edd02920d540d880a503c1007e88f801f002e283c2988a4d14be447c89289931309007e2988a4d002e07fc4c385b3141e297c4c9823f131223ac2bf8911228a3c4c4bc911126420d540a48a1112e9005e0f18a0f002e3bfc00f83c3074e24ec057c1492871007e0ff8a84802f283c0ea81d9149a16dc00b88cf12b6007c1e180af12da08fc479882502e902be0ea81d9002e233c00f8a4d0b6e283c47088f3104a00961e18174803f29342db8a7714da15fc00f897f11d623cc8a28825015d007e526801f22e2221a00fca0f074e06fc203856e802f101420485dd274e076452687eb002e398c3108183087e29940ea8839144a171c43487d1003e))) (q (q (ReplayFast.packedGroup 6 0x3d2e09d833302ed3d266aa84da9e8f515c81a46ff87ae0a14168823307721bfc06b81b526611bfe1dc83d7050a0e4442386fe9e8b0e9c7a0c5b71ead3cfe1c98f3786f6279a761c5d91e6d39761ab86c89c0f3b0c88744bb89764b62203c5c31cb910162028406883b06cc703403b80761072236c46d24153cde0c5936a99a707cc66949a18b8a26820c7c5db031d14ce1ef853294e30f445384f318b7a4992794c3b720cd26062e39424898b0e544c0413d898a04f2136c64304d9397e36b8e5e9e4f121c92442fb87520bea747c6791d1d3c962a78f449e2b0e4c9fc4f138c7a4eaa782c63d20c93a5e1bd9328839f17640e78e851cc11d36177874c973b13d460b4b4187721bac9354a5b81c2474a52ac3df073d18de31b92ea949316eca0b4a3b8c321844a284a359682305238ac715254928561d383c10b9e2c241f5811b225127c62db89d3874e4ffa4e5c3a702a650e24d9c5cd2571244e0f781f112251c8e1dc89f0800f295408b800707721c8c8a78b41121d1c8e1f983bb1366001c1dc81f103da2e741ee8a4914b6274c74b82b90d861bac50a8a3514761c8c8dc89ca947746e451d4a35a37228d250aca19138a2854391c5cd0e453bfe1d394389d2f001c08b8b112635296e00389ff87721b849f649fd8746178a4d9c7f1000e0ee40978b9c800f045c00a802301ca001a4cec3a51d2d26563eb87bf100d001e527800714151c3e2e692ba800f293c08b89b31dfe29544878a5b229e0edc3e989ff0fd61c3c4fe86190c2207b400386ab070242344ca470f8c3218440f781f303da1c3c1b781af0d5648e44ce49ff94aa293c4d98eff100e269c78283c3077a27fa782ca4f1e0a292252dca49149e3c4a524ca55149126ce52a8a49149e1fb45058a5b078626ca789c3bb1e0b282c4d9c5b710b226ca77fca4f17393ba62d985e89d6f173c8954b9d94aa2e72755d14511d6257a4ecc3ab0bf10d661ac89d906b6275a752c1ef03da3cf47a482471e9927f64fe835713c527561e183bf13a93a86276883d22453a569c7824a94ab1ff452a4e91878246e2527c1f103da0ecc1588c1493a713d452741238246259c27584f51469048e4b389d31a0203dc0914e6f86e64c9a72dc3a70b7606f2541c6f5237d28e62bf82a2944713a4584421384264a82489c3df12251e9e3d3835293870d6c1f4454d86e615324dcc583110d269e0f781f306e61c3a4d2c5b910b1207e1d38ec28a73145429c41e586ce0792365c149103d18de44d9125223e0e22181c6370e7a14bc18186cb0115256e1de83bf12b604144e1412f836604ba343c3a712dd0e264cc92fd2541042e0858389000e07544b3410b8d0e0e24003810b06aa0dbc1bb81af05ee256c4b3898d03ba29f44b7c5cf0b6e0fa4a0b889b114202fc8928899039217a407884e3026d256e1e083bd12ed244e38382d28d0f39bc1c4c37f021504160f781f107ba041217bc3a3074a2692003c10b06fe042c1bb8006852f03240dc412f87c2453a003cc15142e045c00a802301ca042c09781ab034a001c1aa861903de188c0f689b913fa278c34383a5077a4cd416f8f3d1e923cc472d8f371292227419b8153102628e48a28f5b14d20a5c2e192bf0f5a145c7aa8a7d0bae0cf42a2412f86de042e0f7801d03e607b401193bd134e06a455481a31d2204bc3878a23069e244c4b7838b07b6042c18f896712b60e944c689d31506278c13f838901ee3e0c17b8fa0825f259c0d189fd03de04bc343930e9d23269c737cc15142d2ab644d92d893f33eb476e49a7955a4d543df87b90d464ef460a81ef03da06a40d18325069e28c44fc87fd13ae27ac4d3894713ee0ea43f589ff078617342db85e293f307bc1a78a3113f12a161818fd6946339bc5428a3120092a1619b8a8520d539be8488a85202d39ae7c98fab066e3dfa60ac3f31829397627d8e6a982b07c40f983b3182926560f781ed132904be00a8023025e03925a6cb4d1dbd30561cf81db000d304e81f907904923bea082c10505a12ff63dc834a969b093480f4b49a05e3bb4124906a800f005400e802301ca001a5a0c1f103e60ec49f693e1073d2c4637583b927d92c2e30c861103de07b4125902f20d61ab412480a51dd92ab61bf8aa981464ef2501c35707d926461e083c3132126f61b886a70f8d0d661ac835d13d515360c5854c93431d9489649878bb24dba4b7c61903de188c0f98349069e0f6c3d3495d8b9e1754711495b8eee07bc0f9870f12de2a040c589bd236a4a6c4d0485387160d22343c0c9137116b61ab88528b4f027c10182708a671c1c3f444038ee640a21d7cb0b047b13c42778b2883cb089c2b441c589ea322a074c1c507220f4c7c58285075e0e6c948866103ca0c8c18f8201247603a49228a0303da15bc8cc8ea5047a1fc420187ff1851132e2d385ab0ae5100e8cc85a70b5606cc2018b410efe15cc5a444038dde169c2d591bf02ce15f460a895d17f90c3e16b803505a107160e281e5061e0abc899430f87a6071489d9139050a4474343922d009245240ed91631d6a3b220e2c285075e410c158830f038a082c32483d31f1e28bc35c8669130d07161e99139075e0a1415883112086450420187c70389100e1e98037145e19e49fc41c590060f4c1d78285056245041059139061e289489d8ec902022cac1e983af050a) (ReplayFast.packedGroup 6 0xf7c1c6838f06a61f8416d47e3840a1a6413d47bd83e6074a1f3c3c30f9209fc1d283e68f5f0a141c682ed0566453402480068c6f0f5c11382d30c6e0e641aa88608f070b9c4a9476984921d1e8b889d88e7b170c3b2859f0a8649cc28c86ff8da60052367c5c10fad1b362e685cf17a9194e2f485cd0b9e2f922ffc6e322cd0cc61df880a849316d45104225874a4ffa034c2490e8e1efc3e2866b0cde01a483d907920e641ac3678fd280d309243a387bf0f8a1bfc335865300d23f8c84890c1219e14bc1268f891dfa068c80b40698e8e09243df87c5044a01a47eb9089211e14bc413422584921d1c3df87c50dfe19a43298247049a0cc43668769044a40dc13689f305ce4f02112c0690aae479c45b88bb118621d43c185ff044a1cf437a90ca8ed33bec77a8ed50d9f14bc180888484931d1c3df87c50dfe19ac33786530ed201a43de8249049a0cc4366834f033e3bec3678ef484931ef43a387690f7e1f1437f86930d2a18243d78eed2112423c12491c3205e22cc74e917513f6420c8a48f9a8f5f1f14335866f0f5d1ef63b487c50dfe19ac848866b0cde09343d78efc8ed319ac337907b0e8e1efc3e286ff0d2619ac337860920d61da43d7c19f069e28c436647699dce01743b4907920e6209c292852b0c9e41b23b4c2530ed2409a3d3c7a71e06092482347a7848e0934772479ba04e094c83e476980ba094c413902b0a4a14ac811804f08691d1e336866f0dfe1f143b487471de11e561c991508ed31bfc3df87c50cd619bc336908520de42ac123833120661b3413689f3069e0b9c1da92108e8f4214126906e8e0b0f7c8ac46ff8d2a1a4c60446cf8aae48bc8f346cd8d263572357c4f52575191632286bb0029000600086fe839f00040e740178002005a356c0010f7918960008a6c8c470004730456f800215ba25fc001097d037e00080de8c330004a2a4611800229322f0c001146d133e0008a2687e300043a343db8002283a1acc0010ed10d2e0008a00831b00040c6431f800226fa17bc001133d09d60008e8e843b00044c941f38002263a0f8c0010f3507be00084ce83db00044bf419580021c12099c0010f2904be0008194821700044bc410580021b32076c00112e9035e00086ce811700044b640278002035a011c00111c50076000880c802b00043124007804e00060038001076e0052000c957000e0e2c0f7800103da007412582450c3218440f881f316922c2c83580a50e6e1cac357908705a61ee4844834b004611ac22f908312764212011c001138e08744f64015800e0e2c00a83e303de00040f6801d049607cc1ae835917fa278a003c01503de00040f6801d0496022c07681050f7e001c4a2835d004640bc84781a915090416003808b12cd03b6045801507c607bc00081ed003a092c12286190c2207cc18f832102921efc35583a7000e2004082943912c1022e00a83e303de00040f6801d049607cc08b808b020a0e9c076831f064205243df8801287229f2076c01503de00040f6801d0496091430c861101da1abc0528f93169103b63fd808b802a07bc00081ed003a092c12286190c2207cc35586ad16161ee43df80a506ba0d6c19088b513c2275c8a789a707ae0f6c1a78973138227940b38a82802b00540ed8a0a804700040f781ed1692304c17f8b4c802b007400a80230116001c4a68a4f1622039a045c001002a008c60a89ab01ca25340648ea4803b255c00e861900020914076861106f61abc1b4808b06aa02940ea81dd142e29f44c683a712b625ba076c00103de07b474a408b87e228d200ec001048a07bc0f6801d14763a5200ec01d10061fec50b401d8356000412281ed03de06bc91c8a3b10020d541f6889d228a06bc08581a503da07bc0008245247228ec39b861d07c61f141c086190f5e27fc3f682f7003a022c53e85e113c64c7c534408b8c3207bc31181f30b8a151c3eb851707161e9a00ec3e3000209140f681ef035e48e451d89ff0c3218443e286af07021cdc3d788b5002a007431180230f9e1dd48a783d907ae078409180ed0115048e20385a925ed041608283bf0782244c0978970821700040f781ed2791022e08a8136807314bc01c89b08003266c08583b91336042c9f686c30012453c0f681f11336042c15880bf27da26444bb86190c2207bc1dd8947034a06ac0d7837f06de09d439883d50d52201c3f3845507be1f8c0038b110f96048c0998129000225ac4f5400183de07b4735893d0002275486690b72082271477e400183de07b480f8ee720f20004433808a93ab07b419b900b1fe23b6c80989c58072417249ec1ef1fa63f8c19b8fc0824725dc4b081231279251e4cd86190c2207bc0f6827304e22aa439881a326c21ee41a78a31000e251a4c8c3f3146925ee1d193fe92ef07b40f8899b02160ee41588b1103ba4c6a4b5c36f06aa25dc4fb8007128e028c343410592f60f0c4c889d5020a25aa4bdc94d14320f3c1e6897b020a27127d0c5b523353e4e1ae89e287b70f6c8a74f91a23e44942ea81c7251225024abc00712ad3e3e1ee937a969307bc0f68b489eff0814587404d93ea01342a44f758b8e1f5a7b9c20b14493d761a1833f073d3d6e09d805f10111a3602f80ad0d193d5617692a69ea301f47c749b1827626c23c5c78b05de0d327a6c47323a90aae15582a523f9)) (q (ReplayFast.packedGroup 6 0x1d8c4b34173a88a435c0d581af07023fa478b8245027600b40b9808c99ab365466a91bb1ba138766fd8db5237633d2702c78f1825380e1dc86930f7e37f650587d69493292406d80069b13193c94582b89abb2ca42748b189a830e8c1984bf186ee2fc269fc5cf152933ee840832f21ad29561428a5499ef1cdc83a4ca589d22bf25a1c6090c1a182c1798b429937173c9cf4c159ede3c8408c8fba982715e4601ce63241a10fa4adcf191e3a1c6478d42f185e24a9a3f3d0b10fce3e9a35ec3e10bb2073405c86bd12b612a414f923f1fbd1af635e93728dd31e643cf8a0b099e1ba47ef4bfd89ea514a5eec42700a52d76100911c969b081400a46dd89ea13ac6ce46d18da21b7431187271cc51c0638086c096935064196854c91470f0c47488a311e5230e1b588c29623167482246e98732300a36bc6e90dae0052524ca49000d2c2e3b3914895530b9c3d28a2a950b13d42758dee8c0310dc90786410c8e1802541c7b30f760c8a53ec735056d11b605e92b3094e25ca234d2af08da11a486c4a6d87860f34a0f4a6992d202f2532c4f11bb91a6e349869b0029298e2758df28f7b0f743de4a5d8a3a15da421c843024d295e22284930f7215e2527c5db0a2e4d34406875d0b5e19dc3d4801d1f0a129ca234a41a69a29042b84a4da5a6397a1acc51706b225cc525c429285d29264b491ea948f1bd46f74a458b9a09242f484f51bdd290637386d512e528ee2788d88946f18849fd4a358316078a16cc3770402025416c4a319a66280c6b8499f8312267a513c4f51a4d2886370914c94330bb49bd4a0d89d6365a4dfc5b30b6a2ee24d5c4eb1be11c9628b85c30e49267e0bf80069337111424a48a5963e13a459d440d8b0a1032433c077000d20160eb870e81d31c3c40287ff1c7603a43878b250ffe200c3f8886706da0f442db81d7114a13d464d8e4117b20eb4958885125460b0c67c48a5a82a16dc95d85e9193e26ac4cd8b5c90cf219c1e985b703ae229464d8e411af62f641d6930b25612296a0a84f525763272433c5b713564ac44288a1903ae267a3edc7770fb60b52074c70f0ffe201459283f307ee219c0eb8e3b01d21ffc40187f1100a0ecca0a82850b6e2294375914d017e26fc51085e8937f16dc47488eb228a2f6c0df890707563502452c5b7282a22942f48a0d1c01219e38787ff10061fc44028b2503ae26fc2db89bf282a2f6c50c88e910ce17a2510c4f51c7d28668928d0119f52836475914513b234fa4e6c53124ea0c924dfce3d1c7233dc74d8bd6914b27344df8e3890cf3f3c70b470f8e1e1ff470d44b7846a2612203ca63096d048e75e840702465044433470f914a1c3a4e2c74503c122963fd8e1a8c1f0e9c3074745a2921c8c32683b90dbe45340248285036620841ee904b26f622943a281951cbe00524d8d17104911c3e70b8b2514321c3c6db8fcf0b6e0e9c4e2470f94322c9427a8da5136228343878e1c936313d41dc8a270b8e1bac4038571284e27c46a085b713622882513c4f50b6e274c2db84f51c06448c4d8d14511d626c2510d3211c55267e4cf8bdc94331fac70d4a1782ee28568e2800c941f0f0c2db8858941b27c464f4a0b8dce1b5400a4a01874626424ffc4f50b6e27524fbd1fd0e924bd24f7c3ab037d17ce680912511d2173c2da85f293db3ad485e49eb88561522415ce8d22c51e460c1882b0f2239324f2c42109b5278e27184dc93c3205c30349d78b9e2f124eac5cf22de34024e6c4f51bf9271e1da82b687ff0ffc7ad468d87fe1a3240dc3ff103520461ff8810801b0ffc006480987fe2022303c3ff0c0d23de1ff88f6902f0ffc40b445387fe114a410c3dd03661b8c1da82851726410c73e80e3032a3e2c4104707892619dc7364533850a0f740d985dd0fe614cc383916b073e45643a491fd0f5927169ff8e40938339f453249bf89ea13ac6ff49ab935613d464d49b18bd2173470e49ab993e30d451e8c9a8c2f285430b49a789ea20724cfcb7114a22f62161c3cf0f9239ec07b827f14521ddc161499ba54623a24c9d11f19491ebe0f687ae93230f0c88d8af2931f0aec8a4498da6b223aa430c5b710150cd61e787c9224a447c19a889086cf0b9c1b388609307291c4af497f900607824bcc37501d123ee2dd83cf149223ec9f74977872a416a4bac67712e91fd6051813687ff0ffc3f58a5687ff0ffc52e44018ece0edc75743ff94ae1ffc50687f508020ffc967889d004925d68c581d100ee10fa4b9c7930f1200524b8c149134125b628e8ea692d70ee43cf862301161b9c1068e7692cf1b9c3eb4961803a48624adc5170bba15da4acc7a30a65255e27e9324825f176c09781d292a7107c27e859f09b1253621f880d00ee02e40f9810e8feb1fd4525482787c203ba2a0c6eb2292150481647f58fea209a4a3c5d723b1251608580070856151249ec77322911fd60ee87f4916b012c89b48b38ab625023fac1d914ae256445987f5113522ce76c89828feb260c89288b313de1fd41b98a5d1cf64a8c4e648b3a24a260c20083ff192229142eb87f514ba22cc3e488c1135a16e445a493b88663cc2489c6770c65238e21292cc91870b9c70248bb85ce0da454048b58a2e2902459c5d514b921d605281b090cf1294085482783be2832406c5db24e11f9e67480f717910d4e33b893a85b7) (q (ReplayFast.packedGroup 6 0x451441f93ef222202fc0a485c722921bac0c2812509c6137426d85a909464acc30c945a824b02fc092808103620c6415a4959800a2c2c1ac48558cda15e23c7c82724de4dc43c78e63030a38142bc90690ce6043c4b491f10162271a25ac31123010d662db835910aa12d4475914522462a146f78cd7147a37ca25ac3a7096a0fac1e183bf1a0d12d62db889d228a448c25a4855800a22ec1ac83a710aa244e1f588cd877a0efc661485586b222748a291231be10d661d3800511860d646628591000a230c1ac8cc50b6e46e425aca451be50d6600283b5104e49bc8b193710f1e398c8ce8e6b1c0a1114339896923e20ada1a5c3dd050a06cc1da882714aa3e2c084810703e63dcc9b440ed9c061f1a024c5c7099d00160248aff00922cac0248adf069600142ef83591a7e2a5425a80ed13421fec58c814916523c244af44b587820e8c761898715de059c1ab8f9886b329041a5c04915be2c8c1d19321228a227459587eb250a2cb2024c00500920d6442a834b1742173c2db88cd228a23ac25a85e8919b2764a118d970d7b052497c40eda43203b415d434b90aa0124002834b096b283427a80ed1b510d2e024800506b2215452085b70bbe0d2c6d688070ed203b46cb434b8a2e46f40d985db0b8a16bc24e83b9104e0d2c6cb86bd13b2032c9668857081612d2435c4f50a7714ec6d5485586b201246d185b3264245144758dab0fd636b42e685e909ea14ee3fd8da886b33444024c3590092185c5e54049800a0d64024853b10aa13d44d580ed1c4921561d384f51356384c71293210e8a208e8a28ceb113a290a024c5df009207822bdc21d039d01260d983590bbe14ec2bd80490b6e384c71489b3264115ee2ed81b3000a209c1dc857b0a2e17142d780b928b646f433b844506961e64087810b14164b3421280e7229915ee1dc853b0bb60d64002857b032e1e8c14f87ed0aee15e4588851d0886282c3eb91e10eea1c447bf8285263915ee7098e3b1ae114ee1ac8d3280930ee42e28185100e1b840248a4f0fad0d662bd83590c2e1fec273435989ea138c2db83590fd6290441183c310d61bac3fd91491c2239343a7932102a606148de92b310aa144c9e388cd0a7521ae27589cb1bd5208e27a87fb1c4d15ee2ef81e106b2001452085b7104617343b485e911d645149f79111264202fc0a4857b1bd5208e3f58e152642451444e8a031ae61e5c1ec8f85032e4b5c91292b316221474221854d0f6e38ac00a8a0b07321fec92986c08af706144d086eb0b8e452471587b30f8246f42bc81b10af6414a1acc5b7074e1fac69a87fb0b9a0f0c2f18d30800b001457f8359000a2caa1acc00515be0d645018b4915dd0d6644e914526420d6459145fb8bb225622cad1170bd10d6628b85c507721d944d0857122924972002c5df000a0782149d3211a21072e0718a48831f15dc2b98189248d01560c7934c800b001402a81b30dc217141dc87fb0fae1fb40c28049149d063e3c9835882e710ac07184da800b05cc00284f11bb504866da93211a3500164358173273a163c4759145039623b441f8055030a0ee4370871703821fb451d9149258a478400287370b2a008c9a0879d1cc203c43138633031e3074090400589560a4c2a7901b21fa208c2fd832b000921ae02a804910d522d62d493c680930ee41ee87450e46288402480ee90d7177c02a81730fda0ee4370886b0a164524962859526821e74730877501e2189c9b8926f0c9a063c0b29181017e01ac1aa88408b2b4b140c291bd0af21474319877501de19342ca486b80aa05cc3f6818507721b844358f850c4e49bc2ce85a90fae44dc9e385b7180e274a435c823180e163c47988251461208e8a485c726824acc9e388b509b9063e82a82b482e71fec02ac5df031e015428b8627104e201a02ac5df047a063c02a939d02e5072e6c693211a1905ce2878185038206cc2a7901b100e0f544138c130772189c3cc879f0f4615942ce8a0b26ce43ac3eb8fdf00ce472401181cb02e501562ef818f00aa201a313c1850bb646f4489857480ab063c2ef850f047a015441344698c861aa202ac0f1077206142ed81b30526304c3cc879f0f4618cc50585750b3a16a428f87d7270647848e487750c9a008c52a8627206a46049e38055228e01b40358eb508d20d541c08f33048a3e5443588228bdb10d42f6418f9482177c287823d146e063c2c788eb030a45146578d9713b234420c7c5df0a1e08f451b87eb030a32bc0c78e1d8b6e362c2c28db11c3a28f46654a37847a177c2878a37215933561428f8e946f1fac11e85df0a1e06140c78a37195f452437585c71c9a4acc9e384dd01c644da0c7c1850bb606cc14283dd01de4dec0c78e6b283249542ba418f865a153431986150f26063c1794a378b6e32bc51b8cd4847b08f427a8dd8995f1614657897b1c3939ae0e68578809301248b14d39a6422cc251dd39d1476163c47591450b6e39ac68c49d393a634e42c784eb1c1939ae4ec942302a63662657cd25237632ba69cc8eb228a38749908e6a980f16dc6038d3913a6335269cc4f11a7139ae69591bb19692c5e2128496948306141dc8a4096274c8456d4ad196662cbc51e8ad095972b2c58b8a3d162534e69ce85851a7225ec71b4e61904e3e143d44e4d8f66452271dc3a326420d5c8014e2b8772) (ReplayFast.packedGroup 6 0x504154840d007e45741f983b126a20a1c05a81a3108e15e43d187a50e26282c8bb86c1169910360d185790f3a1e9450582b5056e081420642a9828202540a0896b04e600141f983b1055200fc9a8915d00420a1c0d181a9073e15e49c183f984022732154c91312d609cc0a0823d0552182421790ad034615e433582431f2e4b144f18e1285530014060891312d609cc0a0823d07e60ec48d182a90862075c0d181a90b6e0fe43e58f05121e1e4c856857513c617643008cf287f30ad415b8201040a0e644b48793028d0aa610189d3233e0ad20a0c96b04e608f400283f312260ec472492170e223ad40a0818b02ca15e436182af055200248fe827082830fcc1d888ef028219bc4da83f9055e42c46f341418c2a09e4138866b04021024152857902820e7a477d1a308d11c4638986430bb21f8433a857909961c4403c82891eba23ba139c23d000a244c1968a3100e246548be860904e610bc10092c503ae16dc8568a379796278c4ea8cf29463510c2344a2b83523d54524474d8f3a1d32234c27908d209c20b2c3b1031606c4023920522ee008410081648c8709e4138864315d520ae4b484be8f4f4f64843479b90561e9c3cd49e393c614ac29681a91fd9278e87281a90a5e3f92123d0d7048e42024e9c20304e5271e14283b124f2459a4d9c11103ae00124b5c3f7000925362db942b0bd121b60da886c92271ffc002490f84023acc8a04243a30a090c2bc482b8f4e3baa324c2b70c920ac23e6c49704f624723c9c51d26ce3f7c00a478f89ea13ac66e46018d9a17a447491251a022f5451e8bd08bc303dc5e545b188fa11c4783410f89d228f2002c10f000a36aa25ac735256e07b21acc5db030a1ef2002c0050ece0d6437e85db07ba3e2c1bd81851f0e1ef21acc359021e36aa1acc7fb06b110762e2840287ab13d46d44359800a177c0f0890f06b2201c41385e10bbe0f541acc10f06b22c0c56485b7000a177c20e8b07147a2c2c65243598bbe0784487800506b2201c41385e10bbe0d641eac0050a1a0f542ef8005100e0784413890f100e12d431387990f3e16742d88a0b0512133a1acc0050bbe40940f081850bb60ed4909835906f62c2c3b3878f129a14343c987b91416180407791e912251e3e08780050bbe107458586dd03c20d642888e1d21591c061da913c833306640c88a488da30ef41df8ac68bdb129c904440d85120052092c499092e1cd490782b5009645da087c5df03c2043c0028285076a061481285db0f7a082c9b4840c821f17b4087877712d61b442ef8005081a1c0448781e1024a45243af87710f1e1f3436d882b15ee2fc41ad8ab08f9b16dc3e6478f87b22aa22f6c40d16160012224d0751555043e206896b0bbe001438081e1030a46f458892b30af21474087818516224acc37184fb20d213743c789b2821f45243b886e30bda11244d9926f021e10d406d9168936740941da80ef14920e5489e45ed8dc600548ca8e5f001e1cbc2f6496b881a1b4400285df12b32c2c403483b8e26397a368c7ed0da11e3e06d810e8da3177c002840d03c2209c48785e1896a1e643cf86d70fc2397c02444b587c2061425a8c12883b1e3c0f0440d8bbe07840c28005204a176c206851702c247642ba86770da20f743de80ef0022003c31986ad0bc206c42a4830d08391b46206800527e6103436885df03c206142ed91d90eee04942db8d5d10751b462ef81e1000a1b440f081850bb6476428b85750cee0d644ac850d07a92566319882690773b8c596482b967e371ca01440d881a049459547cd90762cb2374c6770cd61262057c3a7015d16c60c28627182616742d487e10f3e282c36084ce87ab07840c290250bb6243c1da880707aa209c41584b50f321e7c505926f22c6244c3e687710dd228ac18885b0922749bca02859d0aea11144b489c6896b06141da8e63162215e4834867323e2304425a9404905706ac48987990f3e282c7bb8399051228ac4b58f131055244e0c290251cc615e4834867323e249bc4b48f76881b1fec20646018f660dec1c994011506483c995440d8bbe00141bd81e1030a40942ed840d050a0f743de80ef02ba44849d7440d8bbe143400287eb06f604942db8d5d163210342ef80050fd635741bd81e12426061481285b7076a1d9c7c3891301de47a43008a5712d225343c98a0b138d253658880ec881b2b4429f840d1595244e3b38ad106f6484c1c9940113ce483c0d490ad0b0a2b2c24d8e030f722c42461c5170ae601ec8ec47018b86145c46181e08da3145c8de8185101a19dc81283b5104e1b443cc926f00ee46044b4894d041a1c0400a48c38366176c526851702c206148de918d1152186440643598a2e05842c0837b030a46f44068353036104962ef812503c10d2e1e183bd17350496002812506960f7414283b5036639f45c9819505a6208416b8f7703da19ec33c8e6a869704941d3834b06b220f437083eb1136227488f9145224637c42e385b727de02fc1d38e29280606143bb92b313c64ffa41ec3c3077e33b21acc7ed02490d2e3fd81258bbe0d644038359024a0e9c002882706962a140788df1107a17e21acc00511861fac58583a70b6e0d642e683c3148a178c4758e591bdd0d666f98e831ae504962ef8959100e00144ac88bb074e244c41380f1000a0d642db889d113e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eba020c2a909c604fc0208913000a0ec42ef83f30332075c08883830ff213ec2db8125010206a40d180c1017e210c329412589f61cdc1fb83b119ee095448e823b024a3cb40c58d5502c206c21c1c1d7022214341c181a90346025c05083da870714340eb811107ee45241c1825520ea486c291823a8707171c8a486eb090a122c7e49069243e15e426f817f03950666002880303310aa64d982a8855f110c3358578855b166c8ef42a9800a200c15440c1812e028406082af07060ac415b9277055a39f41888a11096a02f4a04920e87070e640a389688553244c18e82a9034606a409f8097014201041c183db9492409495383991afd0e0e15481a3000a04fc05081d703320fcc1fb804112260ec4201935122ba0a1c12f871307064dec2bc874907b616742cd857487b70f6c3358fc91bf9100e0d180a103ae0fcc1fb83b101820abc3f88713070615e42ba859b07b619ac7e489670d550f6e7a384931aaa100c9074383888612247a387e724ee0ab41758a0a855f025c05085a90a3e29a435642ab8dd6452490d82b4855300141fb813f0082244c72480bf03320aa407180db03ae267c0d88149055613d42738ce91a0216dc80881ba8557421c3d38191123a42bc24a864124550aa67248a85210e1e9c0c890af1d6a2872136c5d9053d0666002804112262e740cc4243893212543208fdc8407147419e413f800a47dc3a6825f000a010410181d712260fdc09f88030d6208f43898f47215a1f9c02186eb24ee1f443e5892f0b6e100c51b413f848604fa12fc7f10009080e00285df0c7200144018202848713c46044203847a00141fb90870082244c35890af032206660eb813e83230964779413f8b6e2fd44ea8b4e808300148fb8040825f14743d440e78a624502020c0e701520014401804101ce00141d885df03ae027c04a81a30352292481292a70732143c11e87f10dd61c4c159826d0fcd010609785c501ce145c02080a903524a0a020c04500821512073c12f000a0fcc4b583b101ce04fc0c886e30fc64d4c0cc84b10f3a1e943178015056e397c06d872b03624b8c08541918e5e45243759353033212c43d2883b003904fe09780e712d6001448985df1006145c1f983b1027e3924060850f2432107c97b825f1fbe00742218697092d04fe07180db133e06c4085813f088a103209fd2710af201fc2ec867926864522073c12f000a25ac48985df027e200c1f983b1040614342e28ec3076239240c5819122ba1c4c15581b102b2039c4b480b5108e090c37484430d2e08bc33e42438b8a282c3eb86c10039080e2888e490b8a062c0c8915d055215e42e2879d0f4a282c23487d723fa0a2400e41918a2e012c0238544827f04bc002896b1226177c09f88030e220fcc1d8850d1c9245743f885c50e2606449028eb50b4a00841438201055e0e7c91187d68323171428b85470a8a1f2c0c884990d2e00749a18289243e1b020c8d18523ea09e209fc5df0a1625ac09f87e3000a0644219812f0a2e0fcc1d88e4922ba0e0c75a80e70e6200841438b5d073e4e0c8be9223286e15ca0c8c00f040626d49eb8270827f00144b589130bbe14441ed8e48825f04fc121812f0316027c0c8412f848604fc097800507e625ac26684fb0e5e1c4c37593531cbe0664258879d0f4a005434f85948e5f176414f87a30e5e0664258472f84064d4ca1e91f0899b090c09f812f000a0fcc4b585df0316143c37187370e5e1f8c9a982791cbe12c411786148487090c05484cc8e9b00142ef86399006143a121c13f025e00144b58913099a13ec31c81b10fe245242e386eb0e26397c1218beb0d2e133a121d1472682090c2bc848504f11c4600782030b4918e60c4817f0b4a080c52444cd800a200c09785df0a1d04fe097800512d6177c2668df503160fcc1d8850b0a1a1cdc3f18125027e29f4221862f87320a241a686158f3a0052300c51d0e99133609785df1bea0014097896b0762177c266850d0e6e4fdc09244cd899a04ba2d2c9b504e21a5c8d144b1869e12c41a64595840a26d2258c2ed045a2922206d18514610e0e75a8279070618548d143db9d6a0fcc477861505520e0c335866f0996169c138862f01ce0a949bd802105e50e0e1f983b126ae26d45f5915d01ce0a94010938885530cb45184273888a01fa097c005100604ba0c8c095145505961969261069d04fe0b28731055e26d2097c00507e625ac48983b1025e064413980e301b602a44cf82a9027e0aae222822d00fd04fe15480a901b6038c4cf81b114920f6c0da813f1fbe0d341a486e90f3a171c00a84b105561a7c3e642a98152036c071899f03620aa42229069228e125437491dd040239cc72f80230c710aa60718a49048609c4152886c84e704bc0548e48832304bc0548a85025e25ac00289131c9202fc0c881d70b6e165447488eb224a45140df81bb07060eac0a481b102ce062c8c2862f16fe173c0e34191892a1264025869f086d05060c88f54825f00141f9896b122608f40a0812f055200fc04a81a30352292428f9025254e0bb413985790aea17649a0914885530ec4139809f012a068c0d48a490a3e4a9c2ba83990b3616946c484d884e70cb4038919522fa18543048f970eea4522097c9131c9202fc07180db025e16dc4cf8595036223ac0a48fa4828300144b583b104e6) (ReplayFast.packedGroup 6 0x226c44e8907228a1c12159c3a707861f2476e889d1376262212ec3c31ffe475a09ac117057a096c1d381351f0229ec4c44135800226cc0818135146e44ec697425b85420e9c1e18bed136e0fac4c4889d06ba0d6c8a28ca3189631744368e5a83f3226c073c9930f99019603286b0818b075408b80e714f22f7c67f800d184502261d38742801b0e9c2ea83c30f920fac99c889b113a227c4e98e5b224a447c43b80c501a24c240e492a1128204ec02f83ff0df21bdc15f82c1102e00344148813066a1cfc30382e503f20d7412e825b0d020222073c1d5022e2f1c1e185d5074e0fac4c8889b113a27448929145261207244e984571cb5008651080e7056616940ea8e210b76008416c8b83172a280c1ab889b0d92447c0a4815312222f3c4d08bd685b300842d282bd022e35b469783a707861f24501835705be22744c481e9102500863b382d9076200841bc49898baa0e9c2dd83c31dba505c2b986c91136034409d912512ef1a340e44021804228aa159c3c303aa0acc1bf8a0d19422f7c06985d50b76506c4289125261207240b380f1267623ec6be42b3941a3912073c1d514420acc3908e1f01ce339a390c7d9100d19861cc897681cf0f0c0ea8661074e26441f585d1113a2f5c8a289d31cb602fc0a480e713422782330c5d50b430e9c4c842b3856616844e18ca08b430e9c4c885d50e422d7a159c9c3186d08361dc8285056645341ef8f8b041a198438587091312168426745a5844e46b42d2836f146128ee0808006946f4e2c6124a31820604042d3800687630a141d841a788a6069a515c15702ba001a510d1e31c451c1672d83930292279a1d8c2d9076104a614283df077200040948103026a453432488471416087411a870494330dbc99d4a0d85423222073c20106ee039a4f1c40d02a907ae0f481eb112127865e793211705270e4e18ccf054233fa4e1c7211d3236f2105c20b000d1f8e2ea87c90fc626b24d9cfff1c9524161df89c2889726cc2254175943621441e1817512911d0e990835d0e8520e61df835705be20e448243e786ae0b7c1f349d38b764fba4e6c3b90fae4c1c98e49b5a1c643ec2398f18936729d44be49af850a0f5c50c497d8ce60cb416a496b893619b424a496795da13d46b249538f1e2b324a6c4f5152524b61458006922740449df44b989d212e44c1490f9922314a363ca1b157912e636384b891df13a470c47bb85161eea471cb6507e62dda0c6c2e707b206cc9bd8287076a3f7c0c648a587320e3c191486d82921002424ca1b15711f6e3ff8d4686d7089c3ed8d0a831b0dac3b38fcd262204cc0c6906090871b8439c483b92222e623fcc3c3077a35a23f3c97d0b1d07de0fb8ab285431b1c15047e38a2623023e8c3a507462ad20cbc1971dc1081e103827a804f009c2f042a1874a25441c382a08f9b447c89293090712059c84f47bb87ae426a3d7c1010f4f040c003437186e2089c053933e8adf0dac2b74793800204a42f0438389d22f22177c4e909d62b4a129d17104a50a8650d80d3054108be2e68bcc83db0d341a7839905da0bbc117822d03da0e0a3a6ca1b18c51d2650d8b648e5f13ac06d472b8b9e260a388c08b1d4d1b5e06580d315851ace2e288e28cfb4aec64b4675941a2bfa1fbcbfd11490ebe2e1895284ab0fdc12a423d847a0eba31cca851ab917fe1da92948bcb057c4f5434b87820d2a2f0c3b91441172600280e88b4b0a143a84595935e3d420f2c3d703c915f603991d0807718d401d457387823e622b7c3b50add094e2db85e4805f094c017454587721b843eb4531874e3d5a28fc3bf07822dd2288c3bf07860f045bb44df877e0f045b944d3817a001a266ca631659132e6cb84e51b1512d650d8c66896313a46d444759b5213a46cb4411943631c2207c411081e278222bc0d102761a32206c8490019100e2e78ba087e70efc96c43db947a36b21d8c02722810e0e01382b686fb1bd46d442a9894e503214fc7bb0af1094623a825084bf1eec2bb41118bb20a7c3d18110824b049454b423399ee1e9a0e5c66d0ae5001600289131655066628790ac821f16d4087413f8dea2192097c79d26c904969908a8c81c73e6c26982b281b72cf42748b20818304bc2bc40758bc233aa032c2af0d5501061e88846803706740d18053133d00160028803000a244c02081250036075c0328a2f00ea42f48c94065800a244c0208125003625e40eb828507620b3c12f86eb229235fc8b382b30c9a4dfc1be80bf01b6267c8aa90bd0eea025403b85170c8615d4035841f092a17240a484e31299006e4bc83d3050a0ec48c48065027e17fc37180e301b60acc0cc82170c1a006c11980c108120e7a00dcec91242006c179917f09960e7a0ccc2850d6608a40cc8194827f4624032867512f20a141d8813f125a1bac8aa91491afe459c15987750ea24dfc1be822901b60984085899f036104fe032918907a60ec409f836d04662a0417782ed0396115a09fc3b107a6462403282a90cea0a141c186d70a3a3b244908189027d0aa6142937f05510e0e8c4806512f20f4c14283b122ce0acc07180db133e0aa47648921042e006c09f85ab16850aa614286b3045208740ccd35f149104fe2ec87e10af904960028803000a010412f81d712262a146f88e29179616d440e4111859e0d3a060c2ef046a)) (q (ReplayFast.packedGroup 6 0x1cfe9f985ad877e172c2d68e128d0317242e583f70d011a3e0c6868e8e0b32545078e348df31734647468f8b6e445464646619c6e23fc655457b8efe24444698780831b15ec2e486610df22b143fd8b0b031a1fac2db8acd0da22b1c56b82ef0d1d1be62bd866115be1fec3b38b0b031a1fac2db83a70b92172c37c83311322036a37cc3bf0b922bd459e877f12221f0c49b857f104a2cbc482816106f22aba330c57b0b92198437c85b7074e1fec65984f527fe1fac65a46f98b961fec585818d0fd61e3c2db8cc50b623314660868f1a0919862e485cb077e16c433087fb1a6119862e487fb161606343f586612376382a330c3a70b6e4ffc8dd8a432582259a2bdc6610df22b3c2bd8ab507e6226c88f8a6b0fd62b9a2bdc37b0b6e1d9c1db83bf074e3bfc1f5814911362274192911f228a21e40fa8a6b27de1fac56186d704fe2c842bd93148df3198437c87048e43172c95d470589ea1fac2db83a727fe16dc61d883d10b11be61df85b710b229443f58c8e8cc3198437c87fb15a51be63308adf0ece0edc1bd83bf0ff62afc13f87eb074e2cf496c8eff0f92226c0a48bf311211a3e3bf87868cc319843fd8c390b6e21641e187eb1a091a061d388608cc316dc88a87fb191518be1de85b18b6e0e9c2f145ad8afe007a1ffcb3312222bc21f2c3a513210ec628080e10dc63d2452d436b8a0a12621a4c5c3128905f60be934e83730a240dc4307871a357a009c013001e066a144c2890b6226d2144c46b08ee11e478542399e324ee42328f0c8373507478b4073809e10ca028c0dd1ccd00860dc83b900421b8411c914914b649b42808289205a01449f9808b0c9e1a3c7bd8673014a1262028c021037208e452d86e10a0240b402880e1077249b414391490c9a07d43a7914d10061fec5108217014604dc0ea80f1132e045403982d91a8a36fc76e83a711362274892888313322e0c1838b9485b30e541cc836f069108e60ed83b08463024c282899a84370e541b4818b204a4f6c317823912d105e63708b5d01460ddc1f2890c814f1eac9a18677101902262e2875d0a89008651081b907720ffc0108b0b01c21bac8a48571229a1f043b187ff014e0ad41558217013207540d881671c3e0dac8df8ba716962e0c5e783c30111029e0dc91490ec61d5c1dc80e10dd645343ec87131cbe00543d987bf0ffe1f042b88b0b014609e413d93910436461411881d503722d04143827d22921d3c1dc80e10dd6453408a80a70c9e45a490f81790b5a36f46a182d91c5916b6536836b0fbe24c4499914510fe198416285ad196119866d793211a290ffe0ed83fe8c6f17144e643ff8e422882010c1db004103561ff80d48c230eb413f83f311360cd414c460f85320faa116d1250cc23e444cc822d01e2037c8f58006853316e41d6889b113a44948a2899926124fbc0de805f019e030c14c42e5912a20420dcc2e5037116b665f85ad19e1181e05285d9813224ba2e9c101259516ee1c688528b270bb40ac927e825f0f5c051836f044e4b7c31b812f0d3206521b2c36505ce4f54355922b0cd629c22bdc6c31ee9073e3b89404831f145c17d85d9039e15ec3cc875d031d15a627e8c488373076c0dc40a7814e13f409b436b8dea339a0dccda71c3e06e4644430992d600720f2c5c706d20b9c18494051d3e17fc0f2430987be1dc42b442bf8bba1b4c37285ff0c2208743e58ff483c7413c98a41b9857e478c4ae83c103724b6444e91451136447c89281e306120af41d381170392071c1b587c90fba26ec3bb841d146a383c6b685b902d206f414a81be86d70f048f181b925b2226c89281c9038e22748a281e306120af41d3811714fe107471885b9037a06fc16fc13b052b054434641b9a3c625740f1830907820f8c01083a714424b6444d889d224a447c8a281c9038e1f7c3ee80f102ce1bbc3bb8d2f052a15e41b58d6d05be0d5c0dc89711c410dae7429153046a258419641e38612478c1e083e30042171c2c9836b25b2226c892911f0392071c07881670b761f743bb81e31c2e47cc6b645bb9c7a32446c083d706d20b9c0f18a191ce23a7c11a87672461164e2ea85d286d70c248f183c107c600841b580f10c1d0dae69783c10b8e0f8c71192d91c2e226c44e8ecf224a447c8a28d6d1c42071c3ef87dd052a0f5c1b583730eca059c377877720b63e443c58e850f8e0e3411a89950d3623e2184d1e30b76339a0c7d219031d0c1618286d30dca15ec311875f12d90c162e39405073a01243b8870b039d0bee3b78a4a8533053450b42959a5e4c8470741b9910645140de81b9060a0c242c98299052a0bea2b4c75f0c0e08742b48e85046a022a307d1270391152e89381c6811f023c0df439b9302171c384870b0fc2087400e851922861f947ba854b07360cf2303c7e11d0a07c22ffc6d30dca07c22ddc95d074a264471145a58dca012222bc27f07e6246c98a43e597d60a243af88ce87630084172c7fb1c410b662d68d6c857f07545e342b387320bac187425d8b8a44b212dc00702161aca0fcc0a326ed00860108dec826b0ddc1d881570bfd03162dd860e8043369c0ea8a210042031409a8bdf074e308c1e189511942096c6be91f306b60f940fc8e3884b739142b789b306ba350a09ac1d5178e0e9c15e83c3022e096c142813504ba0acc1aa8bf907d6) (ReplayFast.packedGroup 6 0x249e7298bfa83872cd40e182d484ef08ac13b491b855e460c060c0c10ae919863308b3e921b14041db86df25261dc43af81951d0a0b5439c866f01150fee14283b507f5242e03d886c919f0a2c8f547e39c4e13d459647b18c1a18243d846a38d4e09ea2f7cdb11c5e36d21f2cba917460f945d642ab89de2f22028c05103c6076c07441e383c6200c02842a58ff637c20f1c05103b601440f1854d0ffe16dc712890b1655078e028854d031a1ffc0ed88030436078a143c5b714a1086e2db8a9b14a22f820f1c0050fe22f8c54e8b6509ea16dc95f914511d6194a028c1e30ff6386c0f187fb0d4636ac2a681e304361fb413985c90dc201441db83cb204a38a41d3933913a6396c05f8149056e0a1c4b4899f01264f7c4b742739d32323210dcdf103c61fec70d81e30ff6086a11dce370b0a37a210dcdab0bde078c2a685df076e1b7c3f685ad25261dc481287e30b9249b40708179056a01444b48501050e0a9410d82ab0476193c18c899f012601ac13947e38fda16dc2e386df119e140471483a7267206fc05f84dd1fe612743f1889b07e63232467c5cf1656267464640b18162001a2f7c1e3031a084e3fd8bca83c7084c70c8213119e15340c681e3121a1c3c48d837b07960e9c5848eff07d613a42778149113617bc6e5491b8b6e366c2748a3d0fd636ea486cba5177613a42da83bf28161faca0a41e38426233c2a6818d178a078c6d243e58b6604fa0f1c3cb0b9e0edc3b38b0b0fd63dd436183a71dfe26441f58149193e22741bd827f03c5084e0c6854d119e084c1f28da917920dec1df85df03c21c961d38eff16120fac0a484050d2717bc44d43e5831a153446782131b522f2490983b70ece3dd437286d3002a25cc40f837b0e4a1f1c70886930b0a37621edc8550f8d084e467854d031a084c1ed83e50b9e1fac1d38b09132213a46f949058bd2257c4a643e5920a10743f589bf045e0f92482c4e9176d0f961df940a87b70f6c1bd87250b9e484c1db876716161fac7ba83e50dca1b4c2d98973002a241448643e59c2a0f94642490d827e3d5c1d28c8e87b72c2c3f5822f179a26441d28b5a8427233c2a6821308ea10743f593e507b5084e0c6854d119e2e843f583b70ece3dd436186e50da625cc1bd87c70cfe36b437a8212921713d44ea48cf8d46234c6d58e250a9a0f2c2e785b7074e2c241f584e309de226c44e9125228a07249f780f1017e376c451c0a5026d225651f89e2903f0f2c46746a3831a2f2a2fecbd50d9a16822cacb631d322efa2c4c22f003d139e2778bae83f3139c54a41ed81c214041d8837f0d46028c0fc85fd124e04dc2c4879703161edc1c681ec8a9b32b411fcceb0ffe08fa190c2e71d2d0bbe177895285bf05740d842958afe3d5a11fcceb031a234c14a823e854f16dc1e085cf11d20b7c4754299874e0f042c84295876a0dec3b38b0b0fd6153414a81611d2e171479483f91d620bac70180a510ea1f1c0b3929f0eee41d48e08bf6852b1fac58585b70ff6045c2a68cc907820a642ca82a7052a33048f98cf8852b173c14a895f19b24e8c66d42958f920e9c1e085cf11d223ac4519125228a26ec65d8cbd221e072488893ef02d60a5214cc7eb161616dc3fd83210b2a33a43e483a70782173c08b881f11d223ac4519125228a26ec14c8cba903f257c66b45959a0a288c670454d961616dc3fd8b6916e62dac1d384e90fd64ffc5bb423f91a633ac0c6823f0b02303c4fa80a325b6059c3f5841d1e52153466683c1103d15365b4889516a50dae350836a847f06346758b6d047e234a16fd125228a0a6677f910f03920b7c9f7423f8ff616dc08b8cc90fd608fc14c890b0642243461c8cdd1982341406988fa86431d9c1db837b05ce50643cb854d26220c842ca87c6921b0e9c2e7890d185e30ac61d88a312bd24361e0812d0542226c4e48ce10d9232e2485c767076e3dd437286d3121508fe1e085b7047e33d48f98cbb054f02bc200423f87824e8c15388eb0802451411f4299878216dc67e8cef186a273c096889b0d920a62485c3c106f6484c4b987c7002a19b42bc8167103f207c88742a78afe4e8c15188f302de0a9a482c58511f301a43e3489596ee14445b88b6725c224422f7d1250bde21d2364c5cf224a4c1488781c9282e1b240b4889491df1fb42d648d3831a1bf23e1c4e90f850a9e41282a6919f173c00f489f86d2062c3d2834f0cf615e244ac0330d190a9e1538cb68f8705bc8cd42a7825a30aa152c2a7054a136a0c6c7c3031a075c664488383ae34423a5c74b05e521fe2758a2690ef13d4698486d92ea3cec7314861a72a109440647c383ae063442987c287f305841da837707f1214e3f58daa907b15fc6d1481791d64e8a409c5b715fe36a463384f51215204695e8c848f8707543e1480d9b72160c6c947c3831a1f0c0eb8daa8f87075c3e147e58afe4af23e1c18d0ff636b457f85b70f851f3667d901a82b707340ad47c394a236a20c6c1d503191e3e1d38d350b9a34d44c88d308f03038437193e314b516b61db85ac8e871d0c6ff88ef0bd11d0e2e58e1881bf037c4f2473f817a0bda0f1c87903c516b63b99293100d06362d6818d19d51a3e95c91228b5b16b40c68d328b5b16b40c68b2a8d030efc00f40c587de031458f45ad8d1e17241df818d0e7e16b43b991490d01))) (q (q (ReplayFast.packedGroup 6 0x163c479882511d2447c01d80eb00921d9c0728f9f018a0dec0eb85df0a1a033429f82330eaa2de412b8157035207cc98942578ece3e7c79b91db07320ba43768ea903e61aec269423381d61d9c062870f007a06641d387f907d506666d089111a9d033605486a709324c4c3e386770212462a01dc0490ece03947cf81d7018a1c3c1bd83b725263dd411980cd0076138c3f1823d01521a9c24c87c703a206c40a481990afe2bc458083c91dfd06662db85cb0332179a01dc0cd0b6e01243b380e51f3e0edc7ba823303ae031438785cb0bd223a488f803b0afe0ffa01dc1d700921d9c062870f0b9603342db85e911d645140728f9f076e3dd4119929306f6177c0cc850f0076007c1de83c315f10666475914511d2234405486a70f8e3ab43bb843903a215840d885150292444458040cd876e01243b3929303ae03343f181c5141e0f52066c0490ece03947cf83b71eea08cc9498199019908ce82887290b02056c3de84d5119e0bda0ccc1d7018a1c3c2bf85cb1b461c142d892bb07863262066c3b700921d9c7ba80e51f3e06648288729181e160489f815b0f7a135406681a3262506662c788e911a20edc02487671eea4a4c07281d7018a1c3c1bd85df0466066201dc2f50ece3e7c1db8f7525161b4c2d284ab048a0dec88090d721c20d8c31a888922ea245401d87531fd225b439d819d12ce1f32119c5cb01521a9c3e38ead0eee10e42b085151021039602481d70ece0314072823304ae0ab63fd863884af3ae42db870f0b96177c2f488eb228a095c2bf86c71635095e3fd80ee846703942db81d70466133433a83c3125d08ce07280491d72075c3b380c50e1e08cc2bf85cb0b6e17a447488eb11e6447c8a2882503a624446108833048d08ce02487fb01ca177c077c50d21590396024876706f60edc1ee85a5262e3dd417482b3020e04240f98a2b064a010c9d740c586f6176c0c290250f7a057499183248093075c4db80c501ca1c3c3d585cb009203bc2db89cd04ae179c186823284af075c4db80c501ca1eac07789cd04ad03be1bb83dd260e1dcc194876112721b640ad8399061d01261db92930b4a1b7c267875f032a13ec39b8e8508964b5402440e586ee0f742ed818501de40943de815d013e4eba062c1d701ca0ab42668675078626ac062430d89d64af463c42ad81ca075c36d870f0b960ab44e685b702c21dcc2f4854911d623cc4fa9145104a21ec6e493be855b1b6c0eb82578e1e26dc2c78257260e1cd4856425791d64514474911f0b6e19844888d59044a3182123c4111b4108ce474911f167e244457b41d39ac6448c6a940e583ae1b6c38785cb136e0edc2ef92930b8e16b436f874f139a074c27182470b664e8c28a823311d6102c8a284db09ae02fca08849d094a039401f840b09c61c3c2e58927258611bc49b89c2848f204459842338b664e8c28a924083a7075c36d85df0b5a27344db86df076e4a4c3af85a5032a3a1402487ab0e1e0f744208233034a06bc18c89cf1e2e440c80d9035061a095c2af81d321f643ac82f82ac846708cc0d181a926060c444e79103203640d42af8247246643aa4e7c4fb08960ce24e6c70f0bbe390c9ca857f078616dc59b8859192d08ce1198737181921064e68e43272a16dc1128bee8db726dc0eb86db0b6e2104266867507860314497c4eb10b231e2420c84101d6246e1f78f4e861b0edc1ee81b3061a0c641cf82c70c3921264248afc8323064485748418b6e40941ee80ef0212041c51580f1030a176c1db81d70bbe138c285891b0d5a06c4497899d16221ddc4208af728622cfa420c3b7133a0d542718840933b1cd43eb48418b6e061458887771b563b8c42086d71c1924be1aa84e3076e075c1ee81b3061a0c641cf82c71d2a16dc558899d125e17a24cec8eb11e6451441292bf07da2f9a36dc41d07ba03bc0c289b7076e075c0d992930b4a1b7c3af81951d0a00544ce830d06320e7c16386db0e7219ac42a46db89c613ec4568e95139a1b6c11d939d141e2fba4e6c9c90b1d08ce39c866f04652726475914517de4afc558499d936e16941db92930ebe06541ee80ef0212041c51581851392498c4ce82d2939326dc1db92930ebe16940ca8e85002a0f740778109020e28ac0c281b10af24c0c1cc917a93874fbc57d49b783ae26ce2ef880680ff06a403f8a2a933b0e6498181b09337200c4774995953a4ac45b2499389de17a24c4c5e911d64514a03497190be451434b496d8d2e314a4b4c34b25b1259e115801480ff08dc03f47858516040425280d901791c4627e880e8a43172c4eb42798cf215e204dc27904f608a4204809b04f2001c5128a1104561e1426285210e2124961ef87e10f3224922d2c6090c16169206bc5c3285e167c26b851901ad25866ea84ef1c31056e0ad81f288c7118c87a49338b3a4a1a492c4c51d25081e1ee81b3020e04241658a108137026c103476b924a2e74557475b8ed61d6c3d9893292bb082410e4953a0421e6a496cec9125a0e64988492d925a3b224a6c3dd03660e644fb8944899f0edc36f92930b8e1dc43af81951d0a1ce434884ce8d2f0eb42db81bc82c71a5c34f8014809b058c0268326928b0e64175821d05a50c8e1ee81b30f0a022c191493fa786398a49bc4f114ca24fc6394933843a398a167c2cf22c23a1a497c5cd1835) (ReplayFast.packedGroup 6 0x161413b82ad04c6076c6db8d91059e367450d914511d612c42f442cfa4261d9c1db85a51eea1b4c4b982cb8d361f1a156c5cf25761ffc1ea4277813e095c13085850afe0dec2e789830d5e09dc0ed8da51b2e09e69098767076e16947ba86d3002a25cc47c42778ffe2bfa130c37b075a16dc2e792bd0bce23ac8a2941b280e033c0a4814d13ce1004175826084c71ffc58142618b9e179c474912511d60af413081db04c61f241e789bb041d098e2e785e711d6451447491250ece0dec1db82471ab616947ba83c719221b4c1518dbb002a25cc0b383da84c31ffc583894b041d095e1d685b7013e095c6e08e4703b60f4c0098b3b06ce4ac49858d8284af173c3578b2b03b636aa04fc2f5013e095c1e085b70b9e4b6477f889b113a44948a2910f0392506c09d805f019e030c44a4257813e1fac12ac2bd0c2e0f042db85cf25b23bfc44d889d02a205348929145221e0724a0d8a530d1907961d68f40813f1fac2e7809f04aa4aec27a81e484ab09540ed8db284ab1fc4580409f8b9e027c95d84f50fd607963f88dc0813f1fac12a81db0b6e173c04f85e71b824e544c183051b3d027e475914511d2449412a81db04ae4efc6dc81e5013d095e2db88eb228a501c0a6941b019e286c474912504aa076c2e782bd11760c146a78a05078e25dc0e342558fd61fc45824243921e31aa120c5cd046f0f0c00f410d86960faa009c013021a0584983877324864ea2086c10d1655083e984868d1331043608685cf041e200c646831d257508ce2e792bf2576214427a91251c7e32446c1418983123272107c10d0c2e36aa0e9c617272904360e98013010200ec9e78b630b6e043406492bf1756215c401883f03f2049a0e9c1d30b9e4af464641d3807616dc37e880303a607e43f3415d85ce0da40ae41d380762d8a0e1c03b16b506462bf8e12831315fc64b415d839e4c0a021c3e3008504361f18b63021a283c9cd88bb17c904365d58b6314ee2a6a04fcc911ab1004e0098375008501e60b7857280db2484120866f0931004e2ef803b00263f540e7819d040e083c0c8806d00f241d435882af0d5618343b8863d0f522c44a024079924201e411b85790182498c9a1859b05d63a7a036c5df0076004c7ea81cf033a05740b08207041e064407494150bbe07840e9806d12a63032009c5df007607840d8803b0bbe3f5410782070466004c0c48191013e4bfc0e18fdd021908ce1e982e7247a3abc7fb836525521d7c83a8409096d083e01d8191040e16dc3b589c90ca5081e01d81ef8bbe25fa0e9ce43279e47cc6b8410d87a64e3408692ed042a0a2c78a901504a901e649082790481004e00992ed07260ba403c41cf85ce48f40248a2a832300ec0adc5df0fe20782036c5df124201b4358922b0c8239e424a83390afe138c33e8b3680db01b4744825480f3004c0cd92ed00d601e490e409fa0ea095403689211d1102563a68d6880db177c287823d0322421a026c5cf045d01260db87ba8087177c0f0803b83aa0f7401d804306f61e443ad8049020e04245158325114a01344f987c70f1a1f8413082d2809b010c1bd803b04ae01263ad879106f60f7421f8181033a0c944528ec923b60b5c168870904c607bc3e340438076013403681af03ae177c807810714560edc3f681d3008602a404f823d0a1e0254024870f215a160c1564043876e041c03683dd059e4c0c512894500861dc4192404d8076056c73f803b02b60f740d98107021228ac0268185060a025407581cf1cc6304c8de870b0e120b2c28e80151cca2f720e7c095083a0c140848107145608cc1bb87990f3e083c02982070c4e10bc9db859d039d081e3cf8427124901360848107145600ec11981d702b60ddc16787ed076e0f740d985df0e1e21b42e5804d1cc60b2c1038e65073e25142d280eb0a1a18e402982430c3a19042168c0b27720b7a026c1d70076056c084886d04660ddc16787ed076e39e4344894d04ee41443b9804d03e509de38785df04ee08f428782f70b064ee217bc2ad21590b7e6058aa7257a2fa213bc70f092e27d474a89c92746307a0adc3b70466056c12b843f02f606040ce82df04ee398c385870901160c8c19282eb12b909de21f819d076e39e497d830b05ee3e7c13b808a85ef06040bd83dd03660bdc13a828b13810c2e1db85dd07ba47ec669832285bf10fc1db83dd125a1dc43af821d127d083e1ee81b3062a0c2c1078984855b15fc6f04257820e042451593ae84670b9c0c18369247a10fc9d781071455074e17391ca82b7061416f809481cb4ba40d840cd864a010c10a90210f621f1a062ce15141e321204ad02506b1012682882f7000e025496d403b876e00ec173818306d248f46ef91b5051608d45158322807701243b380e51f3e0edc01d80eb0ff6056c31c85df0076012407287fb0a1a03343b38f9f03ae0314387837b0466074c2c1857f161908ce0eb803b019a01243b380c50e1e172c2db85e911d6451442480eb0bbe14347b4801f0ff20f0c36b41d381521a9c8b287c70f6210da066c03b00920ab401d80eb00921d9c0728f9f03ae031438783b7019a15fc0e9815ba0a21ca40b08e9702b61ef4a0483990e7d074e2e585b70bd223a4475911f228a074c4888247224637ea066c03b01d603940248767018a0dec2ef87fb0a1a08cc0668eb08467)) (q (ReplayFast.packedGroup 6 0x10c3f6808b06d20b9c1e8809a808700ec2db82f5002601442a7818d00864f3c44388e911d6447c8a2883b0fda265204ac5b703a64e62021c2f5002608fc02885b70a9e177c0218b3707960a8c0b78aee808716dc0c89398807716dc17a801300a2172c2a7818d047e00ec9e7821b110e23ac4799145104a265402192bd07e61fc4548403b85ea004c0c685df03c2025417a8013047e00ec1b482e700a20f443f8809b875a153c2ef809b1c860b0c59b409b8b6e221c9cc88e920b62cfa04ac2f5002608fc2db80510117153c0c49399158100ee17a801300a2172c2a7818d047e00ec9e78043257a2a52021c2f5002606345ad403b8b6e153c1e5803b008608cc57b40438b6e153c2ef816f054608cc59b403b8796153c0c49399054605bc55b40138116004c01d85df1d720dec0b08f29083a02544f3819904524f32009c04301be0f8c009808b0076177c794841d16c62e641de8105013623bc9cd8949177d041606f808b1e5210749838773076e171402183e302c2177c13c82a68087010c06fc0130076037c0ed8ba081bf098c009803b01d2172c5b1820703f24aec06f40138116004c0828eb903320a2c607820906f6058401d841d05190ab623a85e884530dec0b0876d114a040c114927b05a20e4c74b428da60e279c1c982e9251e0aca082c2ad020a0e9c1e08013051a076c04581610bbe1dcc98388ef1d7615241aa860712dd066605192da820b022c79482ad00260a340ed85cf0116098c63785b703b605842ef85c5076e1dcc98388ef0fda267439387310f561d8408281990bd2179c26580a50932126c2a38921088e218428d8a3b05a9066647488eb223e451450d81991b350ab60458013051a098c04dc28b01460ddc1db93070fda24e439387310db21eac1c985d301350a360458f2904c60a34045801303b605842ef85c5076e1dcc98382a7900e0f7c2a4854713ea191c2d185ab0a324eb4193821d0fd24bec4fb86ed0f2a1e1446f810314490a660e481c700be04ec0aa8845101227a40b78a12851b022c00985df04f10a2e1bb82e7044e46b491e9385000e0404145875084f30ddc0ed81610ee64c1c49c832910f62294403839305d60ba4104821d061e174c3d34263883a022a12bc9831b2d08ee31c8c33047908ae0b393491e49070e2f48ca709ea2b02009c03b0bbe02544bf8012812b1ffc0f040138116173c01d85df047623d40e1801301160ddc3b9887b02c2229449c839305d6082420e80e91e524c1c2e788e9224a324404a86d3002a08ac9a3825704c336143578af8812b022c20e80e911d2449464888eb228a004c1bb877302c2229449c83931e52025412bc7f11aa1025648380948387004c045841d01d2173c0e188e90477255411d913f047908ee31c89548387022c1bb893907261dcc0b088a5083a3ca4892824319221fc44838c6282bb356c097c3c723e605bc51c8db4813f31b46298c650f8631aa045c09f038604bc3f5812f0ff604bc131808b013e05740fd8c8703ff15fc8f98c5a83f732642bf8c9e819b0f041bd85cf0bbe23a44759125228a071c8888167029206c40f080a30199064e634857f18d5057609782630116173c04f87ff18ce0a640ae8c59074e0f0415e826082bb0dec64c8ca90b0a09e44af8c82825f027c646408b8b9e00ec2db85e711e6209404587eb04c604bc1d3810c825f022c04f87ff18cd022e2e785b701160f040ff408b813e173c2db85e711d204bc6378cab03b60dd41e9808b002504be3f88c67013f04bc04f87fb00762f2a097c03b013e16dc1d6812f0fd6098c0ae834b032607ec11d82770542095c5dc857f177509de5e8857f17b1095e1db87671eea1b4c2d2941504c60d2c1bd89691dfe226c0a4911f13ce0bac00a80690f8e1ddc94b8bcc84770d2c1bd823b04ae25445de425785422eda11dc2cf04f22ec20fdc58517a21b34277880a83cb286c150914517c623ac47041938076098c3f5834b0b110576097809f00761ffc5d0412f8076027c5e540df9756076c54d409f813e1fec06f819307820eb404f87ed1c6e04bc6bb82e706d20f5c82d91d6825f027c0c980df0fda07ec71b40df813e1fec0c983c1075a027c15e80df03ca15fc0fd812f14e6183a097c61704760eb41db8d7106d2062c09781cf02ba06c211dc01306ce2bda0fdc7d9075a00ec15e832b03d2226c08641e58f92185c1e083ad0b6e173c2f388eb13760a9a06fc617078207943f68e4304762cfc81280df12a238320c9c09f0ff6027c4018daa81bf141436f890d0f0a040c06f800682d3447c4a087c900be0cd40b4877b050203fc41b889308a623dc2cc841503f6149c31d409f813e0af417a819304aa1d9c15e825684c70dec1db81cf080109868eb81e98b6e185c1e086c903d20cd212bc6170b6e0f041d285cf25b2007c77f889b113a05440a6852f224a451488781c928361a3475189ba8327027c15e82f50326095630b85b70782173c96c8eff113622748929145221e0724a0d805f0276033c061815501fe20d4422419384aa027a045d11f224a241c1c4828b051a08ac114808b1456229204fc09f04ae064c13087ff1b6109862e786af04c21ffc5804193875a16dc1318db11c6a076c1e98b2f00264ac41b38851032635d2131c5cf0d5e2c8c130c1db1b45095e2db809f0b9e095c1bd82610afe) (q (ReplayFast.packedGroup 6 0x45140fa8c3f0eca066ca1141f589ea27c20e9c1d50fc64aec64741c3813607542e581d7165a2bfc2db83c31dfe502c0a487650475066e0a488a88333170c008800f02be10ac1a481b10b5200fc050813109b1065e5778d6f0d5e31620c9c1d503ae172c0c9819703321f8c04a83d4833316dc95d85e911e620945018c66832f064c2db85cb032e17a43f1809515fd065e47488f3223e20944888a03160d064e2db8013013e0f243bf878710ee2b7a0c4c583162905868569087214242dc7ed858305fa2212088c5831bcd03163b280a50ad2107c27e896b0dca1cf204dc0c501361fac70940c58136075c429809b074e03140c687eb10464c8206fcad507e62b02062c0c5030a075404d88270fd6037c0b08c8d2642451444e8a030b6629dc1aa81111ae105862d9801302c217ec6228859077a34220b0c0f1002621dc9f881578026311206fc18502ae4c848a2889d14060fb41aa811115ed03160ea80c5100a172c9d188eb228a4c840b040c5818a16cc04d81d500260f8c38785cb0afe4e8c475914526420e9c95e8c4f031a004c3c887f3187a31341de85e2818b07540098b25274623ac8a280c503ae2c4a062c1d5164a4e8c4759145018a4c840c640c583aa2c949d188f3104a23ac8a2809b00264c8455a8c7d15b21e44572409b818a026c0eb8da2818b026c062809b03aa2c8a04dc1d50b66026c06f85cd03124c848a288eb0bd2075c4358afe83231fec6d541898026220a0b0c1d700261c3c56d87e5187d037e0eb8dac8137026c0c6815301be0f0c77f40df831a4c848a2889d074e290c676409b83aa037c0b083e30026026c04f9145113a23ac9d1870f0cca306c0cb8e2881bf037c0b0c3c313960f0c2d9801302ae2164622415780262b7a082c3c30975037e009809b228a227404f8a031ae5027e0098d3481374c8457388ff18a1025648891191405022e1b9878b25560d3c1a68091046a0e3474280150ec6461a042c9111b49010e91b8085092d00ee0b7857a802716dc00987eb0075004e01d87fb05ea004c028809b0afe010c04a808b00760dec2e5854f031a08fc04f8c0f260e24e40fa86c305ba115c5d688971751027e5d185fd04ed026e17a8043012a022c01d801300a2172c0c6823f0bce23cc41283f3175a04fc3fd8ba8812b00ec3f5808b05ea004c0c68b6505ea004c11f809b011600ec02885cb031a076c5ab83a71322025204dc2f5002606342ef81e101160bd4009818d151200ec04d87f716c9026e04582f50076004c0c6823f14a202563fd8b60811716dc01d87fb05ea004c028823f0076010c04a809b0afe1fac0458f2908020524a038851228a447c44e83f30bdd022e04a83ad05ea004c028823f0076010c04d857f04fe022c1e585cb013e303c75c9307033207d43618167038e217c43c829c813f027c1f9889b224a32446b540cd9bee2bcc6fd409f825e354a04dc3cb0b960a8c2f3816f11d623cc8a2882507e6501c0a484011aa1025601d87fb05ea004c02880950afe010c01d85cb0a9e08fc04d8f290fd6064c64a85a103f5026e17a801300a202542c1803b013e1fac04d913f18aa47cc63b409f85ea004c02880430076153c04f87eb012a022c021803b0ece0bd41bd801300a2172c2a7818d019a17a4271809b1d7224e40cc8eb101460ba40cd86a700f6126204dc54f03fe07ea04ac03b0ff60bd400980510b96179c475914511d208fc1e582a302de022c021803b0ece0edc1bd80950fd6026c173840126224c5c0a48157045a4444638409b98be04fc631409585ea004c02885cb0bce23ac8a288e9224a08fc1e582a302de010c01d80950fd610040a4911118da04fc12340958a9e315c62f8a230485022e17a801311a6010e3ff803b8b6e00ec3b9804305ea058400980510b96063411f80950116160c2a48bb3083e16545df8bab1306200c5f0408b812a0bd4021801300a2172c0c6823f0bce23cc412808b07e62eaa04ac2f50086004c0c68b6281170bd4009818d008600ec79480510b96179c474911f107623ac8a287f103b62652021c2f5002608fc1e5803b00a21dcc9838f290d86022c2db80430b06025404d83f308ae226c0fa912510f632441aa8d61129244fc6b3409b9e52153c4068d59227e244c648409585ea004c02885b70086160c01d808b1e5231bc6308c7523e644fc6558c810fda288c653404385ea00ec0458f29002608fc1e5852500a2172c2a792e70bce0a8c07c88e911d623cc0b79125228a209402183f312da506c0678298808700ec79480428117076c17a837500761fc44018f290ee6004c11f83cb02c201442e5808b0b063aec11581c710be44948a288e90b6e00ec40182f5002601442e581c30bd20fdc95f913f1629022e2db83cb0b96153c9cc82a3123e05bc09f826118c100ee17a801300a2153c0c6808b279e221c4798825007608fc04d83f3012a2e8204dc2f5002601442e5818d047e076c3408b5681170bd400980510322022a04ac1db0075022e17a808b00260144443803b047e076c479882507e636aa045c2f50076004c028823f0796076c2a781890b96007c633404385ea004c028823f079616dc151816f18b100ee17a801300a2172c2a7818d00764f3c5b192bd153500ee01d87ed05ea004c028854f047e010c04a89cd103e2c12021c2f5002608fc02885b70076) (ReplayFast.packedGroup 6 0x272a005c05f09ee231c41a884b0015074e0098c450026074c0fdc7eb1a65074e1d385cf0026074c69d8d37132209520e9c11700261e3c0e941f9802634c20e9c3a70b6e0f042e7812d1136227477f9125228a05340a8910f039206fc4ee868c838700d40c9cbc9176e0a845ad4189806a05820c2c3bf16d9060601a816103021fac5e5418197864c848a28b5b02fb227496c83c3179905ee01a8b6d17860efc4e5416180262dfa091d321187d041e50d86971b32054c68740df970a2d541508b7c816f0e8c7ab40b3817e27ba02ac37327260f5c0be8006806b00d402a81d501661fb431c40b38fda03ac2ef850d0fd6246a04fc4b51b2d026e253801c806b075c04d812301be01543f587ed063a00d404d80550fda1fac0ea88050026027c059841f016e10fc9b8926f236e041c2ff905322d20bec25181f0820f1fac1f081b303a61f3c0c440b7883e25d43f585c307c217740d98183030205ec97d8e79014e16a40d183f123f6125a059c5df0a1e42b42c18dda813f015401a897507c2177404d809f087e041c084810b03261dbc3ae821d1d0a00748fd80b3083e4bdc24b851b0d5902ce02a85dd0136027c21f8109020e042c0c9876f0eba0874742801d0f961fb40ea85df0a1e02cc21581f31cae0e648b540b3916a463204fc03500aa17740d9809b0b861fac0c18e7925f606040bd80a70b520fc433c8519043a073416a4035813601543f681d5006a138c0c2823c806b177c009809b03aa015473187ed100a0f840d9809f2452058421f81c326e249bc05b841f236e02cc1c682f3130200d40fc916903561294294834e806b1f2c01a8c3303560d3a059c0b3073e0626a1787d320a505862ef88050fda398c91483e10a4a06cc48581a5033a06240598c330a92143c10c8161206902ce3e787cb0165027e04d809f00a907e6829918c83a74bec9c18e688327170c2a385490a3610ac3de418983063e32059c39f052202cc9b640df80aa0f842ee81d50136177c3f587ed01be138c11e841f030a25d43838495201e028405491b724021b9426d4185883e027c0c2843f24de46dc40784db0f96167a0c2c18103464b0a04fce630bba027c0ce815f02b21ef206fc09b00aa1fac0ea85b7100a172c0098185031217a4479882501be10fc2ee8109020e042c0c98593057e1e843de839d003a27aa0c9c5cb0b6e17a4479882515fe2b7c5018aee831301540ea8805030a25d404d87eb0b6e172c0c192fb1cf206242f488f3104a037a0c4c17b0302059c3bb87eb0b6e172c2e183e10bba06cc2f488e911a207340d180a70a2616a42b183f1031247ec58b8274830b01543f581d50b6e172c2f488f3104a06140c980df81be2bfa0e1cc030a1e065e85090b70abe402a0c9c0551cc610fc04d8109020e042c04f418580aa398c04d87eb03aa16dc2e58183033a027c58280130fa21b4440540a78b8616bc2528348813f1c2c384839b003a0e342a491430852087202ac1d70136027c0ea870f0a2e06142ed81c30026177c2e28055014e1fec3b289a10a1a18e42a1815f02b208641ac9035031a42d412f82ff210d015604d85c5013e075438785170bb606142ba91d90cee1ddc0e180550b9a004c2db819703a649f47c2819307764d0c33a87dd0a8e1f44365893083a7176c0c291d90366145c2ba85c5241219dc3138077017212a4085861b0d661ea42c98006832f16dc28b85cd25ae1fec31c9431032d070e0eb809b03aa027c091870e8327061493e83bb0f0d048e28b85db030a15d48ec867703663104251801d243250bc313833d24fa0e2c7ba405583ae075402a809f0e1e026c26681930386048c053c5db030a476428b85750366171490480a71f0a164c31380770172096a053c5db030a47640d985170aea1714904867701d6029c3d485470a86183430d815f08660d4c254847f017239220e1c6f903f5048e0ea8055099a03ac0c985df0ff614340648f4e80ab075c04d81d5013e1c3c28b80551f0a189c18f921880ab026c04f81d50e1e176c0c291d90a2e15d402a85c3032606cc0539219285e48243139261098612f47244055900a170c0d985db030a145c2ba91d900aa128c904409f8246027c0e181d309d631e20e1c09f024607e40e184eb141e075c6cb41ff8ff62caa0fcc09f03aa048c266409f83f2048c04f85cb03aa004c0fd87fb189e2b043b48c8083f716dc0098ac3190631440ccc7470bd1048e04f81d50136070c0cc81fb09e21fec36f812318e907ee0eb85b70332004c0fd8c4f075632ac9ff8c6e83f71fec04f419983ae070c04f81d5013607e427881fb141e1fec0cc8d9283f7027c0e181f909e2075404d87fb0dbe048c6f441f98e42070a0e9c1d51575070e04f87fb03aa2caa0ccc6df0245064e0ea8b2c813f064c0ea86390b96075c0cc85b7257617a44759145013e070c89181f518fd070e0098c650ed230fa04fc09f033727646f9419983ae064c0ea86390b9616dc2f488eb228a21241d393ef27fe1b5c590419383ae07540c98b2b0332066c6d48a0f194d066e2e586af03ea319a0cccb2b0b961f8c95d8caa832707542e5819303ae065c04d81830b26177c1b981990386074c0cd818d03f236a42db8a0f038a25ea0fcc5b70d5e29440fa8c2c83371ef42d1819b1b5216dc50783c3038a502a0cdc5b7002613d435785e911d6))))) (q (q (q (ReplayFast.packedGroup 6 0xcc0a58dad022344943e483cf03d6083a06cd11f224a1d944d085e51152146c003809301b235440428c911b7503661b98187036102de02f80af806a2e8202ac0550eca179202fc1111916002c02f80b7015e044400980d90fd6389206cc0d919d23a646f740d98b8604b40c7814d02aa107c27e80d9094a13620a6c12d0299063e67c8d3d018639020a6c14d031e34c20a6c54d1a0633946828b49029a3302096c58303863764096818f8186389a096c0c51a05044605780b7022204b2053c1b7014d06162778b08825b04b40b0c7eb191904b61d385cf186226446474111801602dc2db812d16122274271914527de02fc08881608303173c66b89911be505864518404822316dc096889d228a4fbc05f83c11dfe2c2427784e3074e05840a493250b9e04443f58dda822326446ee40af816e002c0c080af191604440fc8185031e1fac6b78ec31c7d063e1d383c10b9e0d5c2b9894902ce37fc4c38e08830b07e415e818507820d5c0a689491c15044600981111d9e06166b781850bd62c220c2c3c106e61c92088c3c112a2349a057c181016e017c00581f9015e1fac0c78111014a107c27e896b092a126c961923300f6061471f8ecf1b0506163f58a1905b626043554111822238fa057c1d30f0a02bc06281551c7d02be0e981f91c4a16dc3c282bd07821d942f28e27029a061405789a0830b25840c28d7a83a7177c0e981e5818a201a0e9c5831bb1070e2c18d47018a347a0c0c0b7001614940c081c3074e0f042e7859112be31e20e1c5b7057a0f042e7811704aa0a840968eff113622740a7814b224a451488781c927de28b43464181816e017c0c0800a830b01543bb8ee283030af43c281810fd60af40b08c8c830305840098181191e3114643814d02aa31645a48c8c8303160c64680c518e505862db83c10b9e149408b8255025a2c2477f889b113a138c2778149029e052c8929145221e07249f780bf0d1a4c9450f4155814a107c27e92f9092a111408540b780be002c01a80b702aa2d8426f89511dfe2ef40a480d381a62f644d08be082ab070c083c035020e2f2a091c3a7045e2db44c88bcc820f1fac11785b70fd6031428884e7281502de02f800b006a004c05b8b850326034c5ec85b7031e2f8c5f080c513422d240a48e5d172d034e2c18180816f070c0058035016e034c06fc7eb006a2f2a069c3c3024502de1d385b71dfe05245e580c513421484273880a80bf02dc00585b700be00d400980df01a62d845de81e51436451444e88eb1406221c5cb8ec317b1034e01a80d316b213a42c788eb228a09043a487eb16c5034e1508035176d02de00580b7006a2f24069800b0b6e00d41208161074605544798107104a290c5a94155806a179c2c784e7030a148435e8efe820f00d4479882507e6238c3f58b7481a7002c06980b78b6e017e29285cf0bce23cc41288eb228a0f041518385025a02dc02f8013134644449f7803302760554056840c81a7002c0698035020e06065d880c517c1041e01a810709ce03145e54123806a2f32083c5b70b1e034c0c4810711e620944759145006a199411281230fd644449f78bb3029205a605f8956824725a45a88bb506e22f92069c035055616dc0698107806a2d6a069c58f11e620944758879228a00d41d292d927fe0fb41c383bd06aa0624332911105fa4c5436180d30fd62e641648b4e81a704345a88be50ea20e3c2b8400b80160644069800b1b4636a40098d112642214488f8dab199229ac082c7eb1b59034e0058035020a034c5d18db118d21cac6cc40d38b6e004c0838857228a231447580d30b9e0ab2069cb5717522e7c06984b8820f041c0914105801604146d14151a24a447c4599308820b045c00585b702a200d42c28ba102d204146c541698b9e15fc15e80131a2e31b46e083a92642214489287eb1b860f3c4cc82092611041627e85cf0afe1e1425582bd022e004c082893110be23ac2f48d111412319c6d28dab07524c84428885b0fd636b44cc9309254225040b386ef0de61bc438e871b0eee15e47428169088635441eb8a1906e61e2c02a8211002a1a6c21087630dca19420a8c00b1b46002c2db8013006a2e842e785e711d604168a28292801706040e9800b0436055a005c1050015030e0a887c9074e16dc1e085cf07e64ce444d8eff037e449488f81eb029e052c061910f03921f742ad80fb142a48520a8c3e7029b0e9c50181e911350416103808f8ff6384a005c3c10026053400589511a49002e0098f450b0a15fc0a8810500163a644ed8610801716dc2e785e90e2e153400580d302ea23ec684400b89c60e9c2db81171a3a002c0528851011d05461e080130fda2544695414d802634b425583a70e2e0f042e781171e8a16142bf821d07e609fc44d8b091dfe13dc892887d029a054446488c7221e0724425890900be03e490a8453066a079c30286030df60b1210ecf450afe161425585b70e2e0f042e781170fda087408285e9155a002e1d3912503d2002a10ec0130ff6352a03cc35700f1082688f805f0f921f7c3ee865d043a2244104833505c6213a10ec28105060882005c3c10b9e443c00581c884131f2419a889105c205da0e9c18103a6082410dc207190908260c081d3040e384410383a70b6e04b444e8b09228a138c27781bf017e228c6e942078782) (ReplayFast.packedGroup 6 0x173c0058e25144637c400f857f01ab24f4709406b8fda00a46d5811519d60f2c02885b7074e38a406a8f56805334cc67580291b5604541e5800d00162c242f58eff01c205240a989571c2500a63f68d33022a0eac675806b1b56173c0148e2880d738a46d5800d014a0454005809f0d0e0d5c1ae83550a0a0eac2db933927de444460c8d71017e052435287f510ea01ac421849903163cea0bcc475078a0df4664417583aa2e82006c00d1bb505ce1e383c11ab100360ed8dab022a00340c28e24801b1fb4006416989d21e1a0abc5cd0b6e253a081c5cd0b6e040a08ac1d5179500360ed800c80532644712400d9366376c0ed800b001a0a145a0800b001a075402685b7005223ac8a285b70bc202fc9f78daa8053055c2f4400d83b60034280800b01c21b8c0a68819094a128c0b98a5b0052075402685df07724a4c4cd801d20961a4405187f5108603c44cb864306aa34641d3851111fa2e1a006c1db00521534714800b03aa045c5e58df11b56294c699800d02f23062014c00b05ea05a41d880e10a021fd40ea86e3029a2064252811500ee00a44cb84a30b52013405181db1fe60eac2db83b916824a4c2a082d9003a1a440d8857510860d543778e2914da44c4406928082d3075400586e103b637c400583b9009a0eac2db84e50bd223a447588f3228a20940df81bd017e0adc13e8dab0a220fa417c88910f9238a2013c231004d0586370863682bb0e8c7da40a7814e0d220abc4e51be105561b481ce829f12ac397414d8a021e0204fc3c1013d037606e83fa8297153c0f14147836a26ba0a2c1b319a9014617a8050822305143a5410785ea08fa005c11100163232057c4eb257100d601a800b02ae041c55d85cf2642451447580ae825b13d495c400b801604447128147025a00d601a81111795051e08381111655002e401800a825b173c3574123931a4e8a088c7ff0015041e0ed800a8207241c11140df97ca20ec5ed403b9c0237e4706803b1acd0366274840712bd035e0ae8dba81ab05448eb40d3924248e2067c57f1c6503162bf8df8815f07147748c8480ab04446d4400b80aa0644005409f879e0f2c668400b8b6e015401a8403001611d42f488eb228a027a02fc54d2642332a005c05510a6015400580f1102601546d4805f0b6e015400580f100263444057811118ce36b44cc885f12e245140a48153283605a46d140af80be015401a84030b6e002c07880130bbe326c2f483cf079623a44758cd1228a0404081812102160364403405f815e015601a85df03c20e9c00580f11d6e031401a8193018a002c02a8189019e0e9c2db803502f6017c3f580d5113a22848a288992222179c0a4810701a5035628f83ea819f00d40918bc881872e145c48a6b0a99015601a8b5b0202037c01a8bcb006a08bc0098b7f0b6e015444e88a1228a226488893ef264217a40a480bf17922f0c4ab84e680ab199496c817d12d20f0c8a28b512642028c5ea92df0f72015205bc4eb033100ce75589d8801700d42ef81e1001602dc6d5400b8016033c01980c301aa3a640b040d58fd633aa061c7eb1be100ce067800b00661fec01a8bcb018609cc67540c3874e16dc06a8cd71be631e40618f5681ab004c69140cf80661fb401980cf001614140528137017e00d43fd8bcb078203541d185b712de4fbc1aa835710a2035c6468e2902ea35c206bce0d2546359a06ac0131a65033e019800b018a1fec0098c8d0782033c6e789491a4205d46f440cf8b6e173c6f88a1b09ca4ae2062c0350425002e01987ed0015017e2cb85211d86017a005c033001603142db87fb19d614c471480131a66030c64640c5806a2f2c05bc7fb0065017e5ad8b6d10722e42005c0330a02002c3c280b7018a16dc2e785010f0a017c8a288eb0bce0e9c4289125221e447c1e082bd0e2e045c3fd80cf0b9e44940e480131a6638a41048c8c819f26e42ad94031bd102de3c28501006a004c02f8851228a447c44e88eb016e0316052841f02aa12544b5923301ae0b54381801c816f2f2c05b8b7f178a280c5a48b90816f26e45da8b7b28063b74488835d0eee2e346858b4480bf16dc88893ef029202fc3fa8137012602640d180070b26146c0a3839307323b22019c05f1b5200cc05b805f025900ce02f8da900be319c01980b700be002c42985df03ca0eb42db85cf022217a447591450d2e06fc0a480bf018a36944d08daa818b173c08885e911d2153c0a6814b101900ce25580c5016e017c08b8033019e36a2019c5cf0b6e179c4759145002626a461f8c2d13de508c1e5803325ce0a8c07c80d4819f017c4298117016e033c02f8dac819f173c2db85e7027e033a0a5c76502960dcc06c85492812146405e842907320e541478133002a51343e340c580be36a405b805f018a04b663385cf04ad031602f8c67025a02dc02f800b10a6177c40382bd0b9e045c0628765030e053c2c18d8a830f170c2db912d022205244c4414f8b6e173c6dd8d8f019e264a0a6c5831b2a47cc6a6412d825a017c429411189de362a067c8e9224a4c2447591450b6e0eb434b941b019e0442096c05f025a02da088c13b0221052e3b288a8825b16dc2e785e711d6451447482bd022e004c688812d075627bca11814f02960444638412d802616dc68885cf0bce23ac8a288e9057a045c1d686972836)) (q (ReplayFast.packedGroup 6 0x326c3c383c511d21de43be86f1224a0544984816d02d615745fd849f01fe20dc22988f70d8a104c06880d8819f018c06787ff0091033e2e78001019e2c8456e8a011639033e00583b9014a2c942e785b5010a043c8f98ae307460a548978f57165e29bc0a885710eca226c36a815d15ea1b9c09989bd155d02160008ae701b63502031c001167e2cec0878b1e809300045838b0315fa043c56440018092033c3f8810900260ed4000800501ae14cc0c6404981aa039c084801307be3e2c02487f10002172414283b50fd6018c0d9812f1cfa021409088eb11e6451441281291b5220cc613412995ea355c8918d6481ab04a4073810900260f7c7c580490fe200042e485cb0fd604bc06a8084825f0a1437587010419035631c80d50c5e23ac8a291231acd03562db8af7077a502a031c10900261fac09480e70fe200042e4806327460354042406380261fc400080630fd60f7c7c58049025d018e14283b507be08048a08121161e4bcc0318e7c825f004c00085c911d223cc89288251ae232449ee41298fe2214a090c3b50402262c5058b0e810b16dc0424049876a0da4024815505ce3fdc91e820a8213033c0fd40e7801a033c0c6815a819f1fac006800b0fda38940ad80cf01ce04242db87ed0dd60ee48a48b2b063a17242e583a30bbe17a42f1833111d623cc1de9145104a0fb41ae942313de052405f936d0946007409088cd13163002090c98103e2398c1cd8cea82131fc46d540e7819e056c00587f1016e0e8c052870f0b6e17143f6808511d623cc8a2882514062cac52182f52246359c0738cde816f029438785cb0b6e2c1405b8d9e819f056c3f881150242002c2e385c922921fb43a781091c66033c29c41098b9204242e583a30b6e0bd42f184f5077e0ef42f488eb228a4c8467980e71aed04863f881150fe2029438781210fda172c71983f7019e01aa084cb31021234e2090c7f1014a1c3c2db8717010a23ac8a28d392642448c6fc41159b66002c99085c90213451440b4105a2463372073c28522d60ee41f081b3268a051c423810914161f5c25f931c81c30eac66340dd93b2353a06bc00d02b50296002800a81330eaca2781be81272c4c58040858b960fdc2f4407f8b92002a035c2532641017e337834e809b03dc675403b992235c2014c6e50da6188a013c57f0a7100360ed8001801600a41428b41001a017c052803b0b9e16dc000802708ea17a44759145009a002c014828507721fac035812101ba15bc1bd8d5101ae466c909902502ce1ebc0d88149037602fc324914d08da282c221807e80d700ec2e785b70002009c23a85e911d64514474911f009a002c0148fff1b463544990808501ce04d4688405f801a1fac0008dad0076173c2db8001004e11d42f488e9223e44940058029079e1e1c1c493091ffe1ddc19681671aa215e4042404d801a002c026805f01c201aa02fc027000211d400687eb1b5a003400583b90ae200a401d85cf0b6e17a4474911f224a01341428001079e1e1c0ab8fff26121ddc1c98d5102ce4cb404285790886282a026c00b00520a145a0803b0b9e16dc00084cb0bd223ac8a2800d001600a475882850b6e01340a494231a2101566d8857f1b6d00a60828099000200ec006800b00aa029427e80930b9e16dc00587eb0b8e45247158dad0e261efc3ab805f1cbe126400a85e7088600a202ac1050132000401d800d001605342e785b70fd636b402f80550bd1017e47488eb223e4514950837d00bd0416005800d26b60262071d1f31a9d0266000800d020a0034000803b0b6e1fec1e78178800300343f580008127054c0a640018016038c1428b4100020294006803b07821a1c1aa87fb07821c92000c0e30076002c14285cf001a16dc2ef83b90ff6142420293a10bd203c44758001228a4fbc88880bf0292453415881370146024c04c8ec91e7e49da071c0e300760454097812882a7029407086e30d420dac09b873900ee3cec2a7805103d904be00583c1074e00348a487c11dfe0fac0a48692825300ec07181151612138c1e083a7001a002c3759149205a1f048e79137013206c40b38e06822b04a42a78051001a0f041d38b09022a1fec1f5889d228a38449908d30825300343fd85b7074e2c2408a83c107d6228444c8e1127461d0a071c0e300750456274818081c700341e085cf0b6e002c1dc87fb0ae21bac07185e9080a029434383550e49038e005800d077215c4375876511d223ac4799125228a20948879111278a059c0a483550a9206c443a85d880d7029427e841f075e1c4426d896b0eb2191201dc175001600ec1428b41004e00341d381d50b6e1fac5db8bcd07064ffa026c3b90eca038c2a4403b80761fac006403b83aa2e840ea804d004e0e9c5b68bcd13222f22014c83d1b49009e3fd800d83b600ec013800b00520a145a0811502e6173c2db85eb0bd236ac08a88e9224a173c0e3816711d6451400680a50d0e44441aa91ee8077009c0058029050a2d0408a85b702520f5c00085eb01e2055c9d08dc4804f002c01482851682045400680a50b6e14142f087230f261fb403580bf241e05cc0a98bf1004e00ec6b88161025e36e20b0c68711f60d6c614415389361a949974027a04a009a035c2850a0a1c8c0448161040a1a940ca88428053076c6d5806b022a00a467583cb00a2) (ReplayFast.packedGroup 6 0x282c165866f0d2a277c7cd80cd268e1e6c5a340b38b9a08dc57f4099a292030c4c0875d032a00ca020c093008216dc00f80010016009c2e5888711d623cc8a2882513de02fc04c87ff22ce1bac59f89d91c19026600f85b713de02fc2f08001018600d45018d6922462be2020c01f07ae16dc049800b004e0ee4142888711d645144f780bf01320db48b381d70722192436a8041002a0c3c11a8a2f006e19a41a7938d03464b7c4e34099803e002c2db8027110e23ac8a289ef017e1784a1185cb0002030c01a80d113b2382c51983011c1a1d9485f409380fe16dc2e585e711d64514049801f00160ee414286eb0131024e2db80b30b9a179c47988250126035e1d192848127009c2db80b30b9a179c475914511d2447c48880d701261ffc00f800b050a16dc2e685e711d20f4c483911f1222075c54d8769171d024e06e809281af02cc06b85b7016617342f388eb228a23a400f836d03ae4a8c09281230ed22ee206bc5b70b9a179c47591450126048c06740d58002048c6bc40b38002009c05785b70b96179c47591450335029600087e2811f00045cf8b8b0636092203cc3c10b9600041d189fd00f23612035c001160e2a7406d8c43164100ce3708545050a4d8c98e401f803e009e005800d0b91007e01381d70066007c3fd8cea80670034047803300d6030c0054033803e00cc567408f803e0004676406b804e007c0c6812319c500ce2db803280c717341e189fc8067045c2e6801f004e063417785e911d6451407083c313fa041200fc0a500d600cc059811700161724013818d00c6228444c8e75006609242e683cd1136447c3ee87df113a45141d189910002023c06a85b7003e502c77f89ef0aa2138c0a480bf259e4c9424e86210dc6206206ac2a5148d023e08b85c92746023c70840b38b6e294429d406b81aa009c0c6803300d6003400585cd074626440ff80b280d700342db85cd00d617a431c87fb001a2caa06ac00d15fd033e3b48d98819b060c92f40c38002177c4c740b38b922cec091935b165d01ae1d183cd0b210146006800b0b92048c5804035800200340358b06806700cc013818d00160034028803526b6021201ac3a3077e17242e58005000216dc05789fd102a00d43fd8e4280a3009c0eb8050810b00047144051800236b2019c027031a0bd4000800d0b6e002c2e485cb00a20efc0198d4113fa13ac70687fb1c1500ce00685c90b9616dc0198084815f00040918b32814b075c01340518002003400585c90b96009c0c6805103ae01ae000800d27a236842db80af13dd01460eb8b06804f003401340498092185c0008dc48093000459f402783de009a019c0010ff62cfa013c049179201ac013803300a20124005935b050e2dd2035c001009200cc013800b26b62f92013c07f00660144024806b0026009c0008bcc80d70124028803300d6002c013d1490e9e02942a6802716dd029652885b3178501ae2e584f500022f545c4857f00d500ce01980b300fd00ce00080a5282a014402480cd178200cc4af88f3104a002c0008f2907f22e6c5a8883301862eb2066c287019a1532019c001171200cc5e040b38092000402889bf014a505448288e9223e23ac8a280b3020e29445ea857f178246ec1f280c38ffe2f92059c001018602cc57980cd8ed22daa059c001013f27645e040638746290a028c07f00920004a098a9915162a74579893511324e8c54b810f1526002c9ad8a9a8093173c04f8013020e014402480631a0217cc892886311d224d49d180b323e6033449e85cf0be634044318935224a23a49d180b323e603340098b0b1c65033600983b50002359406683211c1102ce00980011c1624f471a40638092027c031801316162cea031c05100022cf48f98af505ce0da44b181070796004c1da8b1d0b6a018c74b8b2f274615fc28a88eb266e219497382a311961de43be86f701f603e40b5840f0a6a14dc3a781490f05012604f810713fe041c0288013009202cc8f9810f1e5224f457640b38092014400980011e5224f457c8b2101b605bc7d0404985ea052c02881070b9e01248f9810f15e61bd449a91bf1132059c9d18b1b01662bc2024c10707960bd40a5805100022ccc2d9857f0546059c0b78af9009202ce00980010bbe2c2c8a489590ebe2204a248a068093000406d8107161201243ff8062813f0354674807f0166027c06a80cf095616dc27a83cf0f9215342e785e90f0e326c1e288e911d603d407986f1224a4c242ae88c1094245141d594231376206a04fc5b701aa00040598d05013e1ffc68340d58b6e02cc68080d501ee28a474d885f019e4e644ea84f101ae138c3e485cf001617242a888bd093a1bac7628dd881af340474d912511d2002c2e493a31c21035606a80011c4d00d60008e35006a15fc2e440d593fe02ce5678adf00fe03440678b290b6e173c57989350dea46fc49891450f9228f409f84e30aa622fc24e800b0b8e1bac05984dc81a3000459640cf819e034406a8cd70ed2153206ac54d0b9e000467080331a09027e2a685cf0002027c4fe8cd081a302946808863126a449447480f70be6173c00080d11d3628a46ff87770efe4e8c73a800b1aca38240668dcd06e61d942e28ff501d903462f9800113fe382a067c0a5164a173c00080cf15ae250c5698acd05de1f241e7895f0b6a))) (q (q (ReplayFast.packedGroup 6 0x2260ca84c505ad02160008c8880ff000470f40798002383a010c001004101ae0008dec80d3000469740638002388202ac00103ba0082028c41f1d8a1f2c2a140498fc20aa4311404183720a2402089b508de439a020c47b27e900d60008dd68067000459340278002369a00fc0010535004e0008d6c801b1154046400b8002388a002c1f71585000600f800500260ed4142800d001606cc1ee8e7d00022e4c410819505ae1b847bb4001806a01041e18027074e014401a8041009207d40028013003e0a14006800b006625e400085df12b235944d88128809301041d380350786009c0248051a2362442024c0050026007c142800d001600cc5774041808216dc01a80050026007c142800b0066009c2e589790002177c4ac86dd0bd223a488f89111aa101062db8035000a004c00f8285001a002c019802712f200042ef8b0315d225641e4877f02d22bf201ac03500820ef41d385b7000a009c2e5800d0026007c4bc80010bbe256402485e31c16053c3474049800a0004009801f12f2177c4ac803500820ef41d385b7004e172c00680db1015010601a85b7000a004c00f8285001a002c01980270b9625e400085df15f236144ac84f50d1e35a201ac5b7000a004c00f8285001a002c1ee8033004e172c4bc80010bbe2c1c6e1895909ea3e2c6d093d10bd223ac4769145107e48840a4803506f61d9c7c3837903e6049c04080e4806b0014009801f12f200044d94033876a377a005c005001a004c00f89790df9001600680351006015401a801f0016177c4e280350ff600cc0028041228a23ac1248d28808300d43fd8005008100d62db80350066012400f800b000a1ffc0eb87db134e2e1a024c0050ffe2b9201ac04900aa009c2e5800b0b6e00d400280c310fe17a402888ea80ab001456f4049804e172c00585b7006a00140008ae71a9204b40244051a28a002c00280c31a2207d48918d26809300045738d1b2246030c695403580661734002801f0b6e012401a8ae11a6e014427a86af188e20740eb8b8080a32b8468981f51a6d0126019801f00160a1402483d3020600140eb87ff170d012601985cd046e001468840419a5234648918ae4806b15fc0134033800234d4002c00d00661ffc0288041004e172c019801f0016200c00283b3000200d42db80490dd6459c0eb80bf13de214488f815101bd0126019802700160ecc00f88030b9600d414283d303ae0122028c0270b9600cc00f800b10060a1400283b307a600041b681470ffe075c01a80490dd635fc11385a70ea24d8c415892b272501261fb815715361da45df4035803e00047238b3f0b6e0eac27a85e911d645144f785f9017e46447064033801a00cc01a80410092002c013857f012a01443fd805526b6018c3b481f51ac9018e04a8aee80ab2bc40fa8d7480a3025400f8af70b6e1da430b80631ace2e643a28d8280930124020803500660eac2db85cd003e002c01380050ff601442e2876526b601540a281110a8e05240de86392571015602a876901c6023a02acae923e62a42028c0270afe354c028805507921dfc27a87868093010400f85df001600149ca80b7138a030a019c00d0b6e00d4020800b077200cc1b987fb009201a42e2935b0ae21d9471586d502663fd41658a6f12f501a63fd8041004e15fc70883c30b9a16c4591404980161fec1b980270b060ee402485c50ae21d9471586d502663fd43e382cb141601a46c84049803e002c3fd8373004e160c2bf81470b6e0f5c2e68b01019e36c46c685c7229213d43d985e9272623a44758151228a2e8ca1181830292022c0d880a1149100ce020802700160ee401a801f009201ac2e2809900f2151404480330ede065203cc3c30b6e17341fb940a80d715fc2db8de50ed2185c03180c517a61d1471940498016007c08a8099016d00d60068027008201fc2bf8035008215fc2e5807f075616dc00f800b00921fec04f8145022201ac2e287650a8e05240de80a5257101ae2e58001015e03546da8e35077a27f2024c5b700022f946c38dc5167e0ef41ab89fd1926391c3a28e0c806b172c2db81c10092002c3fd807926b600d430b806a80f3000405780791b6901fe03f80b30082172c2bf8583010a16dc00f800100160dcc1dc82850ff6027c0c180a50bd223ac8a289ef284602fc0a481b1017a171c04c86eb1c56378c15c80a10152085a05ec373030616dca118149036227bc05f801f0016051c14283ab000203442fc8dfb1ba21d9405086ad281207cc05e409f8ff6000454e8bd517c64d6c4829171013d02ce020801f000207042e7800b004e15fc02487fb0166185c599809900d502ce00f8001006a02646da4041801a0102049c01d1fe9010602080b30126007c1e9800b004e0a142db8887020623a4475911f228a24444f780bf22ce1bac066876903ae2e3a066c1d7151d024e04980410166007c0058027019a16dc443876911d223ac88f9145122227bc05f85e10186359403180dc819b009c2e685b70bce23a4479911f104a244406b8ae881330ee42e280988167007c02080930bbe002c01385b7110e23ac8a289ef017e178405991670dd618e407740b3803e002c2db8027110e23ac8a289ef017e1784a11814911d20a141dc83d70b8a00042ef80c301661da415d88070fae15241b98e2b0daa151c09985190f8e) (ReplayFast.packedGroup 6 0x1b600b867f00da027480f92390186024204ec0171dbe40dc09f806d0c9619fc0d2902f04f609648d290410cae02747be80c38c52065204ec0171dbe096481b813f004640cc23f90351202240c8d5882f02664bbc292811f086e012c79e406d802e3b7c81b813f0cfe40fc3158061206611fc03d81a5205e09ec12c8091203e3de40364091802e3b7c81b813f0cb606f47be4061802e008c76f4017813a01842419033091e40e432c8017012240da059c52d037501868188017013a40dc059903300c202460cc801702da0272033c57d1f05018604e8067206202cc2499033206e198c3339041203e01bc134886f143a06a40d1809107ae0d047e280610f6e14b492c8e12816702742449039206e06a405b8fc480ef02948af8178802f019c2a78061206a027481b80b3206612242418077207240c481e80e7016e19543418fc51e7a005c7f887071e5502ce7fe903680cf027481b8491090e123481c9033206202dc7e280b3206e02742489039091a40c424390330cb202dc7e2819f1fe202bc033816e816740dc2ac819f1fe1027681b809d2066054481c814d206a1cdc81b809d206602cc0a68131206902ce81b809d2066054481c81452062277c061814d206a12f474084ff022602cc07441138bae3102059c1691ff502769268113206a3c9c81e90370cda19ec81c901f02ba068c8188ff1013a40ec314871901ee02ca089d037025e04d48188113207105a62a7817d206d02ce0d7902e81030cec91c4023a06e054c81b8191004609140d985591fe2469480f824d037d008e81b80231fe215640d94023836a067402e90371f8a00b4006882d23560204011903f0a5e0292040c05d1f8a00b400688291f3a05a481b40238322020437480b32062008c21c80d10f6a20a489a818f25f6153c0d941bf834a40ba0c7c32b068e063a0dcc0af0a9e1fbc49441b5816640c424585f7036905a67f8855902d106d681b81b30ab23fc40c88081207206d4817827b04b24694047901f037206f6481882f09c206ee0ce8fc4837340dc47287b3207d06d681b81b30ab206947f841b380ba40dc0b48199916e46ac057416f9f8605ba0c9c741033106460c99036816740dc0c984390102102c24b903701661ed40d940b38872020420584970cd612540c885030062017481b8e81036a091434f8f4d001a40fc414882d0e823e748d58015037222c40b780b3203e197c292903d0eea1afc1db91fd233106e681b854f0ab21eb47f8836f068e4d820dac4390102102c24b90371f9206ce81f819b8a5627ec45591ab0149064621c80810816125c018805d206e064445388ab115e3e748d588312386003482082450cd61ee40cd88d9207e14ac052419b887202042058497206e3e748e190410cd6091424a805d0e5a1ccc81e903b0cbe18c435b816f0a9e15647f891a5203e079c12683fd205e1cec4464191887202042058497206e27ec81f81910f6a064e0009040832310e4040840b092e40dc4fd903f092a06441228737032506660818774832718fc81b86ab1f9241042ab91c3116e46ac059852502064b120c8d03713f640fc21c80810816125c24a80310326064425581750c6206563e5903a83271a940474191804214320c7d1ed203d062635c81888123197c333903d0122407a0c6c13f006a40e4039903080a7014c00340a793ea3d0c35a9178812f180406e4051883e014405385430946025c18441898ce2008a07dc04501f5061e55289f9156506162de9282830342648528145217105fe84b8151212505f62ac8f2b06a240ca059c455016502be22a80ae82f7115420d417988aa105a0bac4550831029622a80a482df1154220416d88aa10ea0b4c4550879058622a868a806b11cc01a415d88e200d20adc4f30069055e237803482ab11e401a415388ce00d20a8c4650069053e2308034829b117c01a414b88ba00d20a3c45b0069051622c8034827f11f401a413788f600d209ac477006903de32d80f6809b0134595413388fa0292061c6410185022e1eb808a80e71904039412f88d600d2096c517118647640bf80a682531e2452e4127867215642ab9016821f402419c855b2155038e39c8b292162043c071412592663fcc26e857709461852091c67b00fa2172090c5670ada0cf208dc0ed03c104561668343230904467798ef70e3a3be2087d0b10e3a1c7c86440ff9e0203fc7688f2e80eb01d45954109855e4ad2083cceb0dea38a2020c041093600d2082c0350d620102081c021003d03fe08e811b1d95034624c80d1006902e605c8866806b00d43fe8dda81f710cca1f843081f344dc32580230a7a128c21940f79172093c34240ef80aa0782076c7ff00c501de03b8f3a813f0eac1d3809e81b31fec03140d7804200ca06ac97d2499034606880d701aa036478740e79ff240e2072d0c70e3a432a071d0c30e364312027c93b1e62013ca1440e1885e4edc52c40df89da032c79a40dd8dca1bfa06dc04523c9036606b84611e45035e06880d508ee117c78840d588f611e423140d184724ee423e846721d9033e1b485228127024c00a40cda51610c489b8f74803f007c01940c594c2213480c40c3891e011421a4001800221a205ec001269502de0008870816700042c340af8002162a052c0010b19027e0008d14813300045ff408f80023092046c3ad052d)) (q (ReplayFast.packedGroup 6 0x20c9a4408181b2075407481d7003e010c4038373013e060c013807d00c30d3c919806080fb1ddc00585d10786446c94b4061824e043a001c0610c821a7c040800304d20cb403e40038102000c34c869f0d3a1824042924d08d1021603086410d3e42548508145215901f603e90e11e0e054c86c40038c8209bc34f80810006018485640818d3e1a642fb80210a1d01f6779814b2141018634c80610d3a3892030c69f02b6035c34f815b0d3a0774595401980c200648ca407b9be626b45db40779d7e04dc763403b8076386a036c32d24d247fc92b915280cf43f4882815121dd01863058429095101763cb818b1621016e3138f8480b33e9c7d1812f1f51015e0019097215a055c77a40479d4201aa01ac0350109010e3f58062806b05240464031830205fc0a3815d214500ae7b48ecd027e3daa011c02300563ee40a68fb2805704d40a88fae80473edc7d8814f1f79006e00d8f63028e3d9200dc15102ba3d7a00bcf611ed605747b4400d8b7a145c93880b90b5d000e0018155025e3bba001cef3006a4252000c0171dbe006c7f8802d205e000413d800306560cbc80f892100d9000e00b8edf005a40bc000903904b240dc09f801b1fe20164001800d105220b489a91ab117202bc80f854f0ab248cc8194003802e3b7c016902f000240e481b813f00363fc402c8003005600c479e90310046153c2ac903308fe40d402181330a4a39cc81d86290e3e03dc919901e8087016409f80230aaa096446a88dd109620c4447817125de0d841af811d1809008e91380ae800300b481780171dbe006c7f88059206e008c8208f2b00020ccc8198043015e120424288d511ba40c481a9135109620c401890a71e9605dc10f901f1f8a04e408f811d00fa3cf47c180470161010e81b80171dbe006c7f8802320820004819802d205e0ccc0aa8035206a40c447390591e7a3e0c08c832d203e09c41a7824d124602642838aa2804700b481780171dbe40dc0118245049a407c0218153006a40cc818942d23f1010e00b8edf005a40bc011824d203e0914335903700363a043dc804309021214490891d206240d41a28031033640fc31f87411f92131404492070a4a01dc25584af1e7a09940d84043802e01b476f4023802e3b7c036801b1fe2008c02180171dbe016481b8481206200c40cd800d207e20b43da91ab0372023a021d037002e3b7c0aa8153006a12cc81a903320621cb4473905923f240f479e8f83285a00ac0568119010e407c41482c101f9008e01680171dbe40dc13880571f8a008c021818c8047005c01686a30d3e005c76f801b1fe2016481b80232066120481880310336003481f882d235602940dc85250325015e00b802d003647ba021c0171dbe40dc740815502a600d481a90332062131c25e920908a100b600b8edf00363fc402c903700c240cc0d58fc5005a04ec021813f02aa00d481c90352062239c82c86411e7a3e0c056811900ae23c41228267034e079c80f4057802e3b7c81b8043027e40e401a903102aa40d44738f3d00c240cc82c8f83023206ac7e2801b1fe241047958057048a099c0628337203d015e00b8edf206e010c09f903902aa22b481a404380363fc40d58fc5002e3b7c01680612066016481b80430cda12042429031206a14b4052807711ba12b4418903b062e0032021c0171dbe06ac7e2802d00c240cc00d8ff100b240dc81c80b7206211fc81a80431e56015c006882d105e46ac48180a502c214bc38f80e7207e062481d4043802e3b7c0d58fc5005a0184819801b1fe2016481b80af11aa237442588312032010c0064057848a0202021c32b048a034a00dc0171dbe01b481b80171dbe01748188035008640e4242903500f600c40338f3d023e006c048821e8037027412280171dbe015c7c18043207219b402d901f1d0e3a0403d8a1d058e3d741d0805d206e40c401a8485206a019c79e811f095e02cc080801b246502ce0e6807b006602cc8d49178816700cc549818b03be2c948d98afc80cf02741229037002e3b7c02e9031006a010c81c8485206a00c406180b3014a235c8ba89fb02f640fc318903b00ce19b403d80171dbe00c481b80351d02087c02b805b1f06407c08a8e87143a0cfc16387d5073d02ce0599036818740dc00b8edf00ba40c401a882d235602cc052409da06e005c76f805d206201ec01a80432072121481a809d1e7a4b0c2a780af11ba20c49778067823a019a04ec035023e4bbc048c82d235602bc2a792c280bb010c81c80171dbe40dc02e80171dbe010c81c848100db008c819405d82a6471c8194043802e3b7c81b867f0086091491c8259234a40bc8209237000240ca021c0431206024402e40438086027400b8edf206e04fc036841f0cfe3a047be81610c5618a481f903b1d5a132409084c109a240d40a1831301cd027600b867f0cb6195c80f9041034a09ec8d24091802e3b7c01681ba80bb236c41780171dbe40dc09f8091203e02bc006854f246601748194091802e3b7c81b813f00b60032021c06d0956005c76f9037027e40c40488043006218b4445915b02e901b600b8edf206e04fc33f806d2062125c048804312323f1404e8251203d027600b867f034209ec09189208087005c76f9037027e19fc122923904b2010c81740918cfe005c76f9037027e125c32b81d12081) (q (ReplayFast.packedGroup 6 0x1f4c00480450026015c02e805500e24934930803d12ca21cc06a804d00b1002600b802d0002034402080230011005e016802926020344020801701ba1114210812b024100a601686e50dd601ac02b80010352068c05080a9042a010c06e851d05e200a2021c4430af219e41258c18807b00b403585a90982487c227866d008100a601e805700c601ac4cf80070aea111401480032516010201ec035036e452a016c05f005a015c6d540399b2e2bfc2768da8805b015c6f8802b1d22004a015c05700aa2caa014c06b24c2113a013c08103460342001c06b000600f40e5401380ae01745e54009a516048406d400180c6069400480010f8a022a000c009035e010402a80010086008c32380d100d60cf428e8625004e2ca2004c043034a06bc00b81af034a0254035804303561f1431e806504d60dbc004857900520302004c6c3001247d422280dd006a01ac28e82f10b5e129409e80528003010c01a81a5035e017402a86c300d600b403086d30dca004c00080650012022c04a81630182147422285af235204f47244001802606ac02180350f9609743e986eb005a06940d7805d00be015402080d10982135400082190702091400b80cd004648249c6803926263054015808902323b5c81a83031e3d00e60ad8e24802f0344020806b012a108422280dd0256080a009c043034a06bc0028095002d000602181af0082135426080d10fa61f2c37581a503561b0c1bb8369010624849d693b50012004c00080911cfa00e406e8443011d02267dc813f1da500b60358043034a06ac0d7837306f60dfc09487c10f8a0a7c02089210c8e355431292390082135460b802d022202247a9811f0071023e0ad8c168087015c02a805d035e06ac04780430fa61f2c12e8647086e297c9c68e49165502561579300811f06bc0d2806b00861f4c0d587cb04ba023c02a86c30082042431e8fd104d6002404a85af0d7604f425486ed01760ac204acfd1048a1f2c28e8a0b01d62cac0488e25012a37c201cd0ad1fb600e4805409589da032c06f90ad206a00e479c40919eb242d408f8efa811f010c07080410117000c01e88548113039485a4087810e022487f815121e1022609a814f21ed021e88690f9029a441a005c0fb00150216a1a800a8107029c005408183fa002a03fc185001501f6089800a809f013c00540798d9e002a03bc947001501ce533800a80df3cc4005406b8bae002a034c5bd0015018e400800a80c31fbc005405f83be002a02ec1d90015016e27c800a80af1ff4005404b8be2002a021c5c1001500d62df800a806317dc0054013848a004a013c031022204dc09f90ac801b002c2eb800c80071ac400186a8803f188c0964013808227d491c400b81ae036407680270086002c08183e3013e4cf400f80bd237201ac1f5889d228a201c08b806900264c8404a870f00f24d6c01a89a0807f392407140319dee42bc0aa90b8802f1f2c04b4005802e0014018801f01de0fd40ed850b2526143a018c5f7000900860838e2480371ac41b78003007a017c35440059692062c00285790042034401e88031002006a010c18b000a15e400b8b49035e008412280a3006250d403081a9100200f401f8e2502b62caa01fc03f2202435c7f483011a6500fe01f804b21a63f9c29791a0809705140a890e3203a3fac3278039206900fe8798151221100c65a4806280430084076801b004306bc0c58005169250d40ee803100de02ac06d8020806316ec022802190021ac40184005831600140d78164800b0cb40c58021069e0db4002801b803e03ba002c18b065a00841a7836906de00fc020836d060e005c0ec81dd128e2004002801b232900166aa832d069e0d543048673086a10bc136938d0096454c8a48e49000248e4002403f83160cb4010834f06de2d248fc805680430cb43d2856b0aca18cc8ca80210046010402d803f03ba01742618eb480bb1e8c02d803f03be077402087771c924b74039835506d201746aa8e9480e74b74224405d830e2a1a010c56500b61e948ca856b065a2d2401e8021007f03b4077403d8d62000c8ab40218bea005c3988021001e4f4c02b40218316151c79881ab00e619041cb84c30249005e0c580210bae17dc00b894724e21e949309195001e00cc40091c88067010407c8023804600cc760813f1c9d00ce0aa81351ca9008e03b8e50802f00842fb85d71692062c40080170af215dc196851d069e0da41b781af0eea192c08240178f9e008440085f70f4a472400b9261232a010400dc00f0199005e01088010f4a47243ce87cf0f961fbc2fb807d03b22d240c581fd01a216a40d4804500ba4f1c8f087750e1a193400b80eb1d6a27b401f802301564d8c03a4017856a005c01e801b00662c6200dc01b1ee1005e1f7801b002e05347b34045808a033203ec1dd0043008400f811a800b2ca454f8aa1150e001438a8aa480c30da40ee81a91d5e0c941c5944127b501761b482e7113e175c45d818b019e3abc7fb92a903ba5104738834f236a0e543ce87cb002a20043898165239a1b02023c3c10a9500ce06580c918f1007e0c1803301b207547c280e903ae007c0218807013e009c03e80e906e60182019c0d900fe07540eb80330086201c0c183d901e202042ed879700ba020c013808b008d020e3db82ed16921e5c1b9926f1cde) (ReplayFast.packedGroup 5 0x2e800900460f041f1801900ae003c76c889b224a447c00180610dd61b4c3728e29002e0074012899912824a840008ceb02ce03c43bb86ef00764a7404940038012008c76c889d228a0f041f1801900ae00340018001002e384c85980bf056a193c0054003801e003400f800900463b6444d9125074e0f041f18057000e00ec8d98c7b01e200140b3806d002200c400180150041003600c80130032016c0048023001e3b6444e914500ae384c85980bf126600340308e28801b3b6444d83e30baa006c0068006804b015c00485d5008e323200cc0571be2002400c802380ae2f2a010c1970af2001a006c00d0055005e00b802a803f056c015401d9d3600aa00dc04b1359003e02b800e80333a44015400180c600c4000401580c62ce2009c04b006a016c20f88b500a2056448b400180be0002008c0630035003e0318e24801b14541e787c91db246e41d385b91136227489589bb1d164494460914501ea03cc95081c721661bc40b580c705c9002602b8008801700c426d400980be36aa003c0550e1d001602a80748007019c0438719000643b42ac901c800746c438e871b2215000628b806900d6001400381a9033a057c8ec80850cee00040018023006648240208019009d0006003819d010a01ac8ec867702be05640d481ab000a01a402e851700aa0004222810b036e002402081ad084601240069209094e02d403c80150e1a0e8422683b90e76180459580ff1c4a01ac005803909da043403d889a8017256c81a83ef005e3db2004c1b70cee01a482b806f0bda0072003c0050a2e000412e89170c960024212800720ae01cc042866b0316267c0249342800f145c48b8009084a097403580270886111400586190c3e14f42538007028201849a1400b84ba145c48b8009004e110c212806b00ee267c0db809b0a79002628b891704ba00140358003001601fc01380230022003c309853c800b145c035800525f2097448b8003085604b40138677249a00ca002c51700d201ac0ac8051033a021403591d90cee06a428b80550002000c0118633008201f421484c30946005400f9155007d0006035806300ae00b43e580010a2e4864a17825d00060cf40d480228003015c02a8b2b005a1bac009805700be00040c5802080030014004802d0dca1b4c375806100d6004c02b80630002017c0328163269214740a48e29135a214444d8025011a319a002c02d0dd6004c02b805f00aa0014595802182e6005e7098c8d134a36aa004c06b005a1f4c375806100ae018c02e8055002e001400481a3008a00a406080270af216a401b867912ca021ca08887305aa0082014c017005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33785 : (runProg 6 (evenMask 217) (s33785,get4 s33785 0) p33785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h76 h80 h88 h103 h108 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u126 Z3304 126) 128),(R (R Z7320 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z920,Z4512,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5360 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5804 u60 60),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z141,Z3559,(R Z7605 u108 108),Z141⟩,⟨(R u29 Z1050 29),Z4720,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,(R Z5478 u60 60),Z1847,Z1847⟩,⟨Z2644,(R (R Z6354 u24 24) u88 88),Z2644,Z2644⟩⟩,⟨⟨Z329,Z3797,(R Z7800 u108 108),Z329⟩,⟨Z1323,Z4852,Z1323,Z1323⟩,⟨Z2072,Z5580,Z2072,Z2072⟩,⟨Z2815,Z6831,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z543 76),Z4220,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1461,Z5240,Z1461,Z1461⟩,⟨Z2244,Z5701,Z2244,Z2244⟩,⟨(R Z3022 u60 60),Z7082,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,Z7490,(R u65 Z28 65)⟩,⟨Z959,(R (R Z4560 u39 39) u103 103),Z959,Z959⟩,⟨Z1751,Z5402,Z1751,Z1751⟩,⟨(R u113 Z2518 113),(R (R (R Z5829 u39 39) u60 60) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3618,(R (R Z7652 u24 24) u88 88),(R u76 Z182 76)⟩,⟨(R Z1119 u24 24),Z4786,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1894 u39 39),Z5499,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2671,(R (R Z6482 u24 24) u88 88),Z2671,Z2671⟩⟩,⟨⟨(R Z375 u16 16),Z3856,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1355,Z4875,Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R Z5614 u60 60),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6861,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4314,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1500,(R (R Z5260 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z5724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,(R (R Z7107 u24 24) u88 88),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R (R Z7510 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z986,(R (R Z4623 u39 39) u103 103),Z986,Z986⟩,⟨Z1789,Z5433,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z5859,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3668,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u14 Z249 14)⟩,⟨Z1167,(R Z4810 u60 60),Z1167,Z1167⟩,⟨Z1956,Z5528,Z1956,Z1956⟩,⟨(R Z2731 u125 125),Z6606,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z3986,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5196,Z1401,Z1401⟩,⟨Z2182,Z5642,Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z6949,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,Z4370,Z724,Z724⟩,⟨(R u29 Z1556 29),Z5284,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5747 u60 60),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u128 Z3091 128),(R (R Z7176 u24 24) u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,Z7537,(R u1 Z100 1)⟩,⟨Z1018,Z4650,Z1018,Z1018⟩,⟨Z1824,(R Z5451 u60 60),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z3735,(R Z7741 u108 108),Z289⟩,⟨(R u29 Z1260 29),Z4831,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1976,Z5558,Z1976,Z1976⟩,⟨(R u126 Z2775 126),Z6796,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u76 Z501 76),Z4030,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5218,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2210,(R Z5669 u60 60),Z2210,Z2210⟩,⟨Z2982,Z6993,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4454,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1595 93),(R Z5307 u60 60),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2446,(R Z5771 u60 60),Z2446,Z2446⟩,⟨(R u128 Z3242 128),(R (R Z7234 u24 24) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R (R Z7334 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z924,(R (R Z4521 u39 39) u103 103),Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5374 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5811 u60 60),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3582,(R (R (R Z7636 u24 24) u88 88) u108 108),(R Z163 u12 12)⟩,⟨(R u93 Z1077 93),Z4769,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R (R Z5483 u39 39) u103 103),Z1854,Z1854⟩,⟨(R Z2652 u60 60),Z6414,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z343,Z3818,Z7805,Z343⟩,⟨Z1330,Z4859,Z1330,Z1330⟩,⟨(R Z2077 u103 103),(R (R Z5590 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2828,(R Z6841 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z547 76),Z4232,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5246,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5708,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3028,Z7086,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z7495,Z35⟩,⟨Z968,Z4572,Z968,Z968⟩,⟨Z1755,(R Z5416 u60 60),Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R (R (R Z5836 u39 39) u60 60) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3633,(R (R Z7656 u24 24) u88 88),(R u76 Z187 76)⟩,⟨Z1131,Z4790,Z1131,Z1131⟩,⟨(R Z1920 u103 103),Z5505,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2675,Z6498,Z2675,Z2675⟩⟩,⟨⟨(R u80 Z381 80),Z3868,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1359,(R (R Z4879 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2144,(R Z5622 u60 60),Z2144,Z2144⟩,⟨Z2869,(R Z6867 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4325,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1505 29),Z5264,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3047,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,Z7516,(R u65 Z67 65)⟩,⟨Z992,(R (R Z4630 u39 39) u103 103),Z992,Z992⟩,⟨Z1811,Z5437,Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R (R Z5982 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3690,(R (R Z7678 u24 24) u88 88),(R u14 Z261 14)⟩,⟨Z1187,Z4815,Z1187,Z1187⟩,⟨Z1962,(R (R Z5534 u39 39) u103 103),Z1962,Z1962⟩,⟨(R Z2758 u62 62),(R (R Z6719 u24 24) u88 88),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,⟨Z1407,Z5202,Z1407,Z1407⟩,⟨(R Z2186 u108 108),Z5649,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4385,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z5754,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7205,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z7555,(R u1 Z104 1)⟩,⟨Z1025,(R Z4662 u60 60),Z1025,Z1025⟩,⟨Z1828,Z5457,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3758,(R Z7749 u108 108),Z296⟩,⟨(R u93 Z1286 93),Z4838,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R (R Z5562 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2779,Z6809,Z2779,Z2779⟩⟩,⟨⟨Z524,(R Z4040 u60 60),Z524,Z524⟩,⟨(R u76 Z1442 76),Z5224,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2231,Z5679,Z2231,Z2231⟩,⟨Z2986,(R Z7009 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4469,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5317,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5787 u60 60),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3263 u125 125),(R Z7265 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R (R Z7338 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z930,Z4528,Z930,Z930⟩,⟨Z1730,Z5385,Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3589,(R (R Z7641 u24 24) u88 88),(R Z167 u12 12)⟩,⟨Z1091,Z4773,Z1091,Z1091⟩,⟨Z1863,Z5488,Z1863,Z1863⟩,⟨Z2661,(R (R Z6450 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z350 u103 103),Z3829,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1342,Z4863,Z1342,Z1342⟩,⟨Z2082,(R (R Z5600 u39 39) u103 103),Z2082,Z2082⟩,⟨(R Z2836 u103 103),Z6850,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z554,Z4250,Z554,Z554⟩,⟨(R u93 Z1487 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5713,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3032,Z7093,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R (R Z7502 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z972,Z4593,Z972,Z972⟩,⟨Z1760,(R (R Z5423 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z5846,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R (R Z7662 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R Z4796 u60 60),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,Z5516,Z1940,Z1940⟩,⟨Z2679,Z6534,Z2679,Z2679⟩⟩,⟨⟨Z392,Z3882,Z392,Z392⟩,⟨Z1369,(R Z4886 u60 60),Z1369,Z1369⟩,⟨Z2153,(R (R Z5628 u39 39) u103 103),Z2153,Z2153⟩,⟨(R u128 Z2877 128),(R (R Z6905 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4336,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1528 93),Z5273,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z5734,Z2329,Z2329⟩,⟨Z3051,(R Z7138 u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,Z7525,(R u65 Z71 65)⟩,⟨Z999,(R (R Z4636 u39 39) u103 103),Z999,Z999⟩,⟨Z1815,Z5442,Z1815,Z1815⟩,⟨Z2574,(R Z6002 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u14 Z265 14),Z3716,Z7688,(R u14 Z265 14)⟩,⟨(R Z1195 u88 88),Z4819,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,Z5541,Z1967,Z1967⟩,⟨Z2764,Z6737,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z477 14),Z4010,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1411,Z5207,Z1411,Z1411⟩,⟨Z2192,(R (R Z5655 u39 39) u103 103),Z2192,Z2192⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z6975 u24 24) u88 88) u108 108),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u80 Z759 80),Z4401,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),Z5294,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z5760,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u126 Z3198 126) 128),Z7213,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R (R Z7570 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),Z4680,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,Z5463,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6250,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3763,Z7772,Z300⟩,⟨(R u93 Z1299 93),Z4842,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,Z5567,Z2048,Z2048⟩,⟨Z2789,(R (R Z6820 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R Z533 u12 12),Z4198,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1448,Z5229,Z1448,Z1448⟩,⟨Z2235,(R (R (R Z5684 u39 39) u60 60) u103 103),Z2235,Z2235⟩,⟨(R u126 Z2990 126),(R Z7016 u108 108),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4488,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1639 128),(R (R Z5332 u39 39) u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R u126 Z3294 126) 128),(R (R Z7308 u24 24) u88 88),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z7362,(R u65 Z24 65)⟩,⟨Z934,Z4550,Z934,Z934⟩,⟨Z1735,(R (R (R Z5394 u39 39) u60 60) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3613,(R (R Z7646 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1114,Z4780,Z1114,Z1114⟩,⟨(R Z1869 u108 108),Z5493,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2667,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨Z1348,(R (R Z4868 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2115 109),(R Z5605 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6857,Z2841,Z2841⟩⟩,⟨⟨Z558,Z4278,Z558,Z558⟩,⟨(R u93 Z1493 93),(R Z5255 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5718,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,Z7099,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R (R Z7506 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z982,(R Z4610 u60 60),Z982,Z982⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z5853,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z233 65)⟩,⟨Z1146,Z4802,Z1146,Z1146⟩,⟨Z1948,Z5523,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z6570,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3911,Z406,Z406⟩,⟨Z1394,(R Z4895 u60 60),Z1394,Z1394⟩,⟨Z2159,(R Z5635 u60 60),Z2159,Z2159⟩,⟨(R Z2889 u88 88),Z6924,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4358 u60 60),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5278,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5740 u60 60),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 Z3083 128),Z7146,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R Z7532 u108 108),(R u1 Z90 1)⟩,⟨Z1009,(R (R (R Z4640 u39 39) u60 60) u103 103),Z1009,Z1009⟩,⟨Z1820,(R (R Z5446 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R (R Z6054 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z3729,Z7733,Z277⟩,⟨(R Z1199 u88 88),Z4826,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,Z5552,Z1972,Z1972⟩,⟨(R u126 Z2771 126),(R Z6757 u108 108),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4019 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1415,Z5213,Z1415,Z1415⟩,⟨Z2198,(R Z5660 u60 60),Z2198,Z2198⟩,⟨Z2975,(R (R Z6979 u24 24) u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4426,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),Z5299,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,(R (R Z7229 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R (R Z7575 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z1040 u88 88),Z4693,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,(R (R Z5473 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R Z6266 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3773,Z7783,Z314⟩,⟨Z1310,Z4848,Z1310,Z1310⟩,⟨Z2067,Z5573,Z2067,Z2067⟩,⟨Z2805,(R (R Z6825 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R Z537 u12 12),Z4208,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1454,Z5236,Z1454,Z1454⟩,⟨(R Z2239 u108 108),Z5692,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3011,(R (R Z7041 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z898,Z4498,Z898,Z898⟩,⟨Z1659,Z5347,Z1659,Z1659⟩,⟨(R u49 Z2490 49),(R Z5799 u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3299 128),(R Z7313 u108 108),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u126 Z3305 126) 128),Z7324,(R u1 Z5 1)⟩,⟨Z921,Z4516,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5365 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),Z5806,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z147,Z3564,(R (R Z7633 u24 24) u88 88),Z147⟩,⟨(R u29 Z1051 29),(R Z4726 u60 60),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z5480,Z1848,Z1848⟩,⟨(R Z2649 u60 60),(R (R Z6402 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z332,Z3799,(R Z7801 u108 108),Z332⟩,⟨Z1327,Z4855,Z1327,Z1327⟩,⟨Z2073,(R Z5581 u60 60),Z2073,Z2073⟩,⟨Z2817,(R Z6832 u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4223 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,(R Z5702 u60 60),Z2247,Z2247⟩,⟨(R Z3023 u60 60),(R (R Z7083 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z7491,(R u65 Z29 65)⟩,⟨Z960,Z4561,Z960,Z960⟩,⟨Z1752,Z5408,Z1752,Z1752⟩,⟨(R u113 Z2519 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3619,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u76 Z184 76)⟩,⟨(R Z1121 u24 24),Z4787,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5500 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2672,(R (R Z6483 u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3857,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1356,(R (R Z4876 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2133,(R (R Z5617 u39 39) u103 103),Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6863 u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4317,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1501 29),Z5261,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,(R (R Z7108 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7512,(R u65 Z64 65)⟩,⟨Z988,(R (R Z4624 u39 39) u103 103),Z988,Z988⟩,⟨Z1799,Z5434,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z5861 u60 60),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3670,(R (R Z7673 u24 24) u88 88),(R u14 Z255 14)⟩,⟨(R Z1169 u24 24),Z4812,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1957,(R Z5529 u60 60),Z1957,Z1957⟩,⟨Z2734,Z6618,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z3993,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5197,Z1403,Z1403⟩,⟨(R Z2183 u108 108),Z5643,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),Z6950,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4374,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z5749,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3093,Z7202,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,(R Z7546 u108 108),(R u1 Z101 1)⟩,⟨Z1019,Z4652,Z1019,Z1019⟩,⟨Z1825,Z5453,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z3739,Z7742,Z292⟩,⟨(R u29 Z1261 29),Z4834,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,(R (R Z5559 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2776,Z6797,Z2776,Z2776⟩⟩,⟨⟨Z505,Z4033,Z505,Z505⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5219 u60 60),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2212,Z5673,Z2212,Z2212⟩,⟨(R u126 Z2983 126),(R Z6994 u108 108),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z830,(R Z4458 u60 60),Z830,Z830⟩,⟨Z1606,Z5309,Z1606,Z1606⟩,⟨(R Z2456 u64 64),Z5773,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3244 128),(R (R Z7236 u24 24) u88 88),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,(R (R Z7335 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4522 u39 39) u103 103),Z926,Z926⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z5813,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,Z3585,(R (R Z7637 u24 24) u88 88),Z164⟩,⟨(R u93 Z1082 93),Z4770,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R (R Z5484 u39 39) u103 103),Z1856,Z1856⟩,⟨(R Z2653 u60 60),Z6418,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z347,Z3823,(R Z7818 u108 108),Z347⟩,⟨Z1335,(R (R Z4860 u39 39) u103 103),Z1335,Z1335⟩,⟨(R Z2078 u103 103),Z5593,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2831,Z6842,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z548 76),Z4240,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),Z5247,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5709 u39 39) u103 103),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3029,(R Z7088 u108 108),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,Z7498,(R u1 Z36 1)⟩,⟨Z969,Z4576,Z969,Z969⟩,⟨Z1756,Z5419,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z5842,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z190,Z3637,(R (R Z7658 u24 24) u88 88),Z190⟩,⟨Z1138,(R (R Z4791 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1924,(R Z5507 u60 60),Z1924,Z1924⟩,⟨Z2676,Z6502,Z2676,Z2676⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨Z1360,(R (R (R Z4880 u39 39) u60 60) u103 103),Z1360,Z1360⟩,⟨Z2150,Z5624,Z2150,Z2150⟩,⟨(R u128 Z2871 128),Z6887,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4326,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5265 u60 60),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z5729 u39 39) u60 60) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3048,(R (R Z7116 u24 24) u88 88),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,Z7520,(R u65 Z68 65)⟩,⟨Z993,(R (R Z4631 u39 39) u103 103),Z993,Z993⟩,⟨(R Z1812 u103 103),Z5438,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z5990,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3708,(R (R Z7682 u24 24) u88 88),(R u14 Z262 14)⟩,⟨Z1190,Z4816,Z1190,Z1190⟩,⟨Z1963,Z5535,Z1963,Z1963⟩,⟨(R Z2760 u62 62),Z6720,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u14 Z465 14),Z4005,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1408,Z5203,Z1408,Z1408⟩,⟨Z2187,(R Z5651 u60 60),Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z6963,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z750 u13 13),Z4386,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1567 29),(R (R (R Z5289 u39 39) u60 60) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z5755,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7206,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R (R Z7567 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1030,(R Z4664 u60 60),Z1030,Z1030⟩,⟨Z1829,Z5458,Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z6190,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3759,(R Z7769 u108 108),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),Z4839,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R (R (R Z5563 u39 39) u60 60) u103 103),Z2045,Z2045⟩,⟨(R u126 Z2780 126),(R Z6811 u108 108),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,⟨Z1443,Z5226,Z1443,Z1443⟩,⟨Z2232,(R (R Z5680 u39 39) u103 103),Z2232,Z2232⟩,⟨Z2987,Z7010,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4470,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5318,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5789 u39 39) u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7266,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R (R Z7339 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z931,Z4529,Z931,Z931⟩,⟨Z1731,Z5389,Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3591,(R (R Z7643 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1095,Z4775,Z1095,Z1095⟩,⟨(R Z1865 u108 108),Z5489,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,(R (R Z6454 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R Z351 u103 103),Z3830,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1343,Z4864,Z1343,Z1343⟩,⟨Z2083,Z5601,Z2083,Z2083⟩,⟨(R Z2837 u103 103),Z6853,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z555,Z4252,Z555,Z555⟩,⟨(R u93 Z1489 93),Z5252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R Z5714 u60 60),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3033,(R (R Z7095 u24 24) u88 88),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R (R Z7503 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z979,Z4596,Z979,Z979⟩,⟨Z1761,Z5424,Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R Z5847 u60 60),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R (R Z7663 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z4798,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5517,Z1943,Z1943⟩,⟨Z2680,Z6538,Z2680,Z2680⟩⟩,⟨⟨(R u80 Z394 80),Z3884,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1370,Z4888,Z1370,Z1370⟩,⟨Z2156,(R (R (R Z5629 u39 39) u60 60) u103 103),Z2156,Z2156⟩,⟨Z2878,Z6907,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4338 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5274 u60 60),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2330 45),(R Z5735 u60 60),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3079 128),Z7139,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z7527,Z87⟩,⟨Z1003,(R (R (R Z4637 u39 39) u60 60) u103 103),Z1003,Z1003⟩,⟨(R Z1817 u103 103),Z5443,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R Z6003 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z267 14),Z3722,Z7697,(R u14 Z267 14)⟩,⟨(R Z1196 u88 88),Z4822,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,(R (R Z5543 u39 39) u103 103),Z1968,Z1968⟩,⟨(R u126 Z2768 126),Z6740,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u14 Z478 14),Z4012,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1412,Z5208,Z1412,Z1412⟩,⟨Z2193,Z5656,Z2193,Z2193⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6976 u24 24) u88 88),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z776,(R Z4410 u60 60),Z776,Z776⟩,⟨(R u93 Z1581 93),(R Z5295 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R u126 Z3199 126) 128),(R (R Z7215 u24 24) u88 88),(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R (R (R Z7571 u24 24) u88 88) u108 108),(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),(R Z4681 u60 60),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,(R (R Z5465 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6254,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z302,Z3764,Z7773,Z302⟩,⟨Z1304,Z4843,Z1304,Z1304⟩,⟨Z2049,(R Z5569 u60 60),Z2049,Z2049⟩,⟨Z2792,(R (R Z6821 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R Z534 u12 12),Z4202,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1449 76),Z5231,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2236 u108 108),(R (R Z5686 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z2991 126),(R Z7017 u108 108),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4490,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5333,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u80 Z2476 80),(R (R Z5795 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3295 128),Z7309,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z7370 u108 108),(R u65 Z25 65)⟩,⟨Z936,Z4553,Z936,Z936⟩,⟨Z1736,(R (R Z5396 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3614,(R (R Z7647 u24 24) u88 88),Z179⟩,⟨(R Z1116 u24 24),(R Z4781 u60 60),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u108 108),Z5495,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2668,(R (R Z6470 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z357,Z3850,Z357,Z357⟩,⟨Z1350,Z4869,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z5607,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z6858,Z2843,Z2843⟩⟩,⟨⟨Z564,(R (R Z4282 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1494 93),Z5257,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5719,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R Z7100 u108 108),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,(R (R Z7507 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z983,Z4618,Z983,Z983⟩,⟨(R Z1786 u39 39),Z5430,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2548,(R Z5854 u60 60),Z2548,Z2548⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),(R (R Z4805 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1950,Z5525,Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z6574 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3942 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R Z4898 u60 60),Z1395,Z1395⟩,⟨Z2161,Z5637,Z2161,Z2161⟩,⟨Z2893,Z6946,Z2893,Z2893⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4360 u60 60),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1553,Z5279,Z1553,Z1553⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5742,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u128 Z3085 128),Z7150,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z7533,(R u1 Z91 1)⟩,⟨(R Z1010 u24 24),(R (R Z4646 u39 39) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1821,Z5447,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R (R Z6055 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3730,(R Z7734 u108 108),Z283⟩,⟨Z1200,Z4827,Z1200,Z1200⟩,⟨Z1973,Z5553,Z1973,Z1973⟩,⟨Z2772,(R (R Z6767 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z495,(R (R Z4020 u39 39) u103 103),Z495,Z495⟩,⟨Z1418,(R (R Z5214 u39 39) u103 103),Z1418,Z1418⟩,⟨Z2199,Z5662,Z2199,Z2199⟩,⟨Z2976,(R (R Z6980 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4433,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5300 u60 60),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z5765 u39 39) u60 60) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3232 u64 64),(R (R Z7230 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,(R (R Z7576 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R Z1041 u88 88),(R Z4697 u60 60),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,Z5474,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6278,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z3783,(R Z7797 u108 108),Z317⟩,⟨Z1316,Z4849,Z1316,Z1316⟩,⟨Z2068,(R Z5574 u60 60),Z2068,Z2068⟩,⟨(R Z2808 u39 39),(R (R Z6826 u24 24) u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u76 Z539 76),Z4210,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1455 76),Z5237,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2240 u108 108),Z5694,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,Z7044,Z3012,Z3012⟩⟩,⟨⟨Z902,Z4500,Z902,Z902⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z5801,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7314,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u126 Z3306 126) 128),(R (R Z7332 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z922,Z4517,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2501 49),(R Z5808 u60 60),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z148,Z3566,(R (R Z7634 u24 24) u88 88),Z148⟩,⟨(R u93 Z1070 93),(R Z4728 u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R (R Z5481 u39 39) u103 103),Z1850,Z1850⟩,⟨(R Z2650 u60 60),Z6406,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z334,Z3800,Z7803,Z334⟩,⟨Z1328,(R Z4856 u60 60),Z1328,Z1328⟩,⟨Z2075,Z5583,Z2075,Z2075⟩,⟨Z2820,Z6839,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4224 u39 39) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1470 29),Z5243,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z5704,Z2253,Z2253⟩,⟨(R Z3024 u60 60),Z7084,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z7492,(R u65 Z30 65)⟩,⟨Z962,Z4564,Z962,Z962⟩,⟨Z1753,(R Z5409 u60 60),Z1753,Z1753⟩,⟨(R u113 Z2521 113),(R (R (R Z5832 u39 39) u60 60) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3620,(R (R Z7654 u24 24) u88 88),(R u76 Z185 76)⟩,⟨Z1127,Z4788,Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z5502,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2673,(R (R Z6486 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3861,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1357,(R (R Z4877 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2136,Z5618,Z2136,Z2136⟩,⟨Z2867,(R Z6865 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4318,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1502 29),Z5262,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,(R (R Z7109 u24 24) u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,Z7513,(R u65 Z65 65)⟩,⟨Z989,(R (R Z4627 u39 39) u103 103),Z989,Z989⟩,⟨Z1800,(R (R Z5435 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z5863 u60 60),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3675,(R (R Z7674 u24 24) u88 88),(R u14 Z256 14)⟩,⟨(R Z1170 u24 24),Z4813,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1960,Z5531,Z1960,Z1960⟩,⟨Z2746,Z6622,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z452 65),Z3998,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5198,Z1404,Z1404⟩,⟨(R Z2184 u108 108),(R Z5644 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6952 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4378,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5751 u60 60),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u128 Z3096 128),(R (R Z7203 u24 24) u88 88),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,(R Z7549 u108 108),(R u1 Z102 1)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z1826,Z5455,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6126,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3741,Z7745,(R Z294 u78 78)⟩,⟨Z1278,(R Z4835 u60 60),Z1278,Z1278⟩,⟨Z2041,(R (R Z5560 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u126 Z2777 126),(R Z6799 u108 108),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4036,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1440,Z5221,Z1440,Z1440⟩,⟨Z2229,Z5676,Z2229,Z2229⟩,⟨(R u126 Z2984 126),(R Z7002 u108 108),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5311 u60 60),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2457 u16 16),(R Z5776 u60 60),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3245 128),Z7249,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R (R (R Z7336 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z927,(R (R Z4523 u39 39) u103 103),Z927,Z927⟩,⟨Z1723,Z5376,Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R Z5815 u60 60),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3586,(R (R Z7638 u24 24) u88 88),(R Z165 u12 12)⟩,⟨(R u93 Z1083 93),Z4771,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R (R (R Z5485 u39 39) u60 60) u103 103),Z1857,Z1857⟩,⟨(R Z2654 u60 60),(R Z6422 u108 108),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z3825,(R Z7819 u108 108),(R Z348 u103 103)⟩,⟨Z1337,Z4861,Z1337,Z1337⟩,⟨(R Z2080 u103 103),Z5598,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2834 u103 103),Z6848,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z550,(R Z4242 u60 60),Z550,Z550⟩,⟨(R u93 Z1485 93),Z5248,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5710,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3030,Z7089,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,Z7499,(R u1 Z37 1)⟩,⟨Z970,(R (R Z4589 u39 39) u103 103),Z970,Z970⟩,⟨Z1758,Z5420,Z1758,Z1758⟩,⟨(R u49 Z2525 49),Z5843,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u1 Z195 1)⟩,⟨Z1139,Z4794,Z1139,Z1139⟩,⟨Z1936,(R (R Z5513 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2677,(R Z6506 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u80 Z388 80),Z3880,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1367,(R (R Z4882 u39 39) u103 103),Z1367,Z1367⟩,⟨Z2151,(R (R Z5625 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2872,(R (R Z6889 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z605 76),Z4332,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5267,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2326 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3049,Z7120,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,Z7522,(R u65 Z69 65)⟩,⟨Z997,(R (R Z4632 u39 39) u103 103),Z997,Z997⟩,⟨(R Z1813 u103 103),Z5439,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z5994,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z3710,(R (R Z7683 u24 24) u88 88),Z263⟩,⟨Z1191,Z4817,Z1191,Z1191⟩,⟨Z1964,Z5536,Z1964,Z1964⟩,⟨(R u126 Z2762 126),Z6723,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u14 Z466 14),Z4006,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1409,Z5204,Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z5653,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2942 u125 125),(R (R Z6971 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4391 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z5757,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u126 Z3196 126) 128),(R Z7208 u108 108),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R (R Z7568 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1031,Z4672,Z1031,Z1031⟩,⟨Z1830,Z5460,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6242,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3761,Z7770,(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),Z4840,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,(R (R Z5565 u39 39) u103 103),Z2046,Z2046⟩,⟨Z2783,(R (R Z6818 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z530,Z4048,Z530,Z530⟩,⟨(R u76 Z1445 76),(R (R Z5227 u39 39) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2233,(R (R Z5682 u39 39) u103 103),Z2233,Z2233⟩,⟨Z2988,Z7013,Z2988,Z2988⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4474,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5322,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5791 u39 39) u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7269,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z7340 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z932,Z4538,Z932,Z932⟩,⟨Z1732,(R (R Z5391 u39 39) u103 103),Z1732,Z1732⟩,⟨(R u113 Z2512 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3595,(R (R Z7644 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1101,(R (R Z4776 u39 39) u103 103),Z1101,Z1101⟩,⟨(R Z1866 u108 108),Z5490,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2663,(R (R Z6458 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R Z352 u103 103),Z3843,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1344,(R Z4865 u60 60),Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z5603,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2838 u103 103),Z6854,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z556,Z4254,Z556,Z556⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5716,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3034,Z7097,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R (R Z7504 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z980,Z4606,Z980,Z980⟩,⟨Z1762,Z5425,Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z5849,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R (R Z7664 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z4800,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,Z5520,Z1946,Z1946⟩,⟨Z2681,(R Z6542 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z397 80),Z3885,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1376,Z4890,Z1376,Z1376⟩,⟨Z2157,(R (R Z5631 u39 39) u103 103),Z2157,Z2157⟩,⟨(R u128 Z2880 128),Z6909,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4340 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5276,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z5737,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,Z7141,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z7528,Z88⟩,⟨Z1004,(R (R (R Z4638 u39 39) u60 60) u103 103),Z1004,Z1004⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6006,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,Z3725,(R Z7698 u108 108),Z270⟩,⟨(R Z1197 u88 88),(R Z4823 u60 60),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z5550,Z1969,Z1969⟩,⟨(R u126 Z2769 126),(R (R Z6752 u24 24) u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4016,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,Z5209,Z1413,Z1413⟩,⟨Z2196,Z5658,Z2196,Z2196⟩,⟨(R Z2970 u60 60),(R (R Z6977 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4418,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1582 93),Z5297,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u126 Z3202 126),Z7219,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R (R Z7572 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),(R Z4684 u60 60),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,(R Z5470 u60 60),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6258,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z305,Z3765,(R Z7776 u108 108),Z305⟩,⟨Z1307,Z4845,Z1307,Z1307⟩,⟨Z2050,Z5571,Z2050,Z2050⟩,⟨Z2796,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R Z535 u12 12),Z4204,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u76 Z1451 76),(R Z5232 u60 60),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2237 u108 108),Z5689,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2996,Z7039,Z2996,Z2996⟩⟩,⟨⟨Z883,Z4492,Z883,Z883⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5337 u60 60),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5797,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3296 128),Z7310,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,Z7371,(R u65 Z26 65)⟩,⟨Z941,Z4556,Z941,Z941⟩,⟨Z1737,Z5397,Z1737,Z1737⟩,⟨(R u113 Z2516 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z180,Z3615,(R (R Z7648 u24 24) u88 88),Z180⟩,⟨(R Z1117 u24 24),Z4783,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,(R Z5496 u60 60),Z1871,Z1871⟩,⟨Z2669,(R (R Z6474 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨Z1353,Z4872,Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z5608,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z6859,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4302 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1496 93),Z5258,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z5721,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z7101,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,(R (R Z7508 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z984,Z4620,Z984,Z984⟩,⟨(R Z1787 u39 39),Z5431,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2549 113),Z5856,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3663,(R (R (R Z7669 u24 24) u88 88) u108 108),Z244⟩,⟨Z1148,Z4806,Z1148,Z1148⟩,⟨Z1951,Z5526,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z6578,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z4900,Z1396,Z1396⟩,⟨Z2170,Z5639,Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4366,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5281,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z5743,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3087,(R Z7152 u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z7534,(R u1 Z92 1)⟩,⟨(R Z1011 u24 24),(R (R Z4647 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1822,Z5449,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6058,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z285,Z3732,Z7738,Z285⟩,⟨Z1254,Z4829,Z1254,Z1254⟩,⟨Z1974,Z5555,Z1974,Z1974⟩,⟨Z2773,(R Z6772 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u76 Z499 76),Z4024,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1424,Z5216,Z1424,Z1424⟩,⟨Z2205,(R (R Z5664 u39 39) u103 103),Z2205,Z2205⟩,⟨(R u126 Z2978 126),Z6984,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4437 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1593 93),Z5302,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3234 u64 64),(R (R Z7232 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R Z7581 u108 108),(R u65 Z130 65)⟩,⟨Z1042,(R Z4698 u60 60),Z1042,Z1042⟩,⟨Z1838,Z5476,Z1838,Z1838⟩,⟨Z2626,Z6286,Z2626,Z2626⟩⟩,⟨⟨Z321,Z3793,(R Z7798 u108 108),Z321⟩,⟨Z1321,Z4850,Z1321,Z1321⟩,⟨Z2069,Z5576,Z2069,Z2069⟩,⟨Z2809,(R (R Z6827 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u76 Z541 76),Z4212,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1456 76),Z5238,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2241,Z5698,Z2241,Z2241⟩,⟨Z3016,Z7054,Z3016,Z3016⟩⟩,⟨⟨Z906,(R Z4502 u60 60),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5355 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z5802,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7315,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3315 128),(R (R Z7333 u24 24) u88 88),(R u1 Z10 1)⟩,⟨Z923,Z4520,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5373,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z5810,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3581,(R (R Z7635 u24 24) u88 88),(R Z162 u12 12)⟩,⟨(R u93 Z1076 93),Z4768,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R (R Z5482 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2651,Z6410,Z2651,Z2651⟩⟩,⟨⟨Z340,Z3810,Z7804,Z340⟩,⟨Z1329,Z4858,Z1329,Z1329⟩,⟨Z2076,(R Z5585 u60 60),Z2076,Z2076⟩,⟨Z2822,Z6840,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z546 76),Z4228,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1474 29),(R Z5244 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2264 u12 12),(R Z5706 u60 60),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3026,Z7085,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R Z7494 u108 108),(R u65 Z34 65)⟩,⟨Z967,Z4568,Z967,Z967⟩,⟨Z1754,(R Z5412 u60 60),Z1754,Z1754⟩,⟨Z2522,(R (R Z5834 u39 39) u103 103),Z2522,Z2522⟩⟩,⟨⟨Z186,Z3632,(R (R Z7655 u24 24) u88 88),Z186⟩,⟨Z1128,Z4789,Z1128,Z1128⟩,⟨(R u109 Z1917 109),(R Z5503 u60 60),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2674,Z6494,Z2674,Z2674⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3866,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1358,(R (R Z4878 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2139,Z5621,Z2139,Z2139⟩,⟨(R u128 Z2868 128),(R Z6866 u108 108),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u76 Z599 76),Z4322,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5263,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2321 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3046,(R (R Z7110 u24 24) u88 88),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R Z7515 u108 108),(R u65 Z66 65)⟩,⟨Z991,(R (R Z4628 u39 39) u103 103),Z991,Z991⟩,⟨Z1801,Z5436,Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R Z5870 u60 60),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3689,(R (R Z7675 u24 24) u88 88),(R u14 Z258 14)⟩,⟨Z1186,Z4814,Z1186,Z1186⟩,⟨Z1961,Z5533,Z1961,Z1961⟩,⟨Z2750,(R Z6630 u108 108),Z2750,Z2750⟩⟩,⟨⟨Z455,Z4002,Z455,Z455⟩,⟨Z1406,Z5199,Z1406,Z1406⟩,⟨(R Z2185 u108 108),(R Z5647 u60 60),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),Z6957,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4382,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z5753 u39 39) u103 103),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨(R Z3102 u108 108),Z7204,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,(R Z7550 u108 108),(R u1 Z103 1)⟩,⟨Z1024,Z4660,Z1024,Z1024⟩,⟨Z1827,(R (R Z5456 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6182,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3756,(R Z7748 u108 108),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z4837,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,(R (R Z5561 u39 39) u103 103),Z2042,Z2042⟩,⟨(R u126 Z2778 126),(R (R Z6806 u24 24) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z512,(R Z4038 u60 60),Z512,Z512⟩,⟨Z1441,Z5223,Z1441,Z1441⟩,⟨Z2230,(R Z5677 u60 60),Z2230,Z2230⟩,⟨(R u126 Z2985 126),Z7003,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4468,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5316,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5783 u60 60),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3246 128),Z7257,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R (R Z7337 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z929,(R (R Z4524 u39 39) u103 103),Z929,Z929⟩,⟨Z1729,Z5383,Z1729,Z1729⟩,⟨(R u113 Z2509 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3587,(R (R Z7640 u24 24) u88 88),(R Z166 u12 12)⟩,⟨(R u93 Z1088 93),Z4772,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,(R (R Z5487 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2660,Z6442,Z2660,Z2660⟩⟩,⟨⟨(R Z349 u103 103),Z3826,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1341,Z4862,Z1341,Z1341⟩,⟨(R Z2081 u103 103),Z5599,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2835,(R Z6849 u108 108),Z2835,Z2835⟩⟩,⟨⟨Z551,(R Z4244 u60 60),Z551,Z551⟩,⟨(R u93 Z1486 93),Z5249,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z5711,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,Z7091,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R (R Z7501 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z971,(R (R Z4592 u39 39) u103 103),Z971,Z971⟩,⟨Z1759,Z5422,Z1759,Z1759⟩,⟨(R u49 Z2526 49),(R Z5844 u60 60),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R (R Z7661 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z1140,Z4795,Z1140,Z1140⟩,⟨Z1937,Z5514,Z1937,Z1937⟩,⟨Z2678,Z6526,Z2678,Z2678⟩⟩,⟨⟨(R u80 Z390 80),Z3881,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1368,Z4885,Z1368,Z1368⟩,⟨Z2152,(R (R Z5627 u39 39) u103 103),Z2152,Z2152⟩,⟨(R u128 Z2874 128),Z6890,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4334,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5733,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3050,Z7137,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3430,(R Z7524 u108 108),(R u65 Z70 65)⟩,⟨Z998,(R (R Z4634 u39 39) u103 103),Z998,Z998⟩,⟨(R Z1814 u103 103),(R Z5440 u60 60),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z5998,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3715,(R (R Z7685 u24 24) u88 88),(R u14 Z264 14)⟩,⟨Z1193,(R (R Z4818 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1966,Z5537,Z1966,Z1966⟩,⟨Z2763,(R (R Z6736 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z476 14),Z4008,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1410,(R Z5205 u60 60),Z1410,Z1410⟩,⟨Z2189,Z5654,Z2189,Z2189⟩,⟨Z2946,(R (R Z6974 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),Z4397,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),Z5293,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),(R Z5758 u60 60),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u126 Z3197 126) 128),Z7209,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R (R Z7569 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1035,Z4676,Z1035,Z1035⟩,⟨Z1831,(R Z5461 u60 60),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3762,Z7771,(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z4841 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,Z5566,Z2047,Z2047⟩,⟨Z2787,(R (R Z6819 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z531,Z4194,Z531,Z531⟩,⟨(R u76 Z1447 76),Z5228,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2234,(R (R Z5683 u39 39) u103 103),Z2234,Z2234⟩,⟨(R u126 Z2989 126),Z7014,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4483 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5324 u60 60),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2470 80),(R (R Z5792 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7307,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7341 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z933,(R Z4542 u60 60),Z933,Z933⟩,⟨Z1734,(R (R Z5393 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2513 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3596,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u76 Z176 76)⟩,⟨Z1102,Z4777,Z1102,Z1102⟩,⟨(R Z1868 u108 108),(R Z5491 u60 60),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2664,(R (R Z6462 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨Z1347,Z4867,Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z5604,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,(R Z6856 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z557,Z4274,Z557,Z557⟩,⟨(R u93 Z1491 93),Z5254,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),(R (R Z5717 u39 39) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3035,Z7098,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R (R (R Z7505 u24 24) u88 88) u108 108),(R u1 Z42 1)⟩,⟨Z981,Z4608,Z981,Z981⟩,⟨Z1763,Z5426,Z1763,Z1763⟩,⟨(R u49 Z2531 49),(R Z5851 u60 60),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R (R Z7665 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z4801,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,Z5521,Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3886,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1380,(R Z4891 u60 60),Z1380,Z1380⟩,⟨Z2158,Z5634,Z2158,Z2158⟩,⟨(R u128 Z2883 128),(R (R Z6920 u24 24) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4349,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5277 u39 39) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5739,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3082,(R Z7145 u108 108),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,Z7529,(R u1 Z89 1)⟩,⟨Z1005,(R (R (R Z4639 u39 39) u60 60) u103 103),Z1005,Z1005⟩,⟨Z1819,Z5445,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z6046,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z3726,(R Z7705 u108 108),Z276⟩,⟨(R Z1198 u88 88),Z4825,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,(R (R Z5551 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2770,Z6756,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4018 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨Z2197,Z5659,Z2197,Z2197⟩,⟨(R u126 Z2973 126),(R (R Z6978 u24 24) u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4422,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7227 u24 24) u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R (R Z7574 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1039,Z4692,Z1039,Z1039⟩,⟨Z1835,Z5472,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6262,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z3767,(R Z7778 u108 108),Z308⟩,⟨Z1309,(R Z4846 u60 60),Z1309,Z1309⟩,⟨(R Z2053 u39 39),Z5572,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2802,(R (R Z6823 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R Z536 u12 12),Z4206,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1453 76),Z5234,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2238 u108 108),(R Z5690 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,Z7040,Z2999,Z2999⟩⟩,⟨⟨Z894,Z4494,Z894,Z894⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5339,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5798,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3297 128),Z7311,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R (R Z7489 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z957,(R (R Z4557 u39 39) u103 103),Z957,Z957⟩,⟨Z1749,(R Z5400 u60 60),Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3617,(R (R Z7650 u24 24) u88 88),(R u76 Z181 76)⟩,⟨(R Z1118 u24 24),Z4785,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1880 45),Z5498,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2670,(R (R Z6478 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z366,Z3855,Z366,Z366⟩,⟨Z1354,(R Z4873 u60 60),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z5613,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z6860,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z593 76),Z4312,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5259,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2315 109),(R Z5722 u60 60),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z7103,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R (R Z7509 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z985,(R (R Z4621 u39 39) u103 103),Z985,Z985⟩,⟨(R Z1788 u39 39),Z5432,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),(R Z5857 u60 60),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3665,(R (R (R Z7670 u24 24) u88 88) u108 108),Z247⟩,⟨Z1164,Z4809,Z1164,Z1164⟩,⟨Z1953,Z5527,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z6602 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3984,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z4902 u60 60),Z1400,Z1400⟩,⟨Z2179,(R Z5640 u60 60),Z2179,Z2179⟩,⟨(R u49 Z2908 49),Z6948,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4368,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5282 u60 60),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z5744 u60 60),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3089 128),Z7174,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,Z7536,(R u1 Z99 1)⟩,⟨Z1017,(R (R Z4648 u39 39) u103 103),Z1017,Z1017⟩,⟨Z1823,Z5450,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6106,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z286,Z3733,Z7739,Z286⟩,⟨(R u29 Z1255 29),(R (R Z4830 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,(R Z5556 u60 60),Z1975,Z1975⟩,⟨(R u126 Z2774 126),(R (R Z6794 u24 24) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u76 Z500 76),Z4028,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5217,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2209,Z5666,Z2209,Z2209⟩,⟨(R u126 Z2979 126),Z6992,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4442,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1594 93),Z5303,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z5768,Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R (R Z7233 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z7588,Z139⟩,⟨(R u29 Z1044 29),Z4705,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,Z5477,Z1845,Z1845⟩,⟨Z2628,Z6350,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z3794,(R Z7799 u108 108),(R Z323 u39 39)⟩,⟨Z1322,(R (R Z4851 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2071,Z5577,Z2071,Z2071⟩,⟨(R Z2810 u39 39),Z6830,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z542 76),Z4216,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u76 Z1459 76),(R (R Z5239 u39 39) u103 103),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨Z2243,(R Z5699 u60 60),Z2243,Z2243⟩,⟨Z3018,(R (R Z7056 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z907,Z4510,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5358,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z5803,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7318,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33785 ok33785)
