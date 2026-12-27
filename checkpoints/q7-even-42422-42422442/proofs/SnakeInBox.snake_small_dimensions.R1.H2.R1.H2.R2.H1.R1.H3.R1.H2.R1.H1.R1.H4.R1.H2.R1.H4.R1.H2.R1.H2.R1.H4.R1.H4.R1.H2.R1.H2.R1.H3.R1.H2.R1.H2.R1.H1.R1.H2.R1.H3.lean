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
private def s34266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 7527028265980833103888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581245) (lf 9371909855430677545006) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 114360350015526) (lf 1892455) (lf 1892455))) (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 7379454321087469649950) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 134154378182736) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 954852741804097566) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 8265105202209998159902) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 82472499068936) (lf 1728595) (lf 1728595)) (lf 7852679253)) (node (node (lf 14429642887) (lf 918841539252813888) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 7527091331768779194412) (lf 12416639145) (lf 12416639145)) (node (lf 1843421) (lf 114358739402766) (lf 1843421) (lf 1843421)) (lf 2089153))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 7822203192758487072784) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 9371810779537410097204) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 1622086) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 846771849111306380) (lf 7084333437505344225310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324271)) (node (node (lf 1225023080250851336) (lf 819749701120606252) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857885867424759972) (lf 8264925063722461151272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 114358336749576) (lf 134705007206597) (lf 134705007206597)) (lf 8523800663)) (node (node (lf 101165137297544) (lf 13691805772) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564851) (lf 9371864818334892130348) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 8264961079325340647440) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 7379562420672666271798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 130857722298476) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140957189) (lf 819744752043212816) (lf 1140957189) (lf 1140957189)) (node (lf 131403384971431) (lf 7084369466302363254814) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (lf 1144045712696983726)) (node (node (lf 945853788350218387) (lf 1144008874291871788) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104703966975552176150) (lf 9371810772940340330536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 1146892) (lf 135804116164759) (lf 135804116164759)) (lf 1112522164304265398)) (node (node (lf 1302673) (lf 16107044931) (lf 1302673) (lf 1302673)) (node (lf 1548461) (lf 7896017207143898185774) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 130851950936086) (lf 1925349) (lf 1925349)) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962468516) (lf 116557896908816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 117659958689846) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 8781695115361749106744) (lf 15772246187) (lf 15772246187))) (node (node (lf 918813498284261508) (lf 1143993478645309456) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405331) (lf 109961766567966) (lf 3691405331) (lf 3691405331)) (node (lf 62127843385361) (lf 8265105231896812109908) (lf 62127843385361) (lf 62127843385361)) (lf 16175194321)) (node (node (lf 1237015) (lf 918841538447507508) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9372026945722454507560) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 134149814779916) (lf 1827037) (lf 1827037)) (lf 1941693)) (node (node (lf 29140078370853) (lf 6346391609265000529936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 8265042160611307880494) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 135250937036836) (lf 7047258181) (lf 7047258181)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8855193839290336739344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 7084369478396991160372) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 107764488110136) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 8855193846986918133790) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044945627757707400) (lf 9371864829330008408128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177901) (lf 134155988795496) (lf 16175177901) (lf 16175177901))) (node (node (lf 783705509597364358) (lf 1008913529518686238) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593222676) (lf 9371954882630858309662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 91268592222216) (lf 16309199059) (lf 16309199059)) (lf 13724904574675183108148)) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526441) (lf 9371765739143089799212) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 130851414065166) (lf 1826911) (lf 1826911)) (lf 1843393))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 6715425569931664982032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 8855355988668131672116) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 127557308317776) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 7895990176750040891422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 116561655005256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203907735787)) (node (node (lf 14026940559) (lf 900827139401121836) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 7527082322370501181480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 135249057988616) (lf 990909030104334484) (lf 990909030104334484)) (lf 69826975260759)) (node (node (lf 156136825651212) (lf 1080976073842098252) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548349) (lf 131952938975276) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 130851816718356) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 105562780467216) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 127008023044231) (lf 7896071254737473241142) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461608) (lf 107764488110136) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3020005381) (lf 900827137522073616) (lf 3020005381) (lf 3020005381)) (node (lf 131403384938639) (lf 7896026205547059920926) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 9371954907919625748556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489)) (node (node (lf 3556941829) (lf 864786796906020910) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669479) (lf 9371846801737359360040) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 134149814779916) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7986913337)) (node (node (lf 1843345) (lf 17047249022) (lf 1843345) (lf 1843345)) (node (lf 4362592287) (lf 7527091332868290822190) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 114359276273686) (lf 1925351) (lf 1925351)) (lf 3293463))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 139647641436176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 8265096208204882935862) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722712109) (lf 127556503011396) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 878296495940796446) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 7896125284738862252062) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 8855446079352376918102) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175145169)) (node (node (lf 47832447049751) (lf 1144013272338382900) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 7895990184446622285868) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 91268994875406) (lf 1827019) (lf 1827019)) (lf 1720444884563640382)) (node (node (lf 88255274378863047984037892) (lf 7084261372214724771856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 8855355985369596788782) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 108862657576996) (lf 7852564517) (lf 7852564517)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 7084324422609508073488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 7896026217641687826484) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 129754720993336) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520455) (lf 3252619) (lf 11342520455) (lf 11342520455)) (node (lf 11068532857727317475340) (lf 7084324430306089467934) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7181279307) (lf 131954281152576) (lf 7181279307) (lf 7181279307)) (lf 130307497500845)) (node (node (lf 1187857) (lf 1144021518340046878) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 7084324435803647606824) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 127552476479496) (lf 16309182611) (lf 16309182611)) (lf 16443547861)) (node (node (lf 118209782145159) (lf 1008911880586788928) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 90169885884436) (lf 8523604055) (lf 8523604055)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 7822230214356251344912) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 123157382692916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161865) (lf 1900648) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476787339) (lf 878294295977984016) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 6715425577628246376478) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 8855446071655795523656) (lf 130305886871749) (lf 130305886871749)) (lf 140203907735727)) (node (node (lf 14026940553) (lf 954857689941966892) (lf 14026940553) (lf 14026940553)) (node (lf 65424767508519) (lf 7527091329569755938856) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 81373255860236) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 135805995245751)) (node (node (lf 1288081172555022350) (lf 14227767363) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4094074925) (lf 8265105209906579554348) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 9076536757075279380502) (lf 1843423) (lf 1843423)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 7527172381168909221904) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 109963377180726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992018976014504) (lf 8707800052675719594040) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95117487743115) (lf 9664225296) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 7379562407478526738462) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 131955623329876) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792662171728)) (node (node (lf 12147925139) (lf 963865983540641827) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 117659019165736) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553853078) (lf 9076626823570268815372) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1693418338862825528)) (node (node (lf 319523) (lf 1144031966183538774) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 8264961095818015064110) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 134150485868566) (lf 1990891) (lf 1990891)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 7181033515) (lf 8855401004873196158992) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 8855446061760190873654) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429734148749317144652) (lf 127556637229126) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 25839664226311) (lf 878301993499017246) (lf 25839664226311) (lf 25839664226311)) (node (lf 16308920467) (lf 116558836432926) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579089) (lf 76974940848136) (lf 132505178579089) (lf 132505178579089)) (lf 16577896691)) (node (node (lf 10256777044239291965446) (lf 12214362166) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362543157) (lf 7084360466799689891884) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 127552879132686) (lf 6510321749) (lf 6510321749)) (lf 17114783983)) (node (node (lf 95119098552453) (lf 8855148803294062952464) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 114360350015526) (lf 15638241477) (lf 15638241477)) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 6715398548333900709904) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 105565196386356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 114362363281476) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 3539321) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 8264916051025648255006) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 8855392024062220468288) (lf 15772246155) (lf 15772246155)) (lf 69826572574827)) (node (node (lf 44531361882121) (lf 878297596391964716) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 7895981175048344272936) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 101164197019656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2023543)) (node (node (lf 1515671) (lf 918844288233209928) (lf 1515671) (lf 1515671)) (node (lf 1414164371881738282) (lf 8265042159511796252716) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 17114603743) (lf 1212436) (lf 17114603743) (lf 17114603743)) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 7379517363785671557136) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 2015350) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 878297594512916496) (lf 1155085) (lf 1155085)) (node (lf 11142328842320922066958) (lf 7896017198347805163550) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 131955086458956) (lf 114912724033677) (lf 114912724033677)) (lf 9372026984762366017710)) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 7379562412976084877352) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 91268860657676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 135805189939383)) (node (node (lf 10671546511) (lf 15033720928) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 9371954890327439704108) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 101165136543766) (lf 876645) (lf 876645)) (lf 3490065))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 112159850332176) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 130854232637496) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 1008895936393117712) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 139652339056726) (lf 53331750395921) (lf 53331750395921)) (lf 16175194349)) (node (node (lf 14295408773) (lf 1144009973803499566) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 8265096200508301541416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 9002947933666353479692) (lf 761931) (lf 761931)) (lf 2007277)) (node (node (lf 1368227) (lf 1144037461594194016) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 7822284274044454305838) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819)) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 6420223629252828135454) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 109964048269376) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 135253218738246) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961376916589078724614) (lf 918841536971112478) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 139648580960286) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080978823225868432) (lf 78074452492296) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16577880243)) (node (node (lf 10671546503) (lf 1080971125167358006) (lf 10671546503) (lf 10671546503)) (node (lf 101717107974313) (lf 8264952087519248678956) (lf 101717107974313) (lf 101717107974313)) (node (lf 761941) (lf 7674674275065304383502) (lf 761941) (lf 761941)) (lf 17114718399)) (node (node (lf 99517413499013) (lf 6641584550441164013584) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028280) (lf 8855392014166615818286) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 135251071254566) (lf 15906676901) (lf 15906676901)) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 92368640737296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581241) (lf 8855446057362144362542) (lf 1581241) (lf 1581241)) (node (lf 7449944167) (lf 127554489745446) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740061023700435124228) (lf 3342703) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 7527028273677414498334) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 7896125303430559924288) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177957) (lf 135253889826896) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938911367) (lf 963859941058854942) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 8855401012569777553438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 90169080578056) (lf 5839167571) (lf 5839167571)) (lf 7852679221)) (node (node (lf 14429905047) (lf 12885426211) (lf 14429905047) (lf 14429905047)) (node (lf 106115288703145) (lf 100067101294636) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832804045) (lf 9076734911060837531662) (lf 14832804045) (lf 14832804045)) (lf 17114734817))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 7895990169053459496976) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 109963242962996) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 130855172161606) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490266249) (lf 3383707) (lf 13490266249) (lf 13490266249)) (node (lf 1062952877763674276) (lf 7527055295275178770462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162573) (lf 9372026958916594040896) (lf 59928820162573) (lf 59928820162573)) (lf 69826438291503)) (node (node (lf 1225023080250834952) (lf 878301994438541356) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857885867424759956) (lf 9371729708147047514152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 9076734907762302648328) (lf 121510330671253) (lf 121510330671253)) (lf 8523800631)) (node (node (lf 156134677839884) (lf 1008918473160097859) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 114359142055956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 8855256889685120040976) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 7527136373262611120182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 135255768875116) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3020038157) (lf 819734301515366416) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971407) (lf 7379517371482252951582) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 8855401037858544992332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385)) (node (node (lf 1220629) (lf 1144021519279570988) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 7527172394363048755240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 127552744914956) (lf 135804653068487) (lf 135804653068487)) (lf 1144050110474928310)) (node (node (lf 1581215) (lf 16107724912) (lf 1581215) (lf 1581215)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 135249997512726) (lf 1990885) (lf 1990885)) (lf 3162391))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 1044928033423917192) (lf 117657408552976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 123157516910646) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458493610) (lf 8781713129760258621496) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828891648401546) (lf 1144003925214478352) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7717969971) (lf 9371846796239801221150) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192721) (lf 8855446078252865290324) (lf 62128917192721) (lf 62128917192721)) (lf 16175177961)) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 6715398563727063498796) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 81373390077966) (lf 1810643) (lf 1810643)) (lf 134156258083004)) (node (node (lf 55528357437477) (lf 6420178585559972954128) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819292319) (lf 112161863598126) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 101166076067876) (lf 7047258149) (lf 7047258149)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9371702673355143708688) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7379517383576880857140) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 114361557975096) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205152083120300038) (lf 3359091) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 9371702681051725103134) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 116561118134336) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057627309) (lf 135255500439656) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783713206245908618) (lf 1080971123556745246) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 9372026940224896368670) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 101164197019656) (lf 14295916691) (lf 14295916691)) (lf 16443662549)) (node (node (lf 100615985488007) (lf 954868685058244672) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992488) (lf 7379562415175108132908) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338135) (lf 82473304375316) (lf 6510338135) (lf 6510338135)) (lf 139654084690112))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 9371864822732938641460) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584161895) (lf 129756331606096) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 8264925058224903012382) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827885064449117683724) (lf 123158724870216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507192090799)) (node (node (lf 9731940489) (lf 11544059948) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8264952085320225423400) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 78074720927756) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69826975031351)) (node (node (lf 1279072875734794252) (lf 1144026466477916236) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362575925) (lf 139649520484396) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 134150351650836) (lf 193520556818512) (lf 193520556818512)) (lf 3260681))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 7822284257551779889168) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1035945575462789314) (lf 8265006136212335362102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8855486620552901755048) (lf 108863999754296) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167489029) (lf 918823943845543952) (lf 5167489029) (lf 5167489029)) (node (lf 131404458745999) (lf 8264961087021922041886) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 9372026965513663807564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695761)) (node (node (lf 5704425477) (lf 918829992434565166) (lf 5704425477) (lf 5704425477)) (node (lf 100617327796375) (lf 8265060171711282511912) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 135249326424076) (lf 999917328870719638) (lf 999917328870719638)) (lf 7986815033)) (node (node (lf 1843393) (lf 1008922875703066708) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 100067235512366) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 127553416003606) (lf 1990887) (lf 1990887)) (lf 3375389))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 8855391997673941401616) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 8855392018564662329398) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129722662989) (lf 129755526299716) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 17043571204107) (lf 878297595452440606) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308936883) (lf 8265060166213724373022) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 9371954913417183887446) (lf 123709085556937) (lf 123709085556937)) (lf 1085498367919587536)) (node (node (lf 10256777031044682629126) (lf 864791188308672547) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362543159) (lf 8264925065921484406828) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 101164599672846) (lf 1728715) (lf 1728715)) (lf 1720444884563509310)) (node (node (lf 88255274414891845003001860) (lf 7526983229984559317008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 9371864819434403758126) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 127554355527716) (lf 6778560549) (lf 6778560549)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 94567664025616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 130854232637496) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 3424633) (lf 13490004103) (lf 13490004103)) (node (lf 11068532865973856059404) (lf 7527046288075924013086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12175328511995280900106) (lf 139650862661696) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 15906480301)) (node (node (lf 9346855575561) (lf 783718705078321192) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 7379472340983537303592) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 130851011411976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443547829)) (node (node (lf 7896026205551422750854) (lf 1080969474624847936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 8265006130714777223212) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 91269397528596) (lf 6376054815) (lf 6376054815)) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 8855247882485865283600) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 131953475846196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161833) (lf 1933420) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624270987) (lf 774698303698001936) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 7084360459103108497438) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231)) (node (node (lf 936828446616682632) (lf 963864889196724268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 100066832859176) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 81373255860236) (lf 1761367) (lf 1761367)) (lf 140204310323415)) (node (node (lf 1288081174635470870) (lf 14362001475) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 499765) (lf 8855401020266358947884) (lf 499765) (lf 499765)) (node (lf 15101305041) (lf 91269531746326) (lf 15101305041) (lf 15101305041)) (lf 3375377))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 109960827043856) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 9371846809433940754486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8781587028970692018232) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 13087408144) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 7527136360068471586846) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418185) (lf 139652204838996) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792662138960)) (node (node (lf 14295408787) (lf 1008901980485435427) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 123156577386536) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 107761535320076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206716105818168)) (node (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 9371765740242601426990) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 135249997512726) (lf 1925315) (lf 1925315)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 9371954874934276915216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 9371954895824997842998) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 129755660517446) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603766799) (lf 864780749256523806) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 117658348077086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178546321) (lf 6789032397843495747592) (lf 132505178546321) (lf 132505178546321)) (lf 16443662547)) (node (node (lf 10671546515) (lf 954863187500105782) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 7527082324569524437036) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 130851414065166) (lf 6510321741) (lf 6510321741)) (lf 17114783967)) (node (node (lf 125905692598437) (lf 9371657637358869921808) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1359910) (lf 15638241445) (lf 15638241445)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 7084333429808762830864) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1605700) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 8855211861385427648542) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 9371900858127027437632) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856929839)) (node (node (lf 1224988445433233416) (lf 810742494416699427) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460773) (lf 8264916056523206393896) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 9076626821371245559816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8523800691)) (node (node (lf 1220745) (lf 13423370312) (lf 1220745) (lf 1220745)) (node (lf 1564861) (lf 9371846803936382615596) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 127553281785876) (lf 17114587351) (lf 17114587351)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 7527091316375616405520) (lf 57728185999399) (lf 57728185999399)) (node (lf 56630687899719) (lf 8855401024664405458996) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404841) (lf 129757942218856) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140957195) (lf 810737552788455440) (lf 1140957195) (lf 1140957195)) (node (lf 11142328850567594852366) (lf 8264952079822667284510) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960662733) (lf 139651667968076) (lf 130306960662733) (lf 130306960662733)) (lf 1080995317913796782)) (node (node (lf 14161191059) (lf 1080958479508570156) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 7527136365566029725736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 91268860657676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1144050111280365782)) (node (node (lf 12819095695) (lf 15033172035) (lf 12819095695) (lf 12819095695)) (node (lf 1581245) (lf 9372026947921477763116) (lf 1581245) (lf 1581245)) (node (lf 843811) (lf 114359276273686) (lf 843811) (lf 843811)) (lf 3522833))) (node (node (node (lf 1543626759) (lf 3490139) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 8265060158517142978576) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 8855355989767643299894) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 134152767569976) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 1080943082922598416) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 131956428636256) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107217)) (node (node (lf 14295670933) (lf 1144021519413788718) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 8265105207707556298792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 9076734909961325903884) (lf 778323) (lf 778323)) (lf 2007261)) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 114360215797796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 6641584558137745408030) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 127557308317776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448974183116652550) (lf 10940039198) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 7896161313535881281566) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653840) (lf 6789041405042750504968) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16309182643)) (node (node (lf 12282224791) (lf 900825489529700416) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 8855247897879028072492) (lf 12416639157) (lf 12416639157)) (node (lf 761933) (lf 101164599672846) (lf 761933) (lf 761933)) (lf 1148553160883421374)) (node (node (lf 125906229502117) (lf 6715371526736136437776) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223011896) (lf 9371900848231422787630) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 101166210285606) (lf 16443547845) (lf 16443547845)) (lf 3391789))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 7822176171160722800656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 129753513033766) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 3375473) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 92369580261406) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747652) (lf 8265060184905422045248) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057823917) (lf 129757942218856) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6420178585566483398790) (lf 963877533244899358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 9371909846634584522782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 90169080578056) (lf 7718215763) (lf 7718215763)) (lf 7852564533)) (node (node (lf 100615985488019) (lf 12886237248) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 7896026213243641315372) (lf 12953526453) (lf 12953526453)) (node (lf 1810645) (lf 127552879132686) (lf 1810645) (lf 1810645)) (lf 1974497))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 8855220860888101011472) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 112162266251316) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 135253218738246) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062944631225090188) (lf 95668115193886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 112163608428616) (lf 59928551661581) (lf 59928551661581)) (lf 13503521126143666995246)) (node (node (lf 79724190736521) (lf 864785690750451747) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 6715425583125804515368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 127552476479496) (lf 134704470204565) (lf 134704470204565)) (lf 7986798679)) (node (node (lf 156136825323532) (lf 1008918479804039244) (lf 156136825323532) (lf 156136825323532)) (node (lf 1466539) (lf 117659287601196) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 127553281785876) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 9371765723749927010320) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023060679) (lf 105565330604086) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 134156391448686) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5167521805) (lf 864780748316999696) (lf 5167521805) (lf 5167521805)) (node (lf 105015105872015) (lf 7527091324072197799966) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 9371909871923351961676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946281)) (node (node (lf 3556941843) (lf 819750793317302307) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957927) (lf 109962437656616) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 129751768203276) (lf 122609976533143) (lf 122609976533143)) (lf 9372058511608756486326)) (node (node (lf 1843359) (lf 17046986878) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 9371756733043346669614) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 101165136543766) (lf 1876163) (lf 1876163)) (lf 3211543))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 123154966773776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 131953610063926) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 1144021517400522768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 112160789856286) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078755400) (lf 9371954912317672259668) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507057856721)) (node (node (lf 47830836371475) (lf 954862087988478004) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813353) (lf 7084333445201925619756) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 82472901722126) (lf 1810635) (lf 1810635)) (lf 2089087)) (node (node (lf 29140078338053) (lf 6641539514444890226704) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325175) (lf 7896125293534955274286) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 6641602564839673528336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 7527091336166825705524) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1507384) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152083120300036) (lf 3391859) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11068316684945203691532) (lf 6641602572536254922782) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249731208) (lf 117660629778496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676941) (lf 130857722298476) (lf 15906676941) (lf 15906676941))) (node (node (lf 783713206245908614) (lf 1144001175226703902) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025331) (lf 6641602578033813061672) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 114358336749576) (lf 16309215443) (lf 16309215443)) (lf 16443662517)) (node (node (lf 118208171532423) (lf 963875879145439267) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 82473304375316) (lf 8523620447) (lf 8523620447)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 7527082309176361648144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 116560312827956) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161893) (lf 130855843250256) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476770955) (lf 734173610343907344) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 131954818023496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140203907735783)) (node (node (lf 114908697043081) (lf 11543273516) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 7084369471799921393704) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098995421161226388) (lf 6789041407241773760524) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310421719)) (node (node (lf 1302559) (lf 1144026468625399884) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 90170020102166) (lf 193520556802128) (lf 193520556802128)) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 8265006115321614434320) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 963880284776317062) (lf 8855301946572114755638) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 114361557975096) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5167751181) (lf 918841536031588368) (lf 5167751181) (lf 5167751181)) (node (lf 855780147877691534) (lf 8855256897381701435422) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 117661971955796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510992464)) (node (node (lf 5704687637) (lf 11678277678) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418983) (lf 9371864816135868874792) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 7674674273965792755724) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7852597305)) (node (node (lf 123158188507280) (lf 1008922877850550356) (lf 123158188507280) (lf 123158188507280)) (node (lf 4228309039) (lf 7822239238048180518958) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 129752439291926) (lf 1892547) (lf 1892547)) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 9371900831738748370960) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077023240) (lf 8265105215404137693238) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129722662957) (lf 134153572876356) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 25839664226315) (lf 810737553727979550) (lf 25839664226315) (lf 25839664226315)) (node (lf 12282388627) (lf 8855355976573503766558) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 9372026971011221946454) (lf 132505178579145) (lf 132505178579145)) (lf 7986913395)) (node (node (lf 10256777044239291965458) (lf 864791194952532022) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3825655849) (lf 9371729710346070769708) (lf 3825655849) (lf 3825655849)) (node (lf 122060556353738) (lf 114358739402766) (lf 122060556353738) (lf 122060556353738)) (lf 1720444884026638398)) (node (node (lf 88255274414894044026257412) (lf 86871082516496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588483047582) (lf 116559910174766) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 129753378816036) (lf 15906709733) (lf 15906709733)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 7822194185559232315408) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 134152767569976) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 11068532865973856010252) (lf 94568603549726) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 7896161332227578953792) (lf 15772262603) (lf 15772262603)) (lf 8855504637150434525356)) (node (node (lf 44531361898509) (lf 11275624488) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 94569274638376) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 135249057988616) (lf 1744981) (lf 1744981)) (lf 16443416757)) (node (node (lf 1237141) (lf 1144019866924613667) (lf 1237141) (lf 1237141)) (node (lf 516139) (lf 9371810775139363586092) (lf 516139) (lf 516139)) (node (lf 8523603999) (lf 91269397528596) (lf 8523603999) (lf 8523603999)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 9371756716550672252944) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 139650057355316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047028777) (lf 1949806) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624500363) (lf 774708755769425936) (lf 13624500363) (lf 13624500363)) (node (lf 11142112669538808283150) (lf 7527082316872943042590) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871693) (lf 117661435084876) (lf 130305886871693) (lf 130305886871693)) (lf 140203773452463)) (node (node (lf 1543675923) (lf 1008900880973791267) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 8264961092519480180776) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 82472767504396) (lf 65426781003799) (lf 65426781003799)) (lf 140204310323383)) (node (node (lf 1288081174635470862) (lf 14362894422) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 499757) (lf 9371909854331165917228) (lf 499757) (lf 499757)) (node (lf 1843421) (lf 6789149499130388987926) (lf 1843421) (lf 1843421)) (lf 3408145))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 8855337954478412857360) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535279146) (lf 127555697705016) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835723) (lf 954852740864573456) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 105563719991326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 123159664394326) (lf 44535388905489) (lf 44535388905489)) (lf 1657386792527921232)) (node (node (lf 117110136283283) (lf 1008913530592428078) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 131952670539816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 108861046964236) (lf 778333) (lf 778333)) (lf 206716105719864)) (node (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 7379562416274619760686) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 91270471270436) (lf 1925283) (lf 1925283)) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 9372026932528314974224) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 9372026953419035902006) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749316948012) (lf 130855172161606) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 25840603750411) (lf 878307491057238046) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 76974940848136) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443662515)) (node (node (lf 12282159251) (lf 1008906378532012067) (lf 12282159251) (lf 12282159251)) (node (lf 4362543145) (lf 98967589650476) (lf 4362543145) (lf 4362543145)) (node (lf 794717) (lf 135249460641806) (lf 794717) (lf 794717)) (lf 17114783935)) (node (node (lf 99517145063557) (lf 6346436645261274316816) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 139649654702126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413)) (lf 3457321)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 7527055287578597376016) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 7896071253637961613364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 130855037943876) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342585993) (lf 3219847) (lf 11342585993) (lf 11342585993)) (node (lf 130304812884133) (lf 9371720695450234617886) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 8855401031261475225664) (lf 1679437) (lf 1679437)) (lf 62129856897071)) (node (node (lf 10035389073414974177288) (lf 810742501865848876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 9371720700947792756776) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 107761266884616) (lf 134704470319301) (lf 134704470319301)) (lf 7986896983)) (node (node (lf 1515669) (lf 1080973874818842696) (lf 1515669) (lf 1515669)) (node (lf 1548467) (lf 112161729380396) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 135249863294996) (lf 14967038111) (lf 14967038111)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 100065222246416) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027664485213765386246) (lf 9371909858729212428340) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608430249) (lf 130857453863016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3020005387) (lf 810727102260609040) (lf 3020005387) (lf 3020005387)) (node (lf 11142328850567594819598) (lf 8855247890182446678046) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 8265096220299510841420) (lf 130306960629957) (lf 130306960629957)) (lf 1144046262788374702)) (node (node (lf 14161207443) (lf 1080971124496269356) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 105564391079976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 101164465455116) (lf 135804116164807) (lf 135804116164807)) (lf 1144050111280365750)) (node (node (lf 14966579343) (lf 15033983072) (lf 14966579343) (lf 14966579343)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1228822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160329) (lf 8855355968876922372112) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 9371864823832450269238) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 135252279214136) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 1080953530431176720) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 8855301933377975222302) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 139653010145376) (lf 62128917192777) (lf 62128917192777)) (lf 16175194345)) (node (node (lf 117110136283269) (lf 819754099167117364) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 8855446054063609479208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 127552744914956) (lf 778315) (lf 778315)) (lf 2007229)) (node (node (lf 1466531) (lf 1144046259834699888) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 9371810776238875213870) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1343524) (lf 1876069) (lf 1876069)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 6715371534432717832222) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 129756331606096) (lf 15906726093) (lf 15906726093))) (node (node (lf 96216999387275) (lf 10603749406) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 8265096195010743402526) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898621072) (lf 9076437670186895654920) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1108019665060905138)) (node (node (lf 14429708439) (lf 900827140743299136) (lf 14429708439) (lf 14429708439)) (node (lf 106115288719529) (lf 9371756731943835041836) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305045) (lf 9002839848374808018958) (lf 15101305045) (lf 15101305045)) (lf 2089201)) (node (node (lf 125905692565637) (lf 7084306408210998558736) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575609) (lf 8265105211006091182126) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 9076626837863919976486) (lf 16443547813) (lf 16443547813)) (lf 3457325))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 8264898028930557345808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 9372026949020989390894) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 130853024677926) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 8264898036627138740254) (lf 59926403964965) (lf 59926403964965)) (node (lf 936859236700815496) (lf 8855355995265201438784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177933) (lf 130857453863016) (lf 16175177933) (lf 16175177933))) (node (node (lf 711647915559436422) (lf 1008895937332641822) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 8855446048566051340318) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 91268592222216) (lf 14430150867) (lf 14430150867)) (lf 7852433461)) (node (node (lf 118208171532435) (lf 12885450816) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 8264961094718503436332) (lf 12416622761) (lf 12416622761)) (node (lf 1810637) (lf 129751902421006) (lf 1810637) (lf 1810637)) (lf 1974465))) (node (node (node (lf 1089541) (lf 3506497) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 9371729694952907980816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 8265060178308352278580) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 1704016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 7822203200455068467230) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13503584176538450182190)) (node (node (lf 9731956877) (lf 864785697394393132) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 7084360464600666636328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 129751499767816) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7986667575)) (node (node (lf 156136825651220) (lf 1080976071694614604) (lf 156136825651220) (lf 156136825651220)) (node (lf 104466222563498) (lf 123156845821996) (lf 104466222563498) (lf 104466222563498)) (node (lf 193520556818524) (lf 129752305074196) (lf 193520556818524) (lf 193520556818524)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 10920724715757726105608) (lf 7527136352371890192400) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 118210990497927) (lf 7822284278442500816950) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 135255903092846) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217707533) (lf 878307490117713936) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746023) (lf 100066161770526) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946257)) (node (node (lf 5704425491) (lf 819750800632234030) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 8265042157312772997160) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 130851279847436) (lf 135804116066455) (lf 135804116066455)) (lf 7986913385)) (node (node (lf 1581201) (lf 17046683715) (lf 1581201) (lf 1581201)) (node (lf 4362592303) (lf 7084369475098456277038) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 108861718052886) (lf 1876131) (lf 1876131)) (lf 3277079))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 131951059927056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 139650191573046) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712141) (lf 114362363281476) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828891648401540) (lf 774708756708950046) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282405043) (lf 7822338308443889827870) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 9372026969911710318676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16175177937)) (node (node (lf 30238650327047) (lf 1008905283517022260) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655861) (lf 95669054717996) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 91268994875406) (lf 1827027) (lf 1827027)) (lf 1720444884563640414)) (node (node (lf 55528894341157) (lf 6715326490739862650896) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 8265060175009817395246) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 9076626836764408348708) (lf 7315693605) (lf 7315693605)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 6715389541134645952528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 100067638165556) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 127555697705016) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907719) (lf 3277173) (lf 9731907719) (lf 9731907719)) (node (lf 11068532865973856059428) (lf 6715389548831227346974) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 135256305746036) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206178758790) (lf 1144003926154002462) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 6715389554328785485864) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1114120) (lf 14430134419) (lf 14430134419)) (lf 134706483601589)) (node (node (lf 118209782210711) (lf 963875884313002048) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 105564659515436) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 90169885884436) (lf 6510338079) (lf 6510338079)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 98965710602256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 117659824472116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258153) (lf 135253889826896) (lf 7047258153) (lf 7047258153))) (node (node (lf 13624254603) (lf 878288798419763216) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 9371729702649489375262) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 139651399532616) (lf 114912724082885) (lf 114912724082885)) (lf 132507192058031)) (node (node (lf 14026940557) (lf 13087637548) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 7379517376979811090472) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 9076437672385918910476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310421687)) (node (node (lf 1288063580368977934) (lf 14227767331) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 532541) (lf 9371900847131911159852) (lf 532541) (lf 532541)) (node (lf 15101321425) (lf 90170020102166) (lf 15101321425) (lf 15101321425)) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 9371810759746200797200) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 9371810780636921724982) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110232232) (lf 8560226100085774745656) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 9371765731446508404766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (lf 1657386792662171752)) (node (node (lf 10182981059645083369476) (lf 13087653934) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 116559507521576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 8707691942095406694412) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 206716105818216)) (node (node (lf 303139) (lf 1008923975214694486) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 130851950936086) (lf 1892515) (lf 1892515)) (lf 3440925))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 3020251147) (lf 8265105194513416765456) (lf 3020251147) (lf 3020251147)) (node (lf 12101532530700077006856) (lf 8855401025763917086774) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129722466349) (lf 114362497499206) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204103) (lf 819744752982736926) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308953267) (lf 9371864810638310735902) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 9372026976508780085344) (lf 114912724066449) (lf 114912724066449)) (lf 13651122103080490516530)) (node (node (lf 10256777044238822162438) (lf 12215148598) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953542185) (lf 6715425585324827770924) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 1163278) (lf 1810525) (lf 1810525)) (lf 14093884494345342271550)) (node (node (lf 99517413531813) (lf 7822131135164449013776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645)) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 9371720687753653223440) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 135252279214136) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 7895981169550786134046) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 8265096213702441074752) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 44531361898505) (lf 783720904101576748) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 7822194198753371848744) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 7674674271766769500168) (lf 64327135043605) (lf 64327135043605)) (lf 1103514964915290292)) (node (node (lf 1237129) (lf 1144019869408149568) (lf 1237129) (lf 1237129)) (node (lf 417835) (lf 109962706092076) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 101165002326036) (lf 15101321431) (lf 15101321431)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 7084369458605781860368) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 8265096207105371308084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 1998964) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 909820592747806859) (lf 878296495001272336) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142328850567594852390) (lf 98966650126366) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 123158993305676) (lf 130306155323589) (lf 130306155323589)) (lf 1144046262788374758)) (node (node (lf 3422740499) (lf 1008900885470511148) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258007) (lf 8855256902879259574312) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 90169349013516) (lf 65426780905495) (lf 65426780905495)) (lf 140204310192311)) (node (node (lf 10551960982613777367054) (lf 15033172003) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559221) (lf 8855446056262632734764) (lf 12953559221) (lf 12953559221)) (node (lf 1843409) (lf 91269531746326) (lf 1843409) (lf 1843409)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 9371846788543219826704) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 7896125297933001785398) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 129754720993336) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 963859940119330832) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 7822284265248361283614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107241)) (node (node (lf 12147925125) (lf 1080959579020197934) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 139649252048936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 114358605185036) (lf 761939) (lf 761939)) (lf 206715971502136)) (node (node (lf 1351843) (lf 1144037459110920227) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 105564793733166) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 91270471270436) (lf 1990851) (lf 1990851)) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3359083) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 6346436652957855711262) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 7527172407557188288576) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429734148748914294828) (lf 134153707094086) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 25840603750407) (lf 900827138461597726) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579237) (lf 131951999451166) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229187940496) (lf 9076428662987640897544) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577880275)) (node (node (lf 14429642899) (lf 1008906383028650038) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719541) (lf 7896017206044386557996) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 7231952417295469838350) (lf 6241820749) (lf 6241820749)) (lf 17114718431)) (node (node (lf 125906229469349) (lf 6420223621556246741008) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028284) (lf 8265096203806836424750) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 134151559610406) (lf 15906676933) (lf 15906676933)) (lf 3309867)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 95667175669776) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 8265006135112823734324) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 114362497499206) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 6715398556030482104350) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 9371909865326282195008) (lf 59928820162629) (lf 59928820162629)) (lf 69826572574767)) (node (node (lf 1225023080250851340) (lf 878300894926897196) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 6936804533563976614036) (lf 95668786282536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 108860778528776) (lf 117112149942421) (lf 117112149942421)) (lf 7986896951)) (node (node (lf 1515657) (lf 13690830915) (lf 1515657) (lf 1515657)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 101165002326036) (lf 17114587295) (lf 17114587295)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 7822239221555506102288) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 9371954894725486215220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388489) (lf 134155988795496) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167489035) (lf 819734300642795536) (lf 5167489035) (lf 5167489035)) (node (lf 96218744414351) (lf 9371756724247253647390) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 9371900864724097204300) (lf 121509793800333) (lf 121509793800333)) (lf 1144046262788341934)) (node (node (lf 14161436819) (lf 1144008871808172067) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8265006128515753967656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 114358605185036) (lf 118211661586583) (lf 118211661586583)) (lf 1144050111280234678)) (node (node (lf 999903581552427150) (lf 16107462768) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548469) (lf 98967723868206) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 129752439291926) (lf 1892581) (lf 1892581)) (lf 3195157))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 828755251310133384) (lf 9371864802941729341456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 116560447045686) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 8707908139066776682552) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 1080971122617221136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7717953587) (lf 9371810767442782191646) (lf 7717953587) (lf 7717953587)) (node (lf 53331750363153) (lf 139654083887216) (lf 53331750363153) (lf 53331750363153)) (lf 132507192074449)) (node (node (lf 954862087049461892) (lf 864790095440904244) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 9371954888128416448552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154291384394) (lf 129751768203276) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 1941725)) (node (node (lf 1351717) (lf 6198817656675055681552) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 109962840309806) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437)) (lf 3490079))) (node (node (node (lf 40134925950983) (lf 3211631) (lf 40134925950983) (lf 40134925950983)) (node (lf 15771984011) (lf 7084306415907579953182) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 112163071557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 130855843250256) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 9371900839435329765406) (lf 64325255864341) (lf 64325255864341)) (node (lf 8855446076609772716176) (lf 82472499068936) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2007157)) (node (node (lf 12282159239) (lf 918839882200645667) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 108861181181966) (lf 15101305037) (lf 15101305037)) (lf 2089185)) (node (node (lf 125906229436549) (lf 7379454313390888255504) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581247) (lf 8855401021365870575662) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 108862791794726) (lf 15369543845) (lf 15369543845)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p34266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228c40983988f571f1c44087aa9f8f185c7e34fdf8de21cea7eec2ff0a2e053a21ec40708793d5e2e886ba889f103c30b847b089d3bfe0ec8efe8a6307647ab452d8a5a158c2984435881a10d27edc6150c913f662b585690a913f5e1d282cc9fab05bc41687c391361f0a7e7c40d008e3f3a7e9c6530ce53f4609a816e9f9f13042194fcd897e12cc2b64fc78be23f1a7e5c53d0ad93f2602180e0869b0d341a883a690db227443685bc845b0764116408d8c2e11cc2f8864c8117195c34a4001811600040464fc788e6191a1a4c34904593f1632b86ba9f871ee43ec4fc184fa0e9a307c1d10c1e0ce41084fbf83a218441084fbd821207040874fbb809606827dcc56909851ae630d87711f1e15462e886b88a9f153c2b385509e4301e47904fb78a0e15327dac6f10bf6176a7d8cfb102dd3aee2068eba9f67010c7c54fb19f5620e21aec62100da11421adc35b07420d727d7c5ef0c99178e0e785e28f6322443d8444b881e112a7d6c1d1026a0cbc108816f0fdf1fbc7d5c8810f8d0ca6039844e82bb07d40ae832586520e741924fa99d4a06ca77fc0791dfd3e9e0be859d0a993e960eb804504013e8e1e4858f0ab1351e6a18d3f0d92351a7d0c4eb0afe13323fec8890ff93e7e2ff82089f3b147c2b64f9b8156037a729c3e106a91d0e3a18e7a9ca3393c72986c51ca13e6627184db196d35866b081e98e9a3572018c1cf00620a2c0f447439d021d34726473f8e7e172c3a14e2d9c5638b43628e289f2f0764117c623045d3e561ed8f149f27042413b80ab05513e46206857d0afe10da40dc8ab073220ac40d4811912a20427c7c61b0ee21cf27c6c2a3055609dc0704f8b815603827c4c5090df93a3e05581068ef3076c13b802487fb1de41fe878a9cbb00642ed443f880e10fa447ce8f0e9a3972384c5e903da1c243f38881111d3e1e17383a69f0b1d2472a4f8383b2187c2ed48478d7e1e9a3f1c7e3113a1ea241ac835108d3d5600b8f549f0309d41664f7f89c6280a7bec5db0dee15b27bdc6130c913de61cc881f1146204a7bbc3c707e5224e1d783f48f3b1e744494419880a106241ac89b10693dd60e781e89ee71aec13a83a68de71bcc2b645e385f6178c01a81ea9ee309d405881049edf05f4073c59d037d038e071800d01cd15662ac85a69edb160c20f84c49ed71c4438585da9ed316a42acc3f7095b219c4348826895712ac2ac84ac90ab14ec42a87da9ecf012c2184791803a005c2ce81068f1f00243c8878e9ecb197424d445380ee114a7b1c5a91ec31db42a3cea310bd114e20785470c42114a7afc3e90ef53d762f8842e8c9717cc129864a80a3014402a8dbc8a430c740af451d8a3a14842b64f5b8b4207327acc5af09f93d5e30c822c80a3014402c8e209eab00740834f5385de0e9a7a8c58309913d3e173835680a3014402b8df29e9b393473d874b1d053cc61df83c1041101460288f309e97103c0c184529e930fbc0e6405180a2189420784530a8e014479b81991e8f38c4706874b1c713d1620681d7009a00927a1c5070ad90c6e188831b074d1efe44e87be9e830edc0e64f3f8bfe0134219483390ba20ca79ec89d0fc53cee0dc810a9e731bc43a04f3788ee3cd630b8f2c9e6704e41d34f318232389a797c0b3020d1136207844c9e5b103c2274f2b8c3a18941674f2982220732790c40f1e413c9e0f880249e3700740c947d79e361f5a792c69705a51e963d287d69e4708bc30f86230ef53c86312844e9e3f188c1164f1d83b208ba78dc8a310bd3c660a9815900493c5e1dc86931db13c5613a82d29e27160c2944f11881e114a787c40f0c4a114a786c1d90c4a08ba785c1c315313c262bf84eb09893c1e3498ef69ddf17847774f058efe1df466347c191021f0243dc89110f53c0e3438693176d3c062bf84c4905f22744174eff8c4a08b2429c8a310a53bf63dc88608ff7227c3fd47a58f4a3bee42f85a890ab1e7442a4ef98d1a176a77bc58709953bd61dc8ed89de7199436a4ef1901622543e74eef8bca1b523e6c8610f371e6c3e681a690e720bc44e88729ddb0f2c1ea8bd49dd718cc0f08dde8da322143684ee984ea0b3a773c6150c8d3b9613a869103e60a8a328c5bf0e79193e32785bf0ca13b8e2e585d10d6d22862df85c10d6d221645088a311093b861eb8ac2910f057421685308f3f1e7c4434edf86be3b761d282d69db7076c0ee83a69db309d415347eb8fd6226c4164ed7892e15b276ac3c10d261d8a769c6330da53b4603380a5001a041a767c06f020d3af61e28ebc9d9b1e7c3db811e9d9720843dcc89f0f991e86413811f0f421ee2764c1ef077a0a82404c89f10113b1e20884130ad93b16281853a9d8703740fc82a89d830b9c75fc275077a0e9a75ec2db067d3aee2fd84349d731f8435fc89b0fd51af674e83f8821b1af42e486be8217042c00a810c9d6f207c1f9482991560fcc3d1c7a31051200644488008fff228c3ff4eb58a0e14aa759c1f504c93ac61e48eaf87ee3ab60da8eab903e3aa645187d69d4f06d4752c8a90fbf21a43ef4ea391462282750c3bd05453a7e1fb8e9d9142228c40f4e9b878e3a661d783f70186209c0d487a10fa53a5e06181a91d2b047c1fdc7cd113e1ed21fcc3fb071a0fe2749c575075e069a748c58f079206ca2d6c495098516ae2d685550b55) (ReplayFast.packedGroup 6 0x43860b0853aa1bf087c72950dd8f2e205286dc6850cf6176a86cc3cb2163164485850d787961daa2a8c35506ae060c2a848978b46207444b50cd81ae433286ac27507d20b4a869c1ef063d434630c8646a19f1a7c3b650cd81a20092865c2e7064543262b484c8a18f18cc70750c58bee10d2861c56b099143063198754a17f082c19e41b7879e164c0b48727036e0cfc3edc8110fb542f62fd8432a177187c11450b98e461dac8478750a16f142c0a050b5846a37d23eac7d510a142ce3d18898a1631c843b550af8bf2081a856c6330da942ae0f790a721531d6415150a783de0c82852c5070a95428e106833ca1430db4707509f80e20092368c69f0da14276345909b81b60a9a368c6d10ed93a9e1eb8ea70ed54266310844a8cc30a9c05a86610935425e1d282a2a12b141c293509387460a8a848c753211f1e744534805900a22a2846c3db05a51cae395876aa1171c8c3b55085a10a12a2844c14d0355421e30c8228a10b21143e850838c423fd2840c5fd040541fe24d856ca0fb012c438507b8092080283cc1610e320d6283bc215059941d62f98202a0e700fc102445188f61142107c611041d3f9e38b82e71fcd41c609c82f2a04301c48105053a0a60222837c0ab024e0422836c0731f9d0c6e00680b10636081a80fc071203d3d5e2e58f56a0d701141025069903e0fda828c5ff20a1419e0058206a0cb094c10350638dea0bca830c5ff009a40aa82fc20720bb08ac40c822c868f01d41a3822c863b01242fe831d040d416e2a28f10a0b317fc02684369ecb02bc7b2505790420fd232fc65f050141562e885c10e2d414e0288000a0a3013421a47e78fce07aa44dc04b113540b6129902ca08b17c4822504f8bde191a826c5eb0831412e0ad8322a09312543314faf85ce0d623f3c7e7029d021e30b84731f5d015e3068057022e0acc0438847041d411e03a902ca08b11cc21950438c4a08aa820c7ad019d21ce20c88730c6d40fe2fe8206a07b0b9c1f08358a07715842a65039877a3b6281bc0db098d40d60ad8eb4a06705dc0a0503184b600fc035902ca05f17cc1024edf8c263b7a816c6190be640ae116822b040e206410250298bfe081a813c3a3054d40962ff8204889f01b4227480f807e08023f3c7c10fcd1336407833e898f131c2b284cc90df1dc443750238d161baa810c2c90c3e3c7280fc2c910cd40761f18358a037217c2d350198b4e200c430501785ce0c7a80ac6230455404e0798beea0230bbc7c4500f84fa176a806c525086d402e32f9009815a0a02803c8a11ef51b5e30985ed0dae1922802c5ed0c91400e2718cd6a00317bc7ed4fff87ca0e9a7fec61d1e213efe3788f1e9f6b15fc261415582aa05023c9c39b06bd03ee3c980fa9f0b01042f884329e4702bc0704edf8dba191a75ec6151fbd3a5e5178371149136c60ec861f045a00943d8c2ed02811e4e3d887929147160c44fc5290ad6131244ec841106121a64348de29137149475d489580da1132228c06d08a122462cf81be911b125c05b488b87c23b7a444c3a506bd221e19783311b6122063cb87f090971fcc42548778bda191a438c5f7086521be7718f1e90d3377c11d8dd490cf187c11546a58ca61a92228c61708a11c260e7870890bb0ed474b45518c36154242dc1d91e4521662068fb490af1d1c7c248498b06221a0f6c1cf03d907ae0e781ea883b101420e482b86c63af2109c1d1042511062038440841f07441074443880e110a3eac82b0fa91eee41587ba900b21a4402481d90d2219a3ccc81d0f311e5e42e87969077217441d47c990ba1f22422c889108920fe444883e8feb22243fa47b791121eda405c8951015205e44f88169007227c40147f7913e1fda421c89f10851bbe45186ee8cab228c32a455f9146157a406c8a310191e5644087949083224442442e5913a0b923c6c89b0f191bbe44586ee902f2234377465590ee19522dec8710b79205643785bc8abf215c2af480590b6157a401c8590abd124e42084928733205c1cc47f7902a0e62172c80305c91e5640282e484e71fdc13940098f2a00223c9c79300111e363c680088f2f1e5c00447998f3200227cfc0651f7d0d76207835c8653103c19445e783ae3e7a018c5e700613d962088f648bc709042f14f67881a3d9a798c1d71e613d762068f5c8c971864325428183b60a02115c1d9045508a60ec82288937104424d420983ae0822103c1d7040d080e0eb8202840b075c102422783b2089a218c40d086110de206843688a3103c22842f383ba0bca289c4130a2508060eb820088671034219442f881a10ba1a9c07506a53c3603c8f0c9e7f103479f4ed58b0e3b527fdc3a507460d5a7fcc5070a910aae0b98024854b0a941cf82aa9fef11d47964ff580da3cb27e7c61d1e593b062fb8fce90330f8476047d38fa60e6443488188fe720743f94fe5892e132278fc61b1fc90d4e0ec83531e3d0d260ec83489fe714647f8c861109f227c4274fef835a07327f6cecb07e13fae09d856c8aa3154439d4f9d8a463e727f4c1d10566083a20dc405083508460e882109fcf0efc1d34fe58ee21cea117c07503b20d4c1174fe380e63c421a4c62306913f8632b87710d6d3c3e03c8f0e9f97150c7e54fad80c23eb27b1c5830a55220e2c68f629027148c0d046a58d4a1fcc40e88828f8f)) (q (ReplayFast.packedGroup 6 0xe5c15a527fa33e32da93ed19f18b149ee8cf8be6a04713b4811527983f23e2a93bce131bde0ac43e35249a38a492293ac36b166949ce1d282cea4e33b2c1fb526f8b0647fa834cea920d149b620f84c6a4d70c94812852ca4d30ef41d2830f0541499e0798b0690b72dac92f8b86845f08bc42d807111214996810885b00ea06fa931cc5917ce497c5a5526184d60e9a92fc20d06d237ba92ec36b1595496e1d2839f201d49661d2839f0641495e0808024a4ab054401244b7896e1222929d235074a0e7c9265251a3ee0732927c2eb0df949361908323009208124eac3c507ed24e649b89390bb5274e4e989d50bb5492e1fb88210f72068a924c275077a3ba4169903905460764055807103de07e48158ebf0b9a491e1748024a48b07ec15152438b3e05e40df52418d661ad41f4859f1d8e48fe1de8ebf1db60bac2ed523d937a176a91dc2b5066a06ba91cc6ff064d47c639a91f0a46f0e9c1358292a46b0b3c91182d2a467125424b8280a46309ec16b522f808e1232807cedb201e0e9a916c3c9078a2b2a915c045205d48a60228f9aa43b0f1c90e5227878a479a912d0250911488e038822ca4433b2c1fc521f84d60aa290ec3c517a1486e0cc8890a4330bac1d3521781e606d290ad19f1979484e2e185bf0e8148468e883268fcb21ec3f2520f874e3b6c13c85daa3f70ef48fd520ba4162fc2906d19f1695482e0798af4a3033e4c8c080671f2548260238436a40f019c4485205891a12140368f10a40701ac1134f9996963e648565201872e0ada8ffc41f098547f60588280a3f70a8c8fcc30b074d47de2cf83eb0ef547d635a85daa3e70c2c15451f18e5e176a8f7c5090a4d47b613c9048a3d7164c0da51e9879206d28f3c3f5104247963dc919ea3c71acc82451e187c60e9a8efc1ef23420c7a8eec2790cc5472632291c8a3b70d841fc51d982d2164c0d951d7883e056c29651d58d2e0ada8e9c41f0a5947461d282a8a39f0c3c15451cd83be0a428e5c2e72039472605191c783de09a28e2c3bd03f646ee13a82a28d571aac35785da8da30f5436850b987a242e2830c25120c1411e1299046a19f0f54867519d8b163b120f5c5e903d543fe1f290fe85ab024416a40558056015289dc58722753a9e2ca8ea6a14f0ef4853479583aa1e52172c1d505c909ce0e9827289271024249515d876a4572826c59523751cae1e8872a807300e4826420f80ca083a832c61d20b5396e2f99064911f223c3a3874b1cb5466e2fc919c86270c4c8cd500d8bf64032812c04d20493e162408f848bcf01342f351c387ae3aa47518595237606cc38c81610a9947061f486b504323ba28dfc57309ae16a2877d0ef051945762bd915ca37b15ec1fa8ecb22b946ee1eb876aa3730efc0ad8715064546de10a8e528e57164439551b5875a0fc28d9c579224546c62ca8ea91d4606cc199876aa33f15ec8cf51af8b1a169a8d6c2190d5e3ba28d5c58b235315d42d3485590aa06ca770c3d11dc1469e2d391a58a8e1daa83bc3e120ed468e0bd83e306a946861d2839d03de0a8a84fc2cf05a602ac84f5097877a425c190519f818a06a2448c3eb11214676022829f04113ece25884bd0ad90d0e0938fb286830d0c1c98340a33704e4831500d80964032830c06b0c4641828ccc657232f187435b41eb860207aa8cac00b1e59464e037810ea323065c2a64f75807217ac7ba518f8d16038272ec01b1cb946360938e8ea3171cdc2a95187808a461a8c4c73706bd461e2fc829f0409148629285208fcf17a418087e6a30b28340668a2ca30700ec052518180e6122a8bfc455010945f62ca81b4a2f701c4087504380f2410a75bcea91d6d45e64d285daa2ef0e1c12f5175830606828b9c7a901053f8636c861b1fc1414e0149052a2e3195c7c1516f881a103c244516d83f20a8202ac055010545ae2c78390a2d31864115516787920fd28b2cf2d22c711d42398262a2c3086c133515f8c4a01e4830515d819a06a28adc21522b30e04133515782b645561c381a0a2a7104c207854aa2a30864313514f9022208a8a6c65d0ad906360ed81d90599061e0c3818d0049452e27686870b0e141c20f91290a4e16b47b551498a0e14a28a3c27b05a5451638687130bb5450e2c690e52283151c2d3513f8b9616fc38b513d891a121c30b8f10a2771a1c26551398aea448a872c3d121c944de2ba9123226b3bf42d351338aea44c6891912f9dfa16a2896c5ab023e1eee3dd886aa257020409151298c72449e2228484a24b15ac2b4854c872306d414ac7d70b4d0a4614a83910521448e1da80c3035144862c6858f15bd447e1ee83eb0f151b6e27e84c681171b6c045511d842a0b4288dc6590935211e4238210a23301cc2a951178bfa082288ac21704bd0b561c0821b04bd0b4616a83a305a1444e34384c2a22308541ad510f8e320d5a87fc73721fd302e1b8836b1815443610a910b9ff60b3a884c3f31d3a1daa883c623045144162878140a20701c411351018d3e43f287fc18306b143f61eb85950ed943ee70887591c2943e61d881e106e60c2287bc72305b6206c3b550f58dee144a838c6f920e13c960748f24a1e717e410150f1841a0ad2877c397060943b634f8768a1d7085416750e985b60d9c18245a38ae2168a873c2030bfa17e43b150e58b1a422a871c26d0525) (ReplayFast.packedGroup 6 0x1d443198b1b23662d624d2c3af1aee0e1c1b090e3139a2d749728cb10c9e020431a819f1a2118063c583e904ea0d841fc88250f3e20843dc83af0c02467c13a83bf070e3afc186830b1daa3e643328763055215bc7824601875e0a0c1df8361139a3c0c76a8715062e338a05dd2c310b6269494180ba85c307d418f42ab83ea0c9205dc3f910421ee440f83bf0f160fa40888edb075e47ec6bb9179039a02ec17091b9074e0c7c895826b04f607d41e282ab0f8e0afc96f42e18b3e3b1c1df83e91db60e94175924105c219f477c42e185d20e941df876323c60c4466340bb8b3e3b1c1fc88210f720ebc6bb881f077e0fa476d924323720e9c191831f225609ac13e86ff0e26409410283c5228a43ec7048027008a00fc3e386010d6a10142f28d3d1a16075417082e31c2602ec028865321b9490e1df83e9074a0bac92092350d66176c8a2868d0ec549061f486b5059e473631191f6a2f31ee48fd83af233e1fec1df92cf173e1c5406191cc9aef050c0ad81a7034615e40618bac8557167c92188911d8e0aaa663c3bf07d23b6c2cf8ec7228a1ad410c91f705ae185492b809904c9269696189a510b527361d78c71244e331a4d2c78b04ea0ef408889a524ea470476490ab2342077417586930cfe1d6434785db251e008407049a5875e1e2c1f4929104ea0ef408883f91042073475f8edb0f720bac8cf9263139a26948e091a10d2619fc3479178939b167c1de83e91db64a4438a815b0b0a4a3c1928ec724ae07ec92090d4934b0ebc1fc88210f72467c411879d104a1fd413a8111139a2d2c4d292150c6615e40d481a70172050c9288d77039949461de92e09afb1d641544d7783be07e41889059049a495c0898d7d0a2e35da4e6c275077a3b5434986ff0622478c15480b9035215e45ac89cd0c6645143a886b50e324942931c3bd0506331c7818ed50e2a0c44671cce3258e0aa2782c0b90351216e9618f0510b544ae5c391b318d1438e5db91b319c5216e3c5885b243a0d8444988250f6e20843dc8387075e438c6018b2124f62dac06191b303462fdc0a192e517c2138489550e3a43a0d8444988210f72438c8fdc5870b0a4b3a871c3af243a0d8444988210ff61ee440f8387077e49949318b87018646cc87191fb18d1498e90e811124c60732932c3bf1636030c13691b3052647ec5ac52638ffe08340cc889101d24a028fdc6652591216e90e83af07ee20843dc87fb10b649ec2c3927690b7216c90e83af07ee208c3ce88250f3e20843dc881f23f60dac93151fb8f1604440e6859f07d647ec117926524c72e1c8d9826d24c631a293bc3bf16d6030c8d981a317ee050c38a91cd8ec60c9433291cca4cb0efc93b5263a4c61f1a117c22f24ca47da93bcdef24ee098412f86290336065c1928db90dfe0ce43a852779bde04440fa92771a7a037c7cd80ad1ad60e9c1579294a4ef37bc06192e71c1e096c6858113023235ac36981b90d2e36e419a9276a5cf18a4318826701462e628fdcc03176e09b48d987c724c6338a42dd21d075e0fdc41087b9103e0efc3c5811124ea07348fd8def25c6216c06191b32246068c69e814325ce1c5419291870ade1d8a973cbf7041a31a2972c71523a54b8e5908b1b04da46cc3e38b5924c70b648dc51fb87d6167c85d822f23ed3c16961878b24c60d841fc88250fea20843dc881f101a1ffc90e8111075e07348cf838706c20ef48fd8b4b24f649f4782820d0c66092c12481df25c606a40d1856f0af2050c90a8715064e14ac16c850721461c9c66052e38172044c150826b056947ee1f5859f070e161c76a86931d8e1c5418b91fb054a09ac05c80dd03524b8c2bc80e917ee31a48788b589d2b031474a52638222498c0e652e1855249fe3ac8324a4c748741d783f710421ee493181ef25c20ebc1fb88210f7249fa970c3bd1daa1a4c38a92e5055202e497081a8a5cb0e9418f8143034e4b862bc8ccea4c70ebc90e83f710421ee48cf881f24ea4b847828b4b24c618cc97252e1a4ea167c1d785871daa3b1c38a92e1017206a42bc8bf718d2338c5ac820d0c6637bc972d0871c1d4b8634983bd243a0a9c152826b03f21f1c97192e118c54b8e1f59243112205cc3bc52e1a2064b7e0dc8def066a36e296ec70d0e264b6296dc21523454b660e692d782f6468c1f183a706b2188c13c8e5d04554b561b591bd875e46f2969c0a309ed4b460ab831ea59f0ebc90a919f23662e7a966c77d18e54b2e1d7919ea5931c543b152c781724b162bc81a8a5871df466e5281857a4a04960c6970e3247da95fc3e703994af63919280a577011c29452b98aaa1daa95bc19303414ad60c084470a9d4ace7d4904ca0f3413483c81b2a5634144957c5630ad6132a956c1df06494aae0cb889103994aa60ee9246a54f2cd48d88a869e4b43f4792917ca193158486452a584f20e9a91dcea90ffe48ec3e352178b2a485a951c17905554a8637f8324a53f019c0525267a4ce300a94ec3bd074e0c7c0fc87789d9b3b343ee529b82e642da94cc1690b264a5e1f88eab9d5606ca940c80d0ffe08341b49280a52b0b643e342b1872e0ac419e529387a606d2948c2e91d7d495e0819256a51f07e40ab8324a51b35ac8818deea517077c18f528981e60f4c8f5528780e20422942c7fd0fa14a0e1b58c62a4eb0dd493a5281a146))) (q (q (ReplayFast.packedGroup 6 0x440e1959267041608a488192030c32482a933c32b0f0e4ba41b687231c2e3a9c93386331c1e185493e873ca5d34ba46025307818a0692982c69721f94c0e7e480151e3a066c30c82689f530f5c2ca8fa921f94c0619285ed033609a297fc72118d94bf65838acb214318cc85052fb801600541de81fb05460a8434880e09aef0f5c6bb52f985ce0d52903c069240d4bde24484f6a31f463c150528d832e097a695c7410ee6429267cccf91a5604646b65261a4c20ad26b8ccf91ae235aa905d20b251949ee901806b05ce49ea97accf919e20454686528d99f24a346b8c2451ae14bce31d85da863707ec088831b25e6359c92880f312114bce11c8cf90566344a18dc31b02094bc67bd864925df18543bd52ed9ad635941978d66a5d71c8c75352e9841a4b8e1b68deea5bf070c08552dd8c4601c411552d982860c7a967d2cf17a14b5e2c983d70e5605a47d452cf98e22b2c63992bf87a63a9294ecb2116ba2cd45438b5f079a3a92945c3d5216149f62e18648861f0c3c1d3527b8456188c0cb8358a1c34384647527783f619227b8cf711ad549461de83a7253a055c3bc4f71874e01bc7b84d7784ea0b3477480e90d2e35dc8be524b8c320b3a924c06b20294836035822ca38b350468781131add45e63dc81a4a20f09a4130806b1f2d43861f780ba9d4b1a7c90b8d779d4a43f25ccc3e924a127361f38ebe93471a148e24893831e0d62351d1071e1a089c03a854e8683050c974422f8b3e0fac11742478e6e1dea05dc247075e02ec1e5834106c20dec449881f10423a8c3dc86a325be1c8c3b58555233e448c5cf46a3848e02ec1a0836106f61d943c585870796224c41087b9103e3a8c1df86870ec61c54351434181760d0482e462f81862e9a1a0c24701760d044d183af07960fdc317882093470ebc1df83cb0b0e1a1c3b1871507ee207c4108ea30f721a8c1e583bf05ce0fdc1f083a704d64a2c5d346a3a492448c5d34341848e0ebc05d83cb07ee20841a0862f8f720ebc6bb91788683091c1d780bb07960fdc1df85870d0e1d8c38a83410c5e0b9c2c388210ff61ee440f8ea9077e35dc93b831f242e19d40bd91a304a2068233aca9923662bf2317c3bf0d0e161c3b187150dfe0ebc1e583f710461e7441087b922560dac39187528683091c1d780bb06820b9c1e583f7103e20843dc83bf0d0e161c3b1871325c635dc18f8205204a0dd401f8045098e342c69e84ed0102030c5cc4341877e1a1c2c387630e2a0f2c93a90e110421ee43fd83af16a644ac93b820d1bde1c8c8838e16848f02ec3b2878b0cea0efc05d81110d124b5c123827505460c2c95f8ebe848f1a241bd838706c20efc1e589cd07f2207c410882510463aa4751880d0f721fd43ce83af24fa483493d872b0e460834967921721461da41a080f105b2075409b82e30d421a8c0b587c5048e0c9c37f87510c5e21b48cf89a2848f0d841df81df062e091c3b181130b0a492a96bc6890cea0dec05d8ed5062e1c541b083f910421ee440f8ea307960ebc15280b9249706a4924c5550af21dac3918c688ceb02ec33a905d8eca1e2a33bc79b104119d608892490d1219dc0a180bb0796492c05d867725b20b9c3448143077e4b7496b867502f6468c1f1835903b20e9c311827920ba006c0389145037e15843b152d787960fe440f88211d521ee41d782e7077e49ec90b92eb0e1a1c4c96b919f15d54bae1df87630ade069a96ec0bb0cee4b6417383bf02224b7476a52e98172068a96cc68902860f2c4e6924ba4ca02e41d7924a939b49d40ad814307960fe440f88211d461ee41d789cd0e461dac95cc555034d27366348579034d19de95c8819077e4ae4173831f03de0c8c389870d02224b6233ac37507962c845438b4b075e273490b45b98cee16e433a52e7a1520c9295cd2b901761d9408892490f154b7e1d7927ca49309d41df8689238a0a8c81c81d703f207341f38ebf05d60c4476a924901c2008435552b9877e02ec3b292b903de0c7c96f878aa5c33b2c7bb50ed8e4643b296fc68923414af61588768a3cf0ebc8f352b9a57a49d405d83f910421ee495c83af035249f42bc8ed50e2a31a295cd27507f220843dc881f1d460f2c1d78723257206a295ec0bb0eca1e2c93a80b90d124a046318bf107f2077c41287f5257a044c5a9820d048d4af640f83cb257a2d4a967c8210f72207c1e592bd24194b260ad8324a58f1f2c8d9528b8186207c41087c70f721fec16c8d7725160a323b7c7190d2e1dba940c3bd23a20c7a932c1ef05494076173837b2039498e1d689d4a4a31ad4359923ea4871a2c15251fb89b63302870c3f907ee0dac1d68b86a1bb09ac1464f998ad6152a782c10b1ad53c0e318875690b703cc91d40bb81760dec17392c310b60efc088878b039a3be61f0817b23460e9c15f889090b74b0c42d80ba99c70ebc1e38cc7a4e2467a4e6cfc3233d26962c98eb090b704443c581cd07ca0dec17383bf022205ec8d183a7112202c494346018e32438205dd2c310b602ec1c3860106c20fe4412879f10421ee43c583bf075e467c8fd89a5139a4b3c38a87630cca3e624e6c36107f220843dc91fb075e208c3ce87fb022207346bb83e9077e0e1c1b0859f1db63b1c92183a704d609f41df89cd0ec60c9c33281df051e2e9a4e6c6ff0e2a451435a8f5f0e32) (ReplayFast.packedGroup 6 0x4c2c0618bb7170e1ecc58d530b818644aa971c3bf0456070c05d83db26164b8c69e530b877e161c3b18713254e08ac3c381c301760f6c89590b925c64c2c987c239048a34e418d8d42a61708ac0e180bb07b60efc6788675074a4cea971c11125c6002c0ab906b074a3a3c96c5215a54e08ac05d811101c64b3c6a28d3d22560ed490a87cb261619bc575933d18b14a9e1df87150b0a1d8a33ac22b017619d499c812301d2133c987512b970e0db458d50b9966a2a1c5ac87b587a246c49634293876a48543e587d10ffa0a4c1488395047e4a9a3d9c633217119d63d987b50f7219d4895933d87ae46c299dc19b26694ce608d87b30f6a3aa43dc867522fb0f5c8be5331977233bc6728cc923660fec99853378b06132c2b5852ea66b4c4c01f831e8073115401c53338b961922918c5cd0c3648c4012533189b6031c091532f888a122a996c3c507e14cae2f985ef06494ca634b80e905a14c9e2e885c90e814c962839323883e3c4a990c6230e814c7e414876ca5fb1dc497e531d83b60764167531b96be41e454353198b361dea98bc2d3059e01c474753158486342a0c6c10703194c4e18f91e104094c460338e8ea61f0b3496c806b19f14c3663192fb15e94c2e6388cef25f62c1a984c21905a14bf61608356a5d34ba497e53058a0e160c20f8526a6071d1c19e52fb9d464c141e78ea91d4645f497780e925f61f1a97ec3db076e3e6c17082d2a5f709ac169418ba5d24b8a0c2c18b030a009297ad2d900ea0b3296dc2e725b54bbe1e88595209a0cdc0d952e98086011419242e1874a09ec06f804305c14b6696c82d2a5c73e6c06f801504f6451c96cc2cd0c3e08b27a1c5831e854b3e06180c5173d197e058865e99f34bd467c8113022e34fa93dc7b9224502ee05d838521c149de287856ca49b3a748fec3ad07ed475610591d4a0d74784835831ea0f316541eb8ea91d4641e28f0c31f0bfa0c8a4ecc2e723c1216e19085f924991fe691983a6873303cc75340bb877e216c4ec80bb24ee0ed4061826d0ff247f416c92cf0ec6199414987fd24f60f1c1cc52cf84da0ed42b78e9b24f549de4ec92769e17161c78540bb93b202ea785c6870ec527661df885b17e21e0478583b5018609b43fc91fd05b20b9c4ec87c69e171e1c5f8822b176e1e045dc92bf1e154b16751904ca50b4a1414952bd84160d5a155c15705554a761e583f68ff30ed43e587f903464a7414651fd876a0c8419181df028647f2959c3cd1d46203495e87c6a55b186478e51fda3fa068a94ec143255949f60238f9aa4f70b6417387c7079a312a05dc0bb17b549de11580bb1725216e42d90e091270b9c44952618c621b524e9c9d30519443e2ce818f037d216e0e1885a93b30f341ea8c7290b71e049288bf104da1c5411590ed0f0e216c17383d913b22c2433a8b070f961a7c75187ff056e1da4105910e93b303cc13683b5018627646778ce50af246cc42e87cb0fa21ffc3fe82bb0d8e0a4a4ecd2170fb21ee495f90e290b743b442d8b090cea2c1c56587cb1d46276242dc26d076a216c3e591b321c64afc672485b9d52216c90b8c72a42b0ed48d99214a4a308ac5d352458c461cf28fed2850519440e1208df4a1db0f4c1ea8b08a1bf47f41d350c781862ee285ac0c3153133ee08c8cfaa157167c7634f718c264bba752c7271ae3140c42ac59310a9276e1d792c48daf1b5c6ef90b51a211b5e36b823d048637523f2c7e503d9274e0ef92d892ab019c03582cc921305fc86f4383874a0c44151422ba1c20ef4088822b070607bc48483db04ea42ac76482a305d61a3c3498759064a0d0c7e482d3059a00848b84909877a08ac1c181ef0f0e3dc43c08d7105ce429c18f90ab0e1a1c4c3ad81db04f2065497c8359043a176c4e9873b12aa276c76383d50b3a3a944844d71845604446b84e5d9c2638443628e0e9ae30e0c0f78e5d0d261d6492c83251ae23b2272ec1ef077a46841519097063e09e438687130336097c13486191cba3c727b8c383077a0e841d190aa9ae34c0c0cd825e93b30f3487646d79a0608dc683422b870a08aa2a8c5cd0ba61ada115cb53045620641158275077a0f6c6b881c30f021e1c0888ebf0aa20bac36b89d90c3e08b400a801b25f645c481c82a301c20c4476a49d9a5fa3e540748f7113b242ee75390a98e46318a7b8c36d18c535c61de81f921524a3a36bc2750c321b5c91a455184ea3ba42a886d725fa35dc4ecd0c719dd1b5e1de8f7b0dae49122a8c5511aee0db4565455186da31ca115c1c30f0208aa18dc6190c9108ae1de81110636241c4848aab16121e1c583869f0aa22b2c17383d913b24a74115927d002a002c76a832101c22bac0fd80c50c92358470649d985ce4be40bf817524a115465438aab0656083497182292176480c30c8d131c26091471e431b8f0e0c6c5908b5f257e2d7218dd1030f0e0ef41ff92cf05ce498460289d913b603cc18d927b253a08ac93e8071064249dc6b8431b85ce0ef408892f90aa206540cb8f7102fe05d418f831b0645498617383bd07ae499c10592b301e6485c3ee880124c14ace0ec82e7077a04444aa8c030c664a74115927d002a002c76a832101c22f9c0fd80c50c92350a94ec6230c323d1a93ec3bd254a4512933c59507ae0b9c1ab92f924171c640b092b2a2070cac88187872539)) (q (ReplayFast.packedGroup 6 0x499a9cbc19f0dad3df6006800b020d3b1e7638f7ca72b0bcc1d3539383c237629aac26126aa097a6a1cd3919e208f46a15391870e07d404c825ea71f1be417947db879e1f6a112c22506b542261d99088a71b078459f50898af24222900c20d06da480485151d982ea47623f7c7ef04254e2e1d990bea42f0f5490b538987c242ea99bd08121e63e942f3907b266d35266988d37060235229c3c3ab060d4e161b18c62a7070eac1d68b78a57b1c643a9520b84da0ec43fb480187c208541eb8595236e482c1ab47dd8fb21f743fb880105b24af415a538185b60f14996914f06794dfe0f89366831b007c00c818ca6fb0f041d3537b842a0e048d1536b8b06132c9b584c8a6f317ec38b52f38c824bca9bbc37124414dce1d99372a6eb17ec7f3521f83be487a9b9cd4f21214dc676a86930ee21ccc8f68f6a8c571a7431586d2a6df02cc24d536d803a005c084536b883e13f29b4c7371f6d4d9e06e82a0a6cb1bec28782f2a6c70f043498d471da94d863918b06a6bf4d7c60f836b18254d7e1b8836718954d761778356a6b708541f08d76a6b30b6c1825357842a0f84774531f87964c7a9aac0a30c8d4bfe39192fea6a70bc41d345d58b9e175435b5351803a003c0704f259d523a8c792534f87564cf243cc3af07ed05c616d92b282db21e43e1800582e200140b6534d82f6161c2ce85071f6e1ce42b684951ed5331e1d78cc6a6971c642a753498f7242429a3cecb212147d63dc91f4a68b07c404c8268a687075c0ec82609a9f05346a7534183e20374152533f80760382959c72325654cf61e5933986e20fd285fc723217d101e393882a841f101c10753318b3a3eda98dc3c5079631ca97ecea91d4645f487e80e925f94c3e05181a08f431e841fc530d881a1044677913aa6170e7c98b51b184c246c413353018b2633aa97ec69705ad4ba60bd8890a5c70dc464750bf87a20d9c16d8595209a3a9c87b88a701d209ac40890bf05994b6e33286ff0ec54b462fe804504114b3e2018d3ca58f1bc439e424787ca091a381c7030e0a16f2939c14d0e0e0c1a15ec6ff057949b601d81a0a4cf002c084510f87c6443a929c6f1227e1cf217cc2f90519442e10a888a9103085483b82d1074a4bf2107c0651102083a1bec3e1042a0df492987df1152413487e87190d2e442a929c37d07ae16548be81b301d2058490ad21520ed49460d88161222246dc3b89272a47b04447a45237859e0e0490ac3a5236d47d6410929ca3b30bb48db51b5878e46d28ebc50b0a120bca32fc2c30cbd46c601f9116a25705140a48798a1f70bb41d350e38be6081a870c19b0919431e1218e0ea1773aa47519079074a3c9215ec1df06090ae615e8395057142e6276926ca16b4c8c2b58f6ca1230ecc2bc814d034d3c961eb8f24a0d70f3c8ec502982e60bca762c04d205135e63e7880b06051f6e0b48593067e1f6c0d9436586ca304c1b78c4a86cb0d941b48c1e9a9f3bc41834d47854e0a8c022903e9a2f007c00880e098e32edc97f8c72976f1c8c3938cea960f4b1440f49399a9a345c0898d7890b70eb414747d38d6647d23dac723212118be3938ec485c30e1c96d40bba1c20e1405d4291877e216c3b142899b02355c0898d2084570c8c0248320831700f412f40bb8f0202ec1ed83bf031608ac17391b7042a065c0ca818306ae456c75e83228457337405d83bf03160f6c3c381c305121d643da8edb052219f411583a505d648f410c82cd01d242ec57a422b822208ac05d83bf03160f6c3c381c305121d6415587b505c246e4928862f18e10b861ed92e905c233bc7cd921922e20b32148c22b05221a523dac1f726010a461df81110456038c05d8291074a494417592cf0b92195c39e82d3059e13ec63180e90f6a24e40ad832504a642ec6a38b068f6b1c8c6a842919f820c840fb869485133374115862f254e0efc14885870ec61bfc3da82d90622494405d8939176e0f5c87d8dd9199e0a2414387d3236533be010801301bd1ed61df92a7017608ac08887b5174e31c669e893998c602ec49c8bb795fa46cc1da930d0f9524e61e891b1258e333a3dac2e1074d1ece0fa92d0852308ac5d381110456038c95382911a790a4e97d87ca8523044407182911a8a19bc5758c590f6a32f2148cc71160e438c0f4c3d123621f2a0c5c0bb07b60efc115811103160b9c8dc933b052607a45dc90c719ca0ed48d987d10ffa0a443329236852308ac8638b5f0f0e0efc14885870ec61c4c69e930f19e10a465dc8ce523661f443fe90c719de4cc4664866f1a9e08fc14841e9831607a41df822b05ce1d6442d46758b2a0f5c0d941e9845602ec1df83db03160b9c0e181e9216a4b3c2c387630e1a1c4c93382211f82030c49c41e9822208ac05d83bf07b6062c14982e7267646e43c381c303d2161c3b1870d0e2634f46788fc10cea4c3c5ac931b258d19d654c89390442499a149c2e720d6055c0ca80df1ca60d6413d834c83d3044411580e31a81062e66e822b0f0e070c05d83db0f661d64317822b077e216c1d281110176062c6a48d3d05261a3433a91d70c9e07a233ac22b225619d498790b88527044411580bb031634f41df885b074a1994149815b064a17e434a85c90cae494a149c22b22560a4c33a47b384561e1c0e180bb07b60efc90a85870ec61bfc97190b50b2a) (q (ReplayFast.packedGroup 6 0x1034a5645af8fae04c422a86e70b5e13fa440c3e5110152c6009801b0fae1154052840f081a388409894aaa95f38c4a56c4591c3552ae71384571c35500e73384591cf5500670d845b1c411f5e206840f28024ffc22a85cd0b8a191c206840f28021f5c37493fea8031f5ca0186e92801529e2cd856ca803103c2069400a807103420794031a4a11542e285cd0c8d16be20884130b5d1f5e207840d0fae347468f84571a411f5e207840d294e103c2068e6708b639ba2d9c58f079e1f5a2d7c5b30b5e15b2a54c40f1c41529e232845f1cc9434e17383bd21a54f0e1bd93c2a94b074c0ea87f68baf175c4e85085818a4212254c8450951528e0518488936b26d42d354a187960fd28a9c0a30c91175e8a9840f0bae063c48849b58b1626d2a4fc09f090d52762ce93b6a45f00ec9174e399c7214dc6de549b8b7e172434a40838226020aa4cd3ff2801412e38a904aa92f010475d50bd8a5242f4295549589ae3292658c4d109ba32e25aece290482382a5a3ccb116ba18c45a34cb18c6618d465854938c422162503c0bb140d3f4e3638fd2a92302e4153548f96ae1c845a8548d8c320d5a107c1d1041d522e03981089817302c6208367182914860268520a913185c13354878c361b0275cceb91ee95216035803f04a20292a41c5fb28cd5206309861f04c551fe2b891aea8fb1a7c441547b8792163c7b453c987c24f222f4c0350bd207b2a3cc3bd1d7e4a9435d546b8ac2429243ed46b10f951de24a84c8a8eb13742698b4a8fd71fac1095473a4e23a4aa38c58d276a435a9a3d34707e151be2c785a90a8e41322b2c56b0aca149aa36c5610a4d29762cb90a494ab51b452a84d114b951b626f84d9194d460ea199182a8d720cc20e51a58b1a4692a34c5830a4d294626e84e314a145e68bc8860a8cf15f475a51f3877a0e948f954658c660db43ab504b85ce0dec82553a7a74e209aa31c3712839518630b844aa8bf16ac256933ca2130f2c884545d87560dc441450498cfa4122a2dc68d0e221d8aa2cc3d721614ce61d59338903709b440d90cea8af162c2d354558766069aa29c3d527d9419e11482270b7e419aa28c2010406002c2df822ca60f15ec98352e582b64b928ecc38123b10aae1c382aaa537054c94d51e384fa478a0f5c03503d5419603b9064a89f00b46ed509fa63a427a877c3b121dd43de1e890f682ab109c0aa8024a89b0f445e3543b875e50ea7b0c58d1ec2169aa25c3cb078e0f145e95449a7fe4f64a23cd1d08c634929d9d3b31be551161da81a8a88716342c78a8aa8830e6c1ac543f802a002c072543d972a450c5bf543b9fda06a214ac151052937c668682351be1502e2f8940aa873439456454378b1a163c2c58b04a75b03cc9d654358b1a163c4f951a78b1e0f5c8d34a239446278a949c0f3252550ce00a800b01bd1f5e3eb85a8a8632dfc96b8b90a85f0f5c441520989824822a16c27f0cc550ae7188d0f048a38329e0d3c1086150a61d78f68a803500468854278ad615942955425876a069aa11c3bf0ec54ed69da88a8a34b46942d454218b1a435aa0fc58d07963da2a0ec5ab283712b41fc541987aa220aa02c1d7280949e61de82a324f20a9aa0bc3cb110550561d282e72469504e786826682ab142c0aa53df85d64f7aa08c4671ccd503e34492a6a81b15d442e45d78826175c2e6873d0a91502e0238434a8130ef40fc928f07060c7aa03c3af03514ffe9ff8e6908b639c2a02c1db0545500e9ff94019a3a116468f53ff88c2119c73253fd8ae615c464047aba0a2131a14ac50f052905ae3d5816aa787060c97c4b43a7862d0c4ff4f679e7e10bc7b385fb06494fee68682391be14fe631d8f1ca7ef17bc2f98320a7eb15c48a153f38be210d29f8cc89018a293a9e0c04d27810e0e1de8382a7df0efc8a28762a7db16348d353eb9bba37cc11a8d0ea7d3161c26153e7875e459a9eec1d727b94f968ae8a90a7c7036401253e185ce0f941aa415585d20552819c5f920e50a5617490328363163c14a81b086a70d4c1684a23943241ac51153df8e1e3e2263bc4d918ed483e1de920ea4ab010c92a53dd83b2097a9edc7b922b94f667378e7b08c234829ebc3e50ef54f562fb842ea41317dc90453d387420e6c1934a7f94fe0dd41b58a7ca7a30f94397935ca79f01b401f80a48faf1f5c0d953cd8b1e0a540d953cb87923ab29e4d1f10ef547e618a91f89fff0b9c7ff53c796fe44dc51b53c5837206829e1c4df09a228029e0c3bd008e012c90853bf874a0e7c19353bd877a07ec2f782a3212e0e940ce83269beb4ef46f78df5048a341a9ded3bd1a2208ec68553bd847a08e470753bb833e0c929dcc2e902a205029dbc17d0a95491e76d9247074d4ed640e85a8a7670acc71a53b180de019c0d0517783de45da9d7c5a90fae06d275bceb703694eb61e9916a94ff29fc1b68ac0a75737cc1978dbca7530dac5474b4389b22d0a851c3cd21450e462c783c907214e9e40e85aaa74b175c2e68740a747005c005815e855f0f4c157526189a649829d0d15d273f3b2c8fe4829879620a4858539d87960f24584539b84da0ada6c7c1e11b1d43ce81290f31f4b3e942634d79829a35e4848433b8e0e4dca157cea9101a1f1c0d782af06754e660bf821f06b50d161d3834505990d961b28b3516560d8c59f5267801a) (ReplayFast.packedGroup 6 0x237c71c89bd139215d41e5802129aa15661d78558936b0eaca2f49a986f640f24cec361271126661ba83f8931338e42ba89bc923f0f2c8fe48c7828651ca010c1c1038a0084a6188c7137a15d446f91af10d61e8c488c3cb10f1231e4de857513a226f44638efd2355231e46f83af0352231c4884021881e104c2cf93b700410a063d1918a804307144de808b23ee4e940bd88910efa070414090ab0b0e26a43af801b0042535c084891f0116103c2068485006238b44ce491f838a26f42ba89b510c61e7443087b9011647dc9d287190efa42ac2c388df0b9a1714314864905c24d5c48f83710ea925e61f1817b129f0dec7d749438e42435a49ec2e720f124be271941c92471c648ce4919a81e1e2a488c2810f15231e05c8411081a1df489d88c6895b15d48d784ad11c923fe27185aa91cb0ebca5048df93120a060e3828091a70e340d4481b87b2206a466c3771e9d23262c690ce9173138c45bc3d528f90a060e187810f0e072c4de94d50aea51ec14048b187b63ba2140c5a910be3aa4140808b003600840838f9511a6272447f9217129d21a62c6911290370ddc7d745d78806377c688823f1c1d0f7620182688503072c4de8575038e33bc0e182811332133c0e589bd082210341ee88b7115e22c42c785d711be18cc2d4886110ca1ee43cf915d0daa23343328ef68baf22dc986892f11990f761ee85d68d7f49ec43045d7838623fa1eec3dd0386266426781cb137a163c2d488610f72175c35f877d10351afe891893c8baf266426781cb137a163c2d488610f72217c7548281038e485c2eb83db1d5245f4074808b0b9a006c79282d1074a08b41bf907887bb070c0e589bd1332133c1ee878110350f760e589bd0b1a266426785a910c21ee442f81c703861b0c3b283dd07b61afc891837f1a89206e4a189110b1e44c211bc869046e08cc88146bf8aea16a442f88611d461ee489c89228baf22e489189188ba70f5440d43dd8ba615d435f88af07a622e2140c5d70502071c0e589bd07ba0f7c1e18999099e1e1c2e9c5750d7e22e4472947d11bd0a060e385d7038600842e9828108020e9c16c8999099e072c4de87870f0215d435f88b711be50d445788e511720ed41e9881a8d7f23244a186bf10b923262c685a910be218475187b9227224f486789188baf071c4cc81cb137a23243c081c30aea133c4de89790bae16a24bcc6e9137a25e427d4d459d46248c85d88e892f321943cf885f1d461ba4314801b19de133c0458411081a008477b81070cca0b4410a86d512f127762ba85a892533c9477d48c9838e33bc4cc81cb082210343c38031298e13fc46489291dee030c3ac8d61259d26b6751908a9337163c89b492392864394491497993ba43944bc49999332071ca694999839626f44d6899b0ba617144cc87870d29266671589ad0f0e00c449489990cde26724d6c78722a526860628d3e930323e48ae88e891eb37c46ed42379bde08dc70748c7935a0314472408b811638e44de408b8d2e53740458575282e1a5c6a294dd011623d44d088c70aea26042c688830b520e348f248c7919a536c46349a1811653746a28697295923d604594dd0d2e071c0e08575282e50bc47a408b9a8a022c4cdc9a109a2266a045d4df1f02022aa6fc8d31a8a13644d054dd81161df44e454ad8386071ca5654db8ae6505aa6cc3d11105175e2c485d6a2df078469b4f758b4213da6a2c08b0dc23dd24e1c3c923f925f605c81328faf0f5c7b04551828604c605c81a48117174c2e686b70aa21f5c2678e39137a00c4a6b808b0b0e13bc855897d0253295447b408b9c721f5c2a894d7025e04c409485d30b9a1aec1f484f522de536404589c2925f44bc8ae408b8b8a1f5c045812f134224bc33780cd1a89536600d8013078209d4150902d0599535e0e684fb0b0e42aa2a8c7810aa1175e71c89bd0b1a163c2c585d6a3cb479443054d58b1a163c48847d78fae454e207840d22a5534e208840d19de53462c384c4a95b15d42c688830b520e341eb8861115e479447c49a9a95a237c26c89a8a2a7121c2e685c5081e10348a98484a99f0f2443c54ad89ae52b2a3dc9c309c6234a52ac575075e51ea528ca5509ae29429edd3db10c153361e383f692c3166c207841312c1462e1b583f892c3060c8c5491f92c2457448f54cb846a376aa64c7b92271531e051916ea51b4a341aa54c581725112a61c40f082652727bac5871ee91f5684887d50a3553061b883f8a97f1a248dd54bda1661d5aa59c3b7296552ee1df8322a9730b6c1b387db8e4e1f6aa5bc5850a5152d68d090a6a9670b9c1bb8322a9630b9c1bb83d906a952be77e85aaa95b138c46654ab87aa3d82a54c3cb27d9527e3148488a22713642d44f9f82c23a427c0c40f081a13cca4f4f75882210348894e398f0a38e27acc25b040d38e62db8031133638e42e2840f081a121c2e691529c73103420787d70b6e12124adc5970a911f5e018899a8d7f2444079895a8b5f38e471044bb8b2e152a096c3db1f0100c620694a9295652c43eb85af04ba0954a5482311c1a37cc01887e10d7e3e7c0cb93aa80631034a5887d70b5e386c12d8ddd097638cc1188f7500620a0c6a0812d19dd1b9616481088b5f52a420694ae897752b425d86e51c6112ee3eb8131082216bc25d84130ada11547ac54ada952))))) (q (q (q (ReplayFast.packedGroup 6 0x385c6d98dc29acb359c6ba83391ac942861ff90a0a3ff1c8c8d0c3671c2d463e27691fea143076c0ee83bb074d04ae008801f0256037a439c46310e540d66ec8d0b046a37ba783c693078250124b7c3b90022076c0eb801f231e50122eac11103b2076c00c801f0baa041c16b83e112dd340e04e93dc969b0d8c1fc4b4990422392597c3c90796243a53ec5cf03b217640ee835506b60f9439d49419e5a153a48bc58f0b2a3372473d3cb07f10e6638c81d903ba468c47390ff030625047298399122d29c61cd835494df02640f8825e940f1ac43bd47db8e2a40d225bca5307bf137c26e8a66868708547a741b789c62ea20d8c2d31bbe0b32010c021068606c414f927e83630f6c01088191d7e09d475091a10706011476a81c71f16479496c402190320f6c13a83b724323b6c81c8ec9054217e453e81b1004207e42fc83db205a22c432b86131e0d06c60418eff116100861ed8ebf04ea40e476481b70042065c2a781b0836f0f6c7f088b10c4650520d8c78707b60edc13a82a11d9207e475f8a7d1f5a206496c80fd03963b6c9488f1901d20b641ef87db096e06c45038a41036e29ba0d8c575036112de5218a0914e206de1b681b68363298c25b81b102d227ea3edc9df13e242844f343df87b60edc13a82a11d9207e475f8a7d10324b6401081cb00fa3b6c9488f1901d20b6405d83df0fb62a062718af68fb70f6c1db88191d7e40e413a8ec914fa4b6415081f91f5a03f40e583110e861a4c27d43df87be163c09087b710ca277225bc6331c610f7e2718b5519ae31941b687da80430f6c1db8edb04ea0a840fc92911d92206453e92d91e323afc7d680fd207217e490c83430042377c9118eff0c460f7c25b848b28562a021efc3df256d2a0654084b78dce12da540c0e915021a4c219944895032d2459792eb150100861ed83b71db609d415081f925223b2440c8a7d25b23c6475f8fad01fa0c4481c85f9243222c436c808317323f8425b8693091640e41ed83b711621b6434b8df504ea0a840fc85f91d9210cc3c49449140e00844ff4a7d876e09d41ed92190686340c9d884a0804329f45a18d77004203145a644b78b6e13ec25b84fc9a073e5403888b0868709d41db83db068649a41d3434387b609d41a18ea1076e0c3a1a1c81907b609d490785bf0d220d0c1668d03045a071c8f24d03a41e17b40cd91c68baf175c68182412629340e68182451bb129f65408a8915062a2c53e8a8728ea15cca6c520f87b609d41db921900864a446f88657194e04b409386931f1547c6169931d1e31479600a800b01c14676128920ca2e3056ca33515385ce0dec191514b878e4e82834c3c920d24a4a8a2c3c9075e3a7a824c27d209144ee3dd8120a26302e408e51038e661cb42ed50db8aea46ba7f8c58f2525169628185a51fe2146a250c27509413c5613a8f1509430b3476c84a1054119de1d7867711c91f562bc814d0fa90a6614c829d074d37e630a86f90bb536ce199832f1bf10cc66e183311b65433604d8093004942ee9098fda8dcb01c437250ab8e2a3ad21fdd22122450cb6039844c8107195c30e85da80a7014c01480828237046c1fd81a885cb04dc19682e50f8a05ba84fc5710b4d3fe62cb8ff88d8b1ba432746038bc2180c36284a510e5422e3a08fff0e75417e0239209086e40f62fd8762a02b1964057849a8027004c9e4415580260552807c013241d3fde00993ee9f5b004c9544f838026491a7c0c01324a93dae0099370830b004c0c24f5980264d32793c01325451f4e00987d29e33004c92b4b9980262e62783c013247d3bee009900e9c73004c92d4e2b802647c26f8c013213d377e00991709b63004c86d46ab80261aaa0c3c013030d357e0098f189ab3004c8a54d4d802645126a2c013219933be0098db08ef3004c3bc4ca780263e0a4e8c0131ed5176e00985da804b004c01245c99e5a172424d49c980da3fda4dec03f1eb126260208430930340541ac822692c3181c7d6490b80264f7497949058c32095490648f99ef20fca47bd20b104123c666c8bef0d3e335a475cb2506d62c9a474c5bf0e75237e1e483af0aea22be93881a88e93138c7b446f180260a9c15180ab1e4d0f7e1ef93188b9b0e941cf831e8b8b004c06993e2898b48249bc87628943004c2fc9170882332146648c2728ba3302206c6f126b904a66589495194d022e00993d10fa500c624e84d1292a32b2010cd591a9a1d246ad401b803600846ab849f1aa5008625184a51ccd006e73e8d5f094239aa009c40d0822237c0108e39137a27243be88f7121600c443088650f721e7c4b0838d0aea06a405c88e9115e004c4c085870996131433284cf09de1b543188128802723dc0108e39137a15d40188961071a21843dc81a90172237c1e288f1078e23ac1e1808b0b9a171400d801304ea4d5c1e082cf20be0a82474ce39137a008447b8575006225841c688610f7206a405c8411081a031489188f91e0e23a2018c031004223dc4828e39235626f24b0c8f70042237c71c89bd006224142c5840e91ef38e44de858f11be104e1e4840f8aea156219fc81d235500c64e4859b12c238e44de877d0042237c2078413006215242a5871902c226244e888f711e2454c1e2836b099e16ac42f886b101a1e8c19f838f871e0fd24e8ce39137a237c1e493cc9393) (ReplayFast.packedGroup 6 0x440a4aec2ef0df9151e2d5854728b125369c4881e9297138c5aa494985da05d4729493b87821a4c84d493781b6490a495c3e9074d006600c9166924315eca1d46bd8d7a4402489c36305b64e1a46ec3af0792163c52a83f7022a3ab2368c5750bb30ebca0f45d5875e0534a394343878252fa198c34307823b6c1ff83c306620d0c1e081db03ae24dc1f3895f0baa23742ec82a90cca1a4c489892112561b44663894a9257331c4d54921998e269a489c9971292264c368c58d0da124061d794728bb30d0c0888f071a2d17561a183c10d1250121ccc3ab0e910cc63c0834307820cc449b4343a1422614495894d12be257476d83a9077e17541a183f71042209c3dc881d11fe24ea1a1c5cf0b8e07640ed85d903ba075c1e283c7068624048d1817b0702067c1af86491e3e1b5c167891286870d0c1cc89208bab1754850892b0f1524ee89c893a92bb257c850895c92bf17544dc492b8baa26e4850877d130a27141e5892a92bb0f0c4c2892b8aea3a6449549578af205341b88676929b428449b49478b1e3ac249bc5d51e51249e3dc8861237d24761d9919e921f0dd48de490789b63a5496548fba72e08da2eac789130a1e144df877f038a1e1459788fb138a4afc2ca94cf129a207c4d685d491e70f2466348dd89c626fa465c8dd0b1e23cc46588c491e7136427189a691bb23744a488f3118923762c788cb11e6255c4a58903128d232e46e88c11196240e1b5941b237d23ce7f880f31d9923b61d7857b034d0da61b483f491af506c8d5479b86761ee41c9905686870dc41b5895c850b15e474c418d8a061f52095c3790685046e0a1879a820b207c41087c70f720a14a22401f8e3235d200cc81f1d523a8c45a4011820a0e04095818d0236007c00881050b9e3ce400c402382d23a9200cc3af004600640c9891d06c207640eb819f0392098c31488d711de240c3938db291af23544e788bb12ed23561d7895891771c9c0b48dd2825700440958104916b45f499490fc8257173c2e381d9003217640eb8381070e06640ce87170b0a141c29491650b9e1764852812b0a9d063608d801f0022041485085c703b217640eb88f307020e1c0cc819d033e07244b6895f0e2e098c4c894b90b0a15d44c785070a5226444b685cf0b8e22d4323877d031922d62e781d90bb2075c32291630f1634ac2a7411b8382007e00f90a1118a004437f810506c207640eb8381033e23041318629297a462a008c01f11da00440e081c511b100460828387002223b400f810506c2046c0e0819d116a15d445d88c1078a0b6c8c591bd0676209c46588d5103a3d8ca2b850711ad24061f181d903ba063c8c448ed8022007c082836107020e1c0ce819f124e247448790a1039a2404476896712ba163c1fa9297104e05a440e8937213e2592480c91d120223bc4bb857507ea208441387b9103a4244a2b893712e5240616d8969120e0cec2ba890107ea161429588270a0e2074a2b890292d30b6ca5c833b126e272c4acc58f0aea0fd4a1d881f104e02e4754881d036a16a407484cf026524de2c2852b0a0e273c2c7857512670fd4498c827103a169a493c1c91176230445682db29720cec46b946711a924761e483c511dd004600f8105214223140e088f306c2076400881d7070202741c38199033a25b4131895f05b652e419d898f1316141c2968f630a564114a35490f87560eb448e47e79b1a37441808dae803f04141c3801e8e83030c0d146df8ea642cc1fc433187d63b6a0c6d143132d007e08d8111020a0d848508199033a007c493895f12da0b6c19d898b031a07344c891390aea1f2c3dc8ea310c243944cb859f0662515c4c7418d92da257c2e785d9038a23cca5c898f0b2e3edc3bf873c803f07640eb81050236067c131819d03320d8411886df0222004400f80df0c521d040c6918b1042208c3dc879d121e24c428387e7126e165ca33854d0dfe1c643a847e783b2075c0618cf11a6e34e46988d35005a0ce409a87e70ea124c62e385d903ae1c5c498896501863522487d091236624723a0c1110022007c06f85cf0bb21d04487818d831a2482487c1d92316208c3ce890f1266030c69c8d4b067234d2487c7270ea91b7e082836112560e661fc94c910410cc62c285cf03b200640eb90a50a0e3cb48b185288257166c39e411b870204160ec81dd03ae4d0c9ee819b1a06065c08d812b23464a341ad91b714fa0e6c1f28719063e0cc41cc8019003e04141f283c323fa207c75186df121e23b43b5837111c715541fd46dfa09a25644b480f306e235aa198c8b5115a238c45d83ad209a3a7499e412b832e18a40ec812b118222d41e2836b075a37ec6e283391ae904ae495812b031b030c6a0411ba7ba028c0cb81d90b9e171c0eb93551a06066c03e9343214217640ee892712f623146dc896d02360cc40c6839b07d20c7c39e899723fe257a198d0a1124e00440ed8023038a0f9c8f8812b13221b7c06184df1aad046e4b688c50b9e07642ec83310e7a370c0e28891132203a406183b50aea046a6e1c949118a076400c801f11e6041407992ec9b73340c46293dd032e07640ee81d723464a341ad91b711e60f9438c894901e63a9c4cb4d759aea0fd26d9c75511321e8c4ea916711dd35d685987549acf2c1c47243319ace35d41988db89aeb0ce46d98dee9acf)) (q (ReplayFast.packedGroup 6 0x48648454aa989c6136466148df91be138c5d949c196a2078461748df976a2da445b8bb291bb237446f4881842a2204074925093772aa445c8b028fbb0f5c90b80f304da3a9c38c87dc93674e2442f49b18e462b22442c6331109267e2ed8d74930f1f1c90f830491fb0efc332875911f925c6410918a92c70f2c74f90ce925b173c169432183f60c82100c3d71d523a8c97787c680930804840804890030b9c1bc880091fb0c9c0ef885a91a34f6c8df48c38f0e073245ec385004107a62bd83d7124207a4a03489f874641e2428c5830b8a10b444f440b8c424332202c40521f6102c7748f1f10a243bc47e89bb11a23c646f184e301d2267ca068ed5125921460e088fc8817230c8774409817250ea202cee90812261c4dd858b11fa43bc2cf8405136226cc2c287110e2a05f40e089bd0a0e258c7c088d112e215b41b888d9078a12548f3899e880b26ec37f8575080a102c855851910a2213c3d1886123163c7c4dd90ef117a23fc461c77d138122f647e90ef07d607040be88c3117a1cdc4a750fb8812261a78fc9bb0b1626ca47ecf1f11f943c604e81329dd33ba44dd49c7813a0682204c4090f02271a877c409138d3ba62ba8ee89e3f26ec2ba8f1e881326ec2ba840b0812163480c50cd9e22114c859c073112142ae20587d4a1430bbc3ba509b83c2092284ac09f083e13bc2465085875e4a6282bc50d249d412e16d8367067540b61e0873311b20cc434781fb2421405634787629fef076c9824f818a0e167c2a649b98e6e26e27b5c09923b202440124f5989de42d2794c59d030e06fa793c94d23f937864488dc100e602cc3558108937737844dd492f86e224ba449c3eb0e6e224a78fc40b0812163c80c4f1987d63dba78ac6931daa149481b4f078dfe3b52774c40b0812406276ec4811ce13b6e24a81d89d9b165c7db4ec78b8e009421685289d5b1c5476a4ea5808e3aea74ac44b089a16fc00584329c7310cc4d64e2b8c420ca26fcc427229137de0c787372661378e26d8de28fab1c1c3ea4def85ce0dec87f4de19bc2071447e4de18efe37826f1c40508124b2c2bd90849bc3271c3c489870b6216541eb840b0812533c40f8ea91d46157c0d9904d216215e40b0871913663edc4d84dd58e6e153a6e9c09f0341370e24b85c690ab1c9c1e7816910a937062ce90a49b732fcc0798af69b6318844e442d787d20e741cf835f0ee20b5a6d6c1f30c8209a26cec7750025364e35581be949b02ec5264d8b83be48e247cc3cb04da0eb447c4d7584ea0e7417682a31db201140124d6585ce52ea6afc8691ab33bf448e4d4d879a43c26a2c1ef220d34661f0910c9a2b3fb40d14d078cfa0762442c6d3110a43f2682c5810ec533fe16480ab250d281e3458ef493a30f1c7b448698ae621a24c5c3ad283d221e1198886846b262c68c82351bc5262e11982391a0926166eb823f1bf525de1d08edc92df0fa4774496d89c644ca000c001140d257e000895e922b000486640838002020a46cc00122051bc600086f08b8b00042e2408b8002022a467c0012925004e000801282ab00040aa48cb80023fda462c0011d8d23060008f80915b00047b541858002061242cc0011eb11f8e0008f268fa700044c5477580021f4a355c0011e31183e0008e2a8bb700046d845cf80021aaa0c3c001030d171e0008d5e87fb00046ac433180023532131c0011a8907ae000885883b700044e841d98002176a012c0010049075e030860e80230134678400183b6233c0ec800103ae004411b82310b9e171c6ba809f0c99076e0ed83750001076e0ed81c71309076e19890a1118900460cf8010825f26fc2b5932280af07848774011800207640eb93ea8003245400883c11db6075c0ed891500220a8405c940512de25dc2e785c703b20f0c6dc8199033a067c1c082630dc6447c323878b07fa11541f4877506623c1c3ac88ad025e049c00088c112d900060ec81d71aca232c00088d91c8e38bc6f080571a2900060ec81d71baa341c6fb80010fc607aa46cc1d7067236ec6d68cff1b82015e01a8056919707646c98d9d0672362a456c96f12ee236446588ac9b7324542e785c703b2075c13086e326a925be48a80110b9e171c0ec81d7038e0e244b793549a2f0eaca0f497783ae076c48a801107820a8478381c91a2d23be2cb8f1091830e041b088ef12ee0cc4460809d11a936ce1de8ffe9b5f439474e918a919f0cc44674d7583b2075c81a4d4b83e646ea024d025009214b26a4c5870ec534e60fc8fac869f01ac01f85fd20550d2e1a7834b074d34d609a805b0f1903ee02d80a901f534c617691049a5701e48164d038ad2159c7b6834186824c8a678c317207d2d7614d829706992cbe76284c694fb2d746ed4a0787c209d4166821f0782281c87d8d44940f0f041f082751ea63c524e7c3711265272e1d789c58aea3e8a4dec59b137925ee1d5897a937f160c8c741298b0a42aa011c3cf004500c60188128928716344a149bd83064da20eec1dd1bf126e61f48a06919b0f6446649ad8afa42524d5c3bf2095269e2c3945a8bd30c042f44997874638e225ac4b52029264e2f989bc93231a048f6434587c20d124c7c3cd2401262e311923092f70d8c9c0497382ae50224b4d3d52781259e1d0941492cb17b49de42b1879a0ac23d9c3870f65257e2cd8f5f2092) (q (ReplayFast.packedGroup 6 0x287a674d34f145d33162b1903a8d230e948e746818d221a040ec4bb397660092660d0e31d8a122263bce9d284131be1738739201d31b689d85aa98af138c26c8cb8987b10dc82c85f10bee460261dc4450c7a121261cc6e7054d30be1e583d52899306e3bc80b69823137c6574c018b5623fc26c8cca97ff136465d47bb87ce364a091c5ab0f76048a5f2c59d0a0e4cc46e0870b0ada188439e81db221e1264a454bcf8b9215b25e0d14d13212ede215946897671de444648698b1a21a42d484e319712ec626f8c768dfb143437e4b77a1ca311258cc18313512bee1c381ef01224452564c3cb2672439460748df8302237a55cc4e318512aa63448ed89383306c9fa8c08936709d4150495189b231fa478c5710ae62b9a46fc17700491f7622384868f130d9c95e471f80e60092149c1c303cd00860f38a630f121e043c3802105262ec40618ce9176202ec61c871f06fe33ac0e18b7716020df45ad863303c20dcc7078dd924564b3a38fcc6d06ce1cfc6368bb70806385a149c02103ce298c3c3878105260dfc1ec857503861c7c2718bb319da2c0c1da91230f964e243ee8bfe8e3f50dc2ba91330b522ed446f89b3152d0a4e38f83db0aea070c4788bb319da31bc58183b50526448a478d4370aea138c8999165176a51bc54b471f8aea237c89187cb179e070c38f402183ce1e043c48a6307fe100c47882750042070c4a88c39160233ac1d98f25217e1f2c636891d26b64d8c6604951804209d43c387810f120eec4a889c10d263b549b1935720ee47647df93990de127062ba9437138216a442f88610f722aa49c48ab91abe2ba2554ccc5123a30f24a8d43704ea15d44a886931db202e455485a909c62c0c6768c3b271631ba554c57510be218475187b9185e06a479283b3187925462ba9437138216a442f8b191d462ba462b904d198923c60f3840307fe1e1c3c0878914c6070c5bb943711e215d4564871f06562bec2ba885f10c23aa43dc8aa91fe203bc075895118022f0433a9455026a05bc0a4925495932ddca1b8ac9179e217c57dc8170b5123c65f28ed50d262ddca1b92a707062bec2ba8c1111e2138c9d68bfe9823406c5e7cea91d463fc460090e5179d2f965bb9437138215d460885a917ca217c4308ea91d461ee47f8891d18022f04872893d179d2c6642f88611d461ee448e8b19187933362e692e697cb330c66288b717c931860f78ec9054a1d6492c4afb8e3e15c457d4ac98e7e2b244d891a1157130bea1c8b0498232ba42b9871e96ef33ac6748bfd257e2c02554cff122fa30024e0d107155233a2478c5ab10be3aa483c8ff11801205e8018cd483cf079c3c2881719ad1e6e1b8879b2365205e6468b7714c6205c60890fb11e2370c1d78ba5018630bc66c83f71d323334579881f104220942aa8ea91d46440c3dc87f5036a06cc86b8697034603a40b087190e4641240a18c6107c2222c88582210416523c0ed863306ea3c9412483a5073e077c19389c0985f43ec14248f1a1f63b541d78cd907ee207c4108af31d523a8c88187b90cea45f4826869711e2058407487190e464124630888b04420cc40ed8c2f212233326e1ca6311e2043408590131ae535d61c9833a96ef32340f38a6316ee30463bf81e685f30be44104b77996a331c0e290fa937f088477d49bb843e222a40bc1c503cf33540f38c8d14c6205c4dd412fa17226fc09794331b85205e1e58575231d079e0f38b77191a205c37a81cc902f15d440b877d1e3e16342ac4bef875e22ba37aced5068617f41e086871db2011413a90a307ce40fc9be91ad0dea173c5c2c99103b12dde64689bb14c635d43684b19a1ca30424ddc1e7102f1df466c42f98f724b2a0f3c1e719a90b863fd83ab078e09b417c920a83cf0b843c541e583ca079c8c4471f93762c12170ccd70e3e298c646881711ba2bcc47f886110d61ee43d1913907f2462c5c2837106ea2ddc1708b18902f323438f81cd075e09d41e08a63102e1a4c48387b910420fe41fb83c518c20dc44ec8c2e920f15d4a0380b91db1205e65a8cc7120e0f1407492e918c11c7e66b8c8d14c62fbc1d783c707ee209c40e88fe8a0b051c3cc85bd0e02141438f8816a4af05bc92acfab001149461e585751d31491e37b813d827a144a921c68f0cfe076291fc4e30aea1e9291cc6ff02864e1a316c62d0cd61b52583cb07231548c69c487ca9893327c3918c48a2cb45945da5221869a1be4990521f876606a290bcefd2595444e7f88ea910be163c2b99112a4234794747520f9dc64e52900c42d0a5947fe36992c10ea147ee9178f8aa3db02e4864405786e6015a7b5c6411ed6456a78fc3cb1e3d463e74c8ba4938327045d250f5a1ea15b28c4c797102945963918b84a2c7163c579512b89be44ca886c63306e61d5a809d01315e526c64d88b0498af33143918c568f4b163c3d28ff0a20f138c8fd51039d46336487e8af2a1f70f2c1e48b049a6b0ef41534405880a34d207dc40501f51c0e2028702a1df10148954009880a00223ccc4050f311e36202878c902b101440a486d880a21b22dec4050b791e5e20287968f1f10143c750cd8e463182855c6310ea9428e1f3868b077a09d44d19039243203742e7929123e1422e24286212409420620a85189e3f0f1c6004ee98d2e4c7a6f1c2db214535d626c8cb496a3) (ReplayFast.packedGroup 6 0x17645348c7719d117662838fa71bee22b43be8a3d14b2240c533402b867615d42548507005628bc74b859d0b0a15b41e083ab0b1a29a478c8df7016628f4a4e8fa7078a462c16d8621088e1cb4a1d881f1042171c92180b9101226d429544a98676298451790910f72208474b8d7526710cee015833b0bb22f942548ad50b1e15d46cc87b910c233fc2d44d99923a515463f8d1782864c92254cbe5067600ac2548cff92a2138c1fe8c9089530cec01585d917ca15d42d084a919261e2c6af83fd18fd12a62838fa70b3a16142b6848f07823c644568c7f1f02247406291490fa210542544ce3a122163c60ac7b910c2427a5f2c5d90676322c483c57121221ee443091888bb3306419dc5d909c60cec46e8af7156e0dc43be84ad15f10cee01585d9182a0cec1b889070f9e1ee44058821169a4d3c99c839317ca4c1491c932497cb136462a8df717fd241e2838e9302864c9462b858502fa1e84295877d17c90cee26c84e306e2241c3dc882126720e4c1e3833b17da334437a8cb2920f15d42d09407212202e46688cb302fa1df44834c158056176427184d90aea3094619868b19c6208460a87b9185a501c05c90b899c717642718c33075e2754607910f23b633fc94e8c34982b209c40e947f0efa30d22ecc5a10bb20732608c77512bd241e34985871daa1e2c89f905509da132426381eb224917662d08907182217642ba8d17182a334a608c59d00563c641e08c110a0e16142b680b3293a3e9c3108447115a1cb408485c72486452421380e11db130461e089070b3a00ac608818f0e6e091c3be854d0a9e3314286844524861d8c82a87170d76352c13a8d469823304462f8c15a95e4242608c37107820ebc2ba83c520960b6c8c591e72876207c4108cb3017220243498ed5136b1bfc4c34907875e15d4483941f1869241e2ce89070a0e37dc60783c506d63e9c8f388ad1849241e1e085ab10c221ac3dc87a32596462c6128c0f0d263b543be8247227e415448386ba8d630daca1d45d9878216140be878b0d121e845f28762805700ac524802b0aea28bc1d585d9220e27b44988e9722cd176601585d9145e12dc2ce89b5169a33a451e933914d20f1c12386b1143d26d651785751042209c3dc881d2122294c53084d102fa4cc48d78a59115a29a22ecc5a11fde00ac2ba83af182a176488385a906e226d4430886b126627cc3dc87a3078a424485f89bd13dd176660a802b0b42304428385d90fe23c643c54c118b56218443587b90f4642448138c11269e29b260ac02b145d30460c78d989817163453449b98b3626e2596cad721222aca015c5a100560732564d0911831270606e8bb282db15342a481811f9d00ae0b6802b0bb31a242c283c10ec61df40be87a117c916e621680dd098d05b6015816d09be308c63c8371095a1df4608416d8bb216ac43087b9182a21943db802b02fa0f0434486c3035a1df44e08ed5227e41540b686e9159207ac9298731181603a43f8832918f64ffc898416d893a0a0c2998dc91cfa2cb42dc832b02d927064e08ce28bb300ac3d085d89c5715ac9f44bc58f72501a3d0c3c107ce1bd41a18aa9164e3dba2ecc5a100561df41e086890bb213dc76a913f1592494c3988c0b0e2e03a43f8936d24ce17f463d815f1f2602e49d883610f412b2689f817d1f4e153c28683290e2e3dbc2fe90928bb300ac3be817d07821a24564910f0fe2499c2b1856b0ec63aec9f485750bb12b2659685ab178a217c4358ea30f462b22596ced50b0e494c89293e91d4a13223c4c789165933fe33d817d0b3a1cdc12390ff06b60e7467f4d998e6e41b265fcd990a2e386a63dd2b1054900ae2d08c2b0055305663d9091182900ae27e817d035a14cc6e4878b223e3c6483683c10fe21cb439987370a7a158c92193651cde1d8c9528063209e07aca01802a8fe305f42ce8fa71c56152a3e4c5f30c8d075e21a85ac800b37242998e830a9e0ce479080051c021f243f881d698570f7c2718cac976306e42a74b27808a3e2a4e0cbb10b5621943db88610f7215d459389c08bb317645e2c575197e2f1461591898b4e156c3ea4b27923a51540a68c8093832ec460a89c1182e443c0c780c5260e03a408e814300fa02040d08381164d338e644891d184130ae43087b9197e42445e2cc2b19c62f128c0c04110e145968488a2aa04f292c8c58a3e98173c64887873c82d70e6c81340898a1a1a02015cc0b1c9a06740cf838b1b4634841188135005605ac0444cbf997e326c6718bfaa277490c3b14bb397660354012511994ce135c52c5115870e4722883c58f13d9440e2ed81d903f64a0287dce01065e393251cca39082e28ea495c27512550ce66e4854f1d060ce47908e00a17f28dc51489e720e30f2499c4f738dd237d244cc75711321e8c7b94d838b7e360a7b9c3f91491360e2e185c105e63dca6adc58f275d348e6ad8d230226360a836c54f207747dc836889085e30bc4882501b9c5a36e46b64f8187d6166c0dc80b320263e0424d824720e24a926f8cb991be1404e32e936ea0071cb4399924311961a449524f298852013a5decbc706ce2ef278fc191031200926e1c1ef1d4133fe1d28cff054d061e15382a504ee07ec0fc81d9030e1de4794850d22311a1627184d9190d19ee33d868511b21b648fb4d938d52198a676ca670d3e)))) (q (q (ReplayFast.packedGroup 6 0xce480e875a823b00145248155005616840c3811d039a1a2c78c8449129e0cea08ec005097205540c3868b005637bc1de85a1039a3c6411780e90fe219ec29e8771067617740fd8f93240e047225cc4df18f10476345849d0d860bd414185ab10ca1edc33986e922ee31ec36b80b909722ce49ff811c8ce739f46ed8e7f1a42194c339802d0fc9061e0aa85a100560734348818686671d3c199875694a316143ed475b988e310c20b8c408553138c6484155805616840e6878b1e320aa42d0802b09f61d6c2d0802b0f16073478c878b02aa1fc439687330ac6294492182791195295e1de8ec29433166c33f868f173223647af4191832206245d9496582b64c923d0c3c5078e28622adc4991f95048624584890dce416415280471f1900162d081cd024200ac13a83bd02fa0a542ce87bb03f24d9c00241218ab61c643d081210aea25921f1c3e318dd240e6fa8a028ab7001452b85a10056156c0e6817d1f4e3314892854f0a1a075c224c17d198a449434584ed256a13244818b4283af3b54389868b03ae11245a19267021210d406a8ef696870a541de8f6f17660e8c76141d78d160764796899100161b840eb4a578f4227362d0878a92d304344c847a18efa1e824a7c4ed077a07ec210863f1f26481c246467b8cf605f48368cc5224a4ad427684c91207035408447a18b4200ac00281cd1e320aa60aa872d0e661a043b88991095105561f5817d120641b2002c5a1039a05f401582950b3a0014283815b1f6e152c31082a907ce1eec7b7800d00160ca448a8155034214b418689cc85530014015940f000a0aa42d081cd02fa16747db8719024215d488c8a56855316840e6802b129e07340be859d1f6e141c2a58621055213ec3ad42a986523c62002c5a1039a0aa43d080048d5b0ef48ef41878056168414a81cd1e3247dc9338f8b0d5a061a348c67b12d100162d082a900561a4400284cf039a05f409085750dce1b84354871912d2295ea388a6892d307341de8f1907d61cb4399926724f23e341d281fb201d1aa666291250a9e508c22291dd06611a467ba8005855216840e6817d024215d401580050d221aa438c8965a95229a2463c6210c2a122a354c6890aea0ef466291250a9e508c222833104f22764331944b0d2e0a9c05c8f610d622912348c1cd052a0ef478c83eb0cf6499c7c58c3d2252061c39686a90d22170431f90e122051a463968771077a236480782790d220a8433193b1016634e2354c19f23e612344b2900e830f19ec1f5859d077a47dc3548186800b0aa42d081cd024215d40158bc1000a1c64a548a5714da297c26884171cce226621785fb12d100161548689024216840e68bc102fa06b40158cc50a9e508c790800506b6512c44c81a100da3f3c79a86ea91330ebc46340058dfe153c7908361033e0e1c18b800516861b5c3148898800b153c7908e01000a532c6904bc19e3219ec93384311f1628e600d8a588553168427d8a390b42073401589cd005616840e6817d052a16743dd815703f20f9c7b783bd04ea48642ba878b14a2026c0d08361061a2f04399924305520fe405c8bc510412f068fb8cc50eea1a3ca114a5182fa1fc483685630ad61dc439992430cc6232a51cc5a1005628e43adc1cd02fa0a542ce83bd0f16447c78c8a5112061cb4399924324ce3e2c5e0875b0e26400c807831125012f0693394230ac6152c22387791a69240e0be83bd23ee33142a792b50c3a3f14a3c8903284529460ce8a510e5a1ccc9219279074a09e4807902d12ca47ea528c17d052a47dc2a792b50c3a3f14933877924f128e62d081cd02fa04840158a511b9216ac3c5886b1bde08bc3d1902723b63d9c87d8a391ccd2ec66768a6886771dc419d45d98a0e152403b8fb68ab7160c28385d903990486090855b281e00aa4a7c5071f4e05f46e08621052a0ef478c867b0e5a499c0398f930ef237840fd8d9303b1156e090855b0b42073401585830a0e17662ce8bc10a0e056c0be8fa71e263d8c4678dc08ab7168409081cd0a0e00ac2d0859d254e16143c5867f0ada4dbc78c4519a2ae028c84141218b4204840e6418f87960f145674121805604840c783e704ea0ef490c89a30b9e0b3c85182d324f2176c31286231761063e09083af0056176447f868907ee207c41088271d461ee4427881d25962f2476a86ff0e261c3428c8be507c6063c637894e8a3315d4a0380b9213e16ac2ad84cf0a3210542634be599a6439462f4bc9997651fc65948ff87960f1c5fa45d98efa04862d0878b02420ebc01585d91bde315c2d5886110d61ee43d192cb13aa3152090c5a10f160ebc0158def024221ac3d183f710d30f141e38bca824300ac6f783af024223fc4ea8c6482433c64074802b10d215d441088250f721edca038e930172050c2c38ed50d2605f409084cf0992131c2b58495224a233ca4e41218172048403e81a1062e0a924dac6170a9d240e1888f9290d315d4481886910c21ee49658c5719722f8c45b8cba90d30ebc43483f707963002434c57510421ee4965886892070ebc0158def1206218443587b90f464b2c4ea94cd1791240e62b85aa90d321a465d48ad9daa1c4c3868c108bb30f9c13a83bd1e3224ac948810302021aac69c93668953161c465433b93222362015c33b149216840e6833b0952141c0158fa70e32) (ReplayFast.packedGroup 6 0x185480090150c911f2653e84851d8a1f6c82c467b888a11ec53e901b215e0a6417592428ca3024c04d856b0a1e1942339c03d000a070c2ba8781129619ca328cc1b122913fe0028403048a00f467c80b909fe194406e80d50386237c0d081430cf6138c5408bf31fe215d47e181a48cf7382c3ad8191208638a424385f10635194667c8c571c161d6c0c88e2923ca45a2313c59b048d13fe01e894b1c4d131624584870be23dea25cc50d1f65091600292df04890f762e18650848b2f140eb8005007a070c20187870c9e30ac086901b0eb21d0a0f8c2a70dd609e4a4341d78f0200120c8c2451a1900f600292df007904e639c835a81c3143439e40438b9a3b2201ec043014600143c3803d008600141dc85a103860264048819703362ecc14a9105074a13f461587810d2604341518993203500f609c85850086141c01e80a3033642f203dc87111361d8a01ec041007a14a2034c06900da4292021c139000a0ffc33d83b9008601ec070868b1b5a4d040c88a890e621ce45e081d9054e264406a86dd034245842e340e197923b54349934103222a2439c896903b501ee09c80430cf600142d087870a0e0ffc1dc807b19f213f4982841f26460c4c95281db088a18f4244407b81ba035446f81a10b8e01ec2238a7880f742942a7807b0b36188c9638ed4808704e4002867b0b4207c43c383ff07720f7427d8585137a0ee467c8183008604340eb81a102a603843bc80af1ea612e446384450c7a087431344b98b0a490c3b1866303b50f760c1894f0a9e1614398873924861f243b1834d04f2076a021c507008e010c29441f18272001433d85a103e21e1c1ff83b909f633e43c08585021a0f747e491e51686007413b81ef053e0e9c831876287bb1614283852b0a521d641ee848b0c7a076c96382791fb2198a1eecf0d1f8e099a0f8c5a109ee19ec25c8dad000a07c421981390a0e0ffc1dc8cf9130a479407086e3003a09dc6e183a7271e3cd4831946d0a9107c600581f107ba4fe412f44b9800a19ec2d084ff14de33e209cc4c5097204e40c18099118104e625c84c5027200141ff867b16ba13b45e4810d0d264d044c8819115121cc439c81d90c862c9a5e4c59b048e1cdc5e4819115112f260f8934129023f125aec4b9098a04e400283ff0cf616840c184fd0d161ba43708dad2682099c4c88a89043a2e6225cc4b901462d725e2c0050b421e1c27e44b9898a04e4002867b16ba13b45e281a10f023b542c38693021a264425c91c70c7a232a25cd3a324a612e42a7847704cd2f160c08177168607c45d94b5d800a1e1c09c85a109f9131609c80050cf616845ae92d303060ffc1dc84f709f61ba46d68121098a30e42228bc1874a09e41ac8b998e6207624aec50d12b92d7609c85a125a6001409c867b077216845ae84fb0dd2504c0904b5d9eea04e25a1c3dd04be18f478e4a8986b62a241ac4b2783e60f72544c2ed04362eca53ccf0d14f126168f28267130a172c78e4a6fa3ca0ffc54485cb130a1864537825f22ee038414b937d003a0bca4c2c3ff07724d141ee91c701c20a5c00e9394929f3c8453c4139800a1e1c09c48c18122261235ccf2121060d6a262c94f0dc60a7c1ee4139800a0ffc33d83b9164e2d0c5cc80dd01aa028c46f86b90272075e223821b00f504e635c80a301aa037446f81a11766230409c92a506b20d5446387310b0e07642628b5d0c86075a35cc0a301aa037446f81a11782111c95a93a3090e231c35c81ef241226440f59096978303745d984b904be0a5c7994b99964e028c67c4b43964e028c62b8b270cf6001467c80b91686070c2ba85ab10be218475487b9035206941c683b3028606840b081831e1a45dc55b858f03652d0e243848b008e190c21b4189831234c259cc1ef19992c9e6158e2695133c743e44a79a9121f224c2c19b1a622eca4aec73112b91f2613387c904bd253e1dc81830342010c7e48f8d003a07bc0af48ad84ce097c2f98ede91333344619904b18c91f9677a8b2705451e9657c80f317e908e66878e0d047237ca3add3fb1c1511267068e31047637ca11ac449046a2612119ce4d04663802354c07100ce099a348c10b038600122b4c5610ad2132a33dc403000919ce1f187a5163d17e62ba85dba2f216a225ccf0d1f2e153a224c2351a110f8e5458a79116e2a2219dc2a70bf20a820ebc48904d2410a0aad3530d0104769b283a68057138c26c8be8800b0014524811d005616840eb8155214607320aac11d03ae055413a800500560ef42ba834315521a240f791e524f2206496c83e7224225442d4885f1d460ce65bb8c92845f1b9c89485da83af05544e641878b3a05f43dd4155823a00ac45682750b42073478c8a1924f10476015811d281e055208ec005149205542d0811d0d1200ac0c385871daa1c3438981d7039a13b414a844907c64b1c31088c7293a24542b580d50991075e00284b90b56218c3ce885f1d46168408e802b030e3b54389870d0dfe05540e681d70e320f8c9638b770c2a31f43a787530c6a0d846a28b4083af05f476a870d0b0e153c89281d6830f055408e8689000a00ac2ba8951030e16ac42f8ea317ae08bc6498b7728a6060c38c86a8845f254434b94191925061e00289510056226463c8bd70b4213dc2ba8e67039a061c38c94531936105c644418782fa)) (q (ReplayFast.packedGroup 6 0x1a3c2f787629d4316544b14d4b87821a3c6a54e9d865a187479082d09d1318cca5e4e5b891a185c24346a98cea1aa48be4a1d878a29e2015c02b143937e61f2877b23aa0d7a6fbc4e313d52e0651d80c3170137ce13d80249be30de497c421d8782087215ec2a3057a1d8a10ec2e7254a08726f0d06b16fd087617383e506f2429c1988735043a3d3a69cc27b1a7137561d2839f06450e5e1d581e110b60c0e1cb83029b73457450847af8f1e1eba54fc72b25162a7a6d6c6890dd536663938ace95130f2c1e48aee93ab2a244ea46bf8d7e16aa337c1e114150e5633783949b270eb41d58a0c9b0707d41344d7586620c9a61ec26315510e561d693a1072a30f26a2c6af261134e61f08f869a631e343d34cff81fa33b607f802491130854444907694330fa494883e904ea286481c8ea101ae07ee0fd8df099d30f2c8de4ccd87c209d41e08aa90002035c06880ff004a3ccc0c44c9b8002049c5544c7b89ae2bda63bc3cd041a4e6a637d27700491ed63da90e48ecf16349da876698af135c26c8a2498833bf44ee4c3da2ba03349424c39a04a41ec2944c2b88d21d5a419c8331029306e2c68af883fb098c92182a7054a09e43bc81fd03b130068ae8b8897ff0cc49274be98b0a37e24a8c95114911e963d28a6880f7012c03d4be5879e42125e4c0371fb916962c585a48baf100c2eb44b7985612da18ccc5722310c3e18c830e978b11d476e434f84a20d3a0c7c3c9031d2aa61e08aa897830014010412b87c204aa082c3b5020921ce2f088728b4b15c42d24b5d87924a5a301c0330c052d0e1f391f0966f0f043448762964f0ebc7d14aaf878e0f2c1e48aae955b0f1c1e48aac95133a748724a7d97fe29a253cc575075e24ca4cfcc7f09a231e2458d15d171d08be1178c448fcb324426b8c7e8f8345745ca46a9826a03ea2edc7c1001112862c78ad488fb4e9c1fb431d878a46f2140c3c723f9091e140886a845f412c60c41d784c63b2200bc499285900160028787000a267c1ed8275002e0ee40e188bd03ae0dfc0c181390aea1f9488384a11eaa08bc34993631daa3bd410a93571dca444437886a9017222c435b8ee712aa1c5c32e81a124de050c26785da845f166c1238737045d075e4cf800503ae0c7445e81c30d2612847aa83db04ea0ee477a920f262d0c760eb8005133e22f40e183db04ea005c1dc85a1080613ec88c831d05323df47aa92110eb20a8423e937c863b0c747ca475b9ee61d6a537c6170a91267e0028787133d281e8a189e69383223c744499f802e00142ba81c3220e075c50f85a710be3a8c53390cf14d1264e5308a3d209628ba4c2c6330e9d25a6020843692c3369411d8d94929f1a7ca5548b18e624d7244dd35d1ff6226a3f2c0172232168427d8e268fb74ecc6c046738b0610ac294461f9ade045c68745f9847625822c4c197033644145d940e181c2153a23bc6510c9104b61ec8f52824303bc0758796807b450c59b4017800a1e1c002803d08ee005c0e18121116201c47478f168243001401e8477002e22f40e1827507720b240eb86931daa4d8c77a82a30bfa4dfc1c480b901aa237c7718e8f0e2e02440398507115a152c9d8841f090e16240a184cf0bf1005e45e83db04ea0ee47ca812d0942281c34580dd01aa0a8c30f82070b86005c10f8121074d005e96c80172729187e13a8ee5042e19cc2e744a19f2a04b430f88bd04ea0ee425088a10d263b8c76a93631dea0a8c38b907726fe0e2410b80d5233a171c351c8df034112860968f9507b60ee4351837f043e43fc17782ed13821282351c3b907b63e5409686a30c3e09d43ed86810a1a4b6477f81810aa51a8e13a937f0d451f6e7ca812d117a0f6c13a83b91dea0a8c06e86a325b2081c00b8d828d4709d477282170eea19ce9a98bb288ef001401e83db04ea0ee423b837f03063d4c09c867324860a62339c0050f0e11dc01e8005025a087c7ca83b904ea0f6c7a984a120ee0dfc0c1813903ae1adc450867f0546011481545538b361dc42a94477800a1e1c002803d08ee0a640eb8403117a070c1ed8275077216849be8759242213ec62b8f7d1eaa0a8423ec2f31dc622c472d874288ef00143c3803d000a3e540eb88bd063b0f6c13a83b926fa3b8c1799351094104e61108138853309d41dc87e4848b1d7c33f907e845f0b241ad412185de08844cf403d8532133c122803d000a0ee42d083ff0ce6070c085831d09da048403e819b032e08bc05c8122824313b4374840307723dcc2eb90430d46048497b81831d8a056c0d0431d8386042c27d831d0336065c049809b0fb50c7627d81c30216100c76a84770bae37d418e91750d4511de2c38ed50d2611dc23e9001256a3f642a784cb02ee2702460c1831ba9226e92182a68ce700143c386728d23141ca5b42998d220a62328c4450c2a153a27fc5611f710a66002878709fd08be049809b0ca219ec15082a7215e0a6490c83111f0608bc05b942720b119ee1d281410ef113fe00281c309fe138c6dc8d6e89ff13fc0cb819b048a024c04d803d0cf61f6e5d98295220a1f261d293628cf713fc0cb8005048a026c0e1867307fe100c01e83b90fb64cfc13b81d7021a19ec9be854f0df21f242b185610a951f263e48615200244ea3edc1970136070c1ff8403077219443c0810d0cf6153c2a585610f92) (q (ReplayFast.packedGroup 6 0x5442c3811119aa333c2c991eb134e06cc02d8165072e05244db872f0f1e1ea43b9838104062d4c31981e11dd609348bf864e8ee705846e987730c9e2d1c707477382c2271a397c0f517e10e5e1e483f1104220243fd83971b2e0e045a9415182a20ebc3974397872e4b6c87c472f82860f24397877302b62dac2bc939f034d2dae6348be519c11dce9c28c308e5f0f241f88513903e3aa466a906b18c505461e491fd07de00a40a183c9075e207c4108ea90f724ae40d9816116d60f942c3815b02a20dec97c8faf0c461cbc487851311961dcc24a856c93a70dc44e94b6b833a30c41b88e0c921f19f4346860e875b245c1d6896319b9222634684a88f670f8444446ad86f6370c0f786ad05aa09dc19d404380520c740ea80430f662f443be8b0718091ece3be8cdd07921f84631836b1d39010e3be8689078230c466e837b075e47d43d988ed1d920dd40a180b900851fde8e382790e1a242a0eac2f503aa4d7c18e802916d6243a15ec809057a1fda487c2f526be243c0e083ab15962aac0b8881f1df90af613582bc96d71df490e83ab07821a240d689211dfa02e440f8821054a0a9c3dc880903be09ac8488b6b04021f8474e8bd096d731cc67293590b0a1bfc59b41d580520c740ea899d83822bd20eac57b06560eac1e08689035a0f24961859506e2248477e867716ba02e405f80cb103e05141538ea904d645f43e3805b03aa1e3c3e2945d02dd1ece1e481ad12423bf405c881f0ebe0a9a335c3a1074a0bac0d8431d8f6600a45b5831d170e0ebc5f7836b0efa2ee42ca8ee906790c7601487b30cd60c7467481c124b924d61d6882916010c76966836b063a4b320f4c1e91825244e1d5938b067a0b1c00c490f8efa34c23d9c02916d60ebc3be81c1273a243c48987b316f22a641bd8801129a0dd458d47b38efa07049ce91bd06c20f840e0877d06ea267455d8a87077e0b9c04e821523b204ac8ad91b70f664f0c31d817f004a1cec13d8f529227070415681111d6a24d454c837112253ad61b8877d03824e748de4d7182861bfc6a7c5851d69243e3be81c1273a2ee45848d4f187e26ac6728d71121e2d7a6b8c37b05ce0f8410a812b236e4f0c38c81611ae233aa6a7c1c117724e74772494d929a0fd25b5c0290efa353c5b58c049dbb00942e38be896d72dac1e593a0871f207c41087c70f721fec16c838e9afb078459a4d4fa2962e9a698c1c116110b9675187c7209a1c6c1724bef83822a6257dc51728c900a60148cb6860b43bc2de870305be0c1250cc57b17dd25d61d783cb11ca2084a52891288ef11dc3274971875e3b72489c595075e15ec1e588e528762d7433b881f019604d4754889f81f606d23f0c3af03a607544ba87f712e100a682e80288ebf0e9444f41fb878209d41518ed907d24a440fd4667876649ca330c3b321121c1c6a7432185ce0f0439a860f06620c820fec1fd1de2422215ec3c1057907f60a681fc80b311ac02c84a28bd30dc47bb44a38f1e45ca19dc15102ae00920fec707122500a60148c8e83af0584074854d0ee24352093c58507660f04a2a81a9028602e429587591db100a666e8cdb038200a457a404380862d4a014c3c90cce0f0401483e904ea0004093892127ce02e44128ed905420cec3cf86650ebe1d6433f892b03fa166c50c88d926ca15b47af82450d2e1ad4809800d059a081c8ce824f0266133c44786cc824f09d49af927525222bec0eb400184ea0fa41e08001024e3b6419d8f5324861dd4110896e8053199c01481fd0b360f241e0857b17e2318c8c5836b1042209441189210f721fd43cf879d017223b40a185e9186212445a98633041a128c3aa82490d2e1c640ef877b07420e8c6be83268bd3050c1e0904b199e1614283852b0eb21984a5341fd99aa2f9463140298cce07040148627030626f46f787370caa07f430e854e80530f241d7857b17e226dc66a859307ee207c410882510463aa43dc87f50f3e1e740da81b31d9223b407a80f702ca032c20287e100520dc41ba8c3109222d4a014c28300522d4c31984a30eae0acc2f482488ccf199c66d489b87024852335c3c92741199e1ca8ba6808707bc1c3804282cf1ecc012402d805a059a32acaab17ee2f0c1b890911d964f9a0fec6270d2e37bc4de83af078e0fdc41088250f721e7c76488ed0172050c0c481fd09462cac8488b58894718cc25141fd8e6e0f941e08381113643fc10d82ef03f91546970909089230f041c3855082cf058c0b3878f0f1a1ea43f0808503da19ac930405582ce34c402a427189221a6c33382710ca92f961b58be49dfb459c1fa83c715551f5628187d493a70dd459547958bb6053a014c02900a7074c0ea87c6805302a41188381013a342c0148d3100a507e60fc802480131e54004481186ea0fca1c7c9d303550cf62ca83c90e460dac75390d701d2229c45582d110221e8c105838f06790da61e383689d3b15ec1e58921019602fc4728677103e3aa475186cfa5161b3a225ce9d089526768ae87cb079626748de48058a0620148584ee586e246f276ed09106de3fb247bc3c706c60b6c47b91b491f30b6c47c4ed3a6c24d3a630c3b321ed1546630855116713b262bd94068d9f19d48be904d026a03dc391925689471b3c2518ed2960f1c8c5834d4787821d8c9538d4687070e0c6a34ec38782) (ReplayFast.packedGroup 6 0x10444038a87126a07842838c391bb9201e2788371076216544728d6716ba4c7c40f871902c21a5c75482ed22fa226c07489bb17e1104600f86870b0a201c5f84019843e0dc4330801f03c61df42c28bf1063a104400c8507169630e44ebc1e11bb9087e330801f03c61df41d8858519422c246028981273a0dc41f0868709e2201c5af81e107e2207c4108ea90ff6245c0da81b301d20584176889b011e087c09982cd01724372403c4f1013a0e0410a91d922b6097c44d864100160822330d2e30cc2323a3b6c39d14e10bb61768153216d198600f877d19ba43b4136832b076220a48da881f10423aa43e394a505ba2bd4183c3b122fa0b8433a80f701ea032492b41e3838e078a157c2db0cc1078e61881c10762078c9af89d7055e325c6508adb18961c1c0a682db0e460c1c9628806855f275c0f182af0eda1dbe9a78ed310424d24634476d98e6412c67242af9596412c57e41e398620704157801f0efa078c64b8bdb19422b6c2ca876d21222cfc3b787ca83c72a641b881e311c92a666728c0506e21c1c3ea876d26e633ac5af82d903060e048db42af8382275c54c8c8f076247d41574a99a1da0ec46508ce506e24d1a4ebc77d003d274e625831d18b12606650831d1991257e34384f111351ece543939315751dbe1eb876e8033085400c476f9d523a8c8be867501d2058488e876f0f6500661e583af00322a648de8aea913717141cb472f8c660dcc397477796560b6c59a437786ee0b9c9fb86490636185446647738e26508a339c67319b90546283839f0b36257c608872d0e1605423b6c707029a424477890f8803f071c00f472f9c1e41d46ec46fd86da4302050c0a109de04ca339c69f17e1007e6478cdb003e2e9a300ce5b03b50d7e2c3837b05ce0d7ca118291121e04aa1afc3e90e260d7a289c3e50ffe214c15b820b27c218047a743ad8b3e19f4346890f00261dd43ac9010803f007c4ce4397898e132421684970049007e00f89170792144c8fe88210f72207c7518ea9075a0e5c15683af022206d40d986fd0ed6529438c8a511632333c631857902c6069c33981a88dfb0f2400f851323fa207c75481b5036620843dc83ad072e0ab41d7811113ae29446728579034e06a434ec1350ce7052c07d4513803e245c1d6839707920fbc014851323fa207c4108ea91d461ee40da81b30eda1dac07481610d2e1c64157854f2152412444582211fee3c82289c01f19b90eb61cb801f07920fbc01485870a260eb48fe881f1d523a8c0da81b301d20584339876b0e3226a466a92d718c519ce675906b18e60f841bd82e71352226c97c82910a5f08847ef45138b2a4c021d6c01f18623374a2e8cd4872f007c1d68bf085c31ee417081a282a34c140b6401f803e0fbc0148151072e128e251867d0d1a304446c85058e1a415a251c5872846478c25487130d6a257a1cbc3af072e0f241f7935f07e2207c4108ea90f720abc2cd85070a0a050c0d385550366058425145058a0e161c29586730e163042251cfb70e5a30441cfc711176d0e5e2c386270e6e1acc35a839705ce0cc446586fd0d1a30421cbc3c923fa20843dc89bd055d0b8e0a39256855f30c48488cce82a3007c1d7839702a1078e4109349199d05461e481e323fa207c631815117e1078e1cf9283079247f441088230f3a20943fa881f18c62fc45288ccf0af21ee40d3814702961ffc39789b701ee1e6428282af05c6128c5a9863318ee083434d869d0492078c2de44a3822208c404e8387094514162bc87b9034e052c3ff89b70a262d4c3198c77041a1d5434d869d04920cdc0f185048a2705840a1809d22a90e7e6188c6311ee2fc21cbc01f075e37bc1e491fd103e1ffc39b859b035a26f40c1865504da4a546fc435f8e1a1dcc3ba8f4f2092088419842d7a0221dd200fc01f0792144c8fe4253934e161c35986b50eea076c28487771a923ecc297415184da48ea00fc15107de00a41d7801f04a60d841e482d702c247f440f8ea9072d0b5e6b283bf202e0f9497c8faf0e6a0d3c0d04253877e0f241f8881f1d52094c10181b302c2454c4d487130ee5094e40f8ea907920dec1298161072d094e17383bf07ca094c98992f900162602129c3bf07ca37c41bc90171f5e094c3b8890f1cb9007e1f78029003e0b5c1b089d3013a08549e8826704be17cc3ba90490c1e346216bc20307920ebc1f88eab0792007c1d783f1103e3aa43d488250fea0d7c61880e902c20e7c31981e10492082c16b439f81d20e7c83b8b5286bf0f241d783f1103e3aa43d480e906be30c23d4d1eb19a90d7e1e483af07e2208c3ce88250fea0fbc014801f06be33523b9c7712092183a1afc1610ee60f943ea87a916a618cc0f0875704921bfc1058d4911160d7c34690a0938f18a484a8b468f53161c39a8771121e41243b186ff03b61d5c3198b588ee708543d9877105a1007e00f83711861007e61883c9075e0fc440f8ea9003e0e5e0d982038b26335200fc3c9075e0fc440f8ea919aa47ac1e483af07e2080c0b0839d104a1fd41f28151072e05240a2877307022d4c31981e10492082c00f835e8ee71cbc4db816107ca0d546e9820b0ee62d4c5a3909a8ee7016c0888231013a128e2518d0a872f365c1c08b530c66363c83a8d9a84070fbc01483c9075e0fc441087b9212220943fa881f1d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x450a3dad13716fd1d1646387448f5743ec6e4476f8b1a1d9e89b8b8e8e931c9c633421d8382087219fc7210ecd0cd61b58c0c8577036c34587ab126d0ade1df8334856b0dac3da4029856e0aec0e88028843b0ad410e8bbe866b1c54785878a843b087415a8a1e843b0ad419a8bc10e921df419f85ab10d61e8c4cc83eb23162c7c10e8bca8e930fbc2d0878b0d1215d48d5885f10c221ac75187b90f46250ca0389990172499459146398e4251c22d2d12f25950cd619a877d16ce0cfc1f785751d320fec899886906c2162c2d2433f89c62fca19acb670aea1dba15ac2b5145e0ad41d78749299a2f0419f8826856b18e43ea87f70efa0f1c1f7840f0b16079c5098a6702fa37bc78c83af120209b41408a3d01d2050c40f8821104e1ffc3e387fb103a0aec15a82d911fa16ac36383351b7d1fde1e38c0b081d1f861b589fa8fbb1c849f646398c721f565e087b38b161ebe1e3840e8c7318e43be85751d3606dc2d5886b0f461ea61d794cc8c7315d41e3840f0b1a18e23c9c6ff21011dbe47f8e988e9315d474d8b748cab0f142ba83af0e9118e674d8baa8b4b224c0f344cd83de0ef418f90a702861bfc2d2440989e2036c3458b2f126d0f4616d83cd24161332157c5831d8d08f62638f5108563b6a101c39d0f25003e007800b032507f6a238d2081f3012c21940439a4e3a1411e8e04805301743d780f8803300641e082030d12010c76a8937213a13c413c90370052503c19890510c72408c30e809f091500a61018019008624dc34484f1206e013406d83c1213a09dc1358ed50bfa077c37f8ed90f0e00a4103809d02660704074917b021e01bc050935f03fa307c62582af15b507f647283af103e2084754880922fa2aec9ac8aca81430e8c1d2838106a9010e0e38c8f03822bd400c82030142010c40c81d524ea2aa405c802907962c1c0fe41e9811e13cc3ee4043991e010c4ce41d58d12370c04e83870fee52d2050c01904061a2401481d5155202e464d935f038202842c281e9183e312c56d872307660f4416d8409209907a657a8029079607f40f480290796080c00c868907560b6c15e8b4883fb248462c40a1803207540e0820319362aa405c80a10caa2aec56581fd15f91956014865503d307a461346558ede00a22f4c73f258e18846e04409857a22920eac1c108122b6c0ea8aea8813323c021c043196d07560ea8aba871f16143858b368407071c101431d8b0a351a157c59518c1080e82e802980520c72050cc4b192e4d7c1578c1e8053070405080292586080c57a4307880a4102101c01901b61a4c76a86ff0406499493a8c6327ce208c66d8b530f3a5192101c3af00320fbc1e080db0d263b5437f922d26be318c9f3881f104230c440482db130d00a6050922d07de0064014820316123324639857b00860dac2048aa884070fbc3be80288143070400c80a104063b5496183ef00321e2c00082018c4e37bc4de820084070fbc00c8029199a1ecc18340a1871e4b0c57a801907de1e2c0008ed50dfe1a4c06d82031806028493285e91641028660183c901b60ebc5e1865506e23bf440f88231d521e743d4875701d218c44e380a117c1080e00c8ed50dfe1a4c06d820324ca336c5a985e993320dd474442038406036c1d78cdb19aa30c41b887d50bd2239c667882301d21e743ab8631138e0284655438f87de00a4183838f0f670fbc021899c871f326c00c43078efa3322100d13f20aa1aea00fc4ef1e2a42d200ccba70382007c3c38c8f10e22bd429987b3003e00641838687254e0e3c1008b0718d1080600f8019077e0c1c3d983cb0d0e1f8410083b51e161c3438984f1160e226c5e8881107ea173c59a836120921bac04e890a84030ed41368281103e080444d438f803e00641838687254e333c00f8019060e0dec0c18913065614cc3d983bf0af20e3c47c4913877e3c2c38687130d0e173c09c9049095123e61e583b512a60fdc44dc579076a207c4108ea90f7245f433a9407034e016c06480bd05c521c63d983cb003e00641df83071e161bfc34392a709e2226c43892ff249a4132438c01906f621c244dcafd160215e4402c591100921c63d983cb003e00641838687254e21c467087212162359c45583750f462d64140880117ed21c62bc87b30b2a0f2c1da801f00320efc1838f0b0dfe13c4343838f100a2ff4400894d06ea2d6a402c50321622014452848f109e42049f4438f87960ed4136828123ea207c410838f034e3aa475194a5019202f436747b3a586007a330c3bf12ce35d21fec65d194d0c760e38c8e860f071c64781c7063a32da00ccba71862071c00c41e3813e025443840198382323c0f18019003e226c278877d060e1a1c9af83fd071619849c987b3166a244c5af43fd876223e491683f3103e2bd47518ea90b2a359c45a8b5d0e324bfc10c821702c20ff44a048f9813a13c43be922d18e62c245f28ceb27ce141c40f8917073e3aa40da80e91a8a04cc05c8d1502863d8c38581db0b9e4122183c01f0efa00649af8cdd060e337400c8bd11da62aaa183d22d07620fcc41094a5103e3aa441488f924162b2c16e83069137007c4e9831d15d63b4c3be89808033070400c48078b0a257a330c5e71f49006600c8c8e882350fc07285c72575087e07e91468033087c330801f03c616141b880190d0e) (ReplayFast.packedGroup 6 0x2aee66c84ad19192ae66948d010a6e347a30fc61f1c4d2aae2b190c29533265c91a4a8187ce040408182c31f05025e04b8d8294e30b441668613132d252e7bf894b141129560fb8774944740bc11a422ba5b2288c1d2822a944737cc96c49d387ce0e9491089ae91970efc3438f0b0b0e1c4c38685cf20921bac31d88ca938f0ed42ba81a6937718f432181d8831707d40c585cc935f0e941758775059d26764fd872b1415263e1f38fc106620c8a1a9c35323ed260616491cd24452596081810107ce09a44b2826692fb16345ab4531a00e14c4168497984323aca4b2c2bf03ea3e0a4afc6511e6e0386070854a92a713c41df86871e161c4c38685cf20920b4437586190661253613a83bd22d901de03b876690fb09ec44646718bca194c43e8670928b337c2718a688f2b137457b402d805a1e540e380209243191424549178ae6285c89a915c8f2b1e543c3802c90b744dc5ce4795805a071c01687950436213c3c0857507a64eb48b587a517621f5a3cac02d109e086c0e38794826304c457c47958f0e216c3ca490b8aea22e242dc005092315d42484795800a1e0458589f3153a138ca5791388ebf21842d544918b1a253c4f89137153504c634f8af6805b00b410d84910ebe04c4579475f805a3232248c02d092232d2351c36b06ea2cca236c09d12f904c62b98b26805b00b42368a510922213c016802927fa31fc35186890efa322c2c785a710c21ee442f8ea31d520f4c8b580f5077a260c6498b7702960dec3af86cf02620a9a351c58f0b4e21843dc88b0805b086c4278029092225143be8a51005a23c460d85a710d61e8c35181d513322a12016c8f1078e0014016858d081d12463ca89cb09211e562488029109e216c1e9858f0b420adc6458571213e45ac9e6885f10c203dc0b08ea30f72260c64990e5209a2ddc38c837b05c63ebc3ca8b8e90b71df4014479587460e6c84e8bc0892300a410d8491109d1a8e1408a9489232b543be885a8827027c3514031875e240452a83f7028600c4209881e80ab16a48df8df6805b27cc74d8a9c8053213c014802d00aa3232016c029005a11b602a884e834b26bc3ca405587a6245a016cc91109e00a44908055005a213a0a5c0cb02960692016c5750b1e169c432879f0fea21843dc83d322d603d44a793cd022231fc4c18c9311a222c46f78491188a2cf41b68633041a0924016824a80ab15d42c785a710ca1e7c02a8c8b254e25943328c7902c718c426e86d480ab15d44a78c931306163c2d388630f3a21943cf883f10c21ee41e9916b01ea4f3402d8161022237bc6228163129a050c0a584050f321e9c41e805509ba31e4042843d013e347c0d08f0d070e34241068b3c80ab260c0b18799107a0444485862b18f2110c318846d08d62bec02a494d834e06941da80b9171e1a4c76a92650dfe519459e402984362bcc10d884f1242251457b8029078e0ebc57283f709ae4e9a014c0290b42036c3498ed50f16499437f820114fe0fe4411879d150a5194563402995ee044452883bf10b637bc014485b878e306c2074029878e253440f88211046209c3ff87b90ff61e7440e85ab15e22a545638571075e2404a03826d06d6050c0178147017a1f1c01482d90d8e1b2442d8d8b0ead253614093a907f1251610d8ad49283137457048ff950227b234ec58f0d3a427a43fd1430cea45f402d82e28d4f21b443f86a6909f08745df402b98ae00aa3c9c15703411a762ba83c90b1e217c4308ea90f72240474881b50d3a501a266c6330e4e0db43aa44139d523e7c6e9421d8436104c5528787038e1e044a2858f070a15d42d3885f10c221947548ea30f72213c3cf821d178241aca2c8941180e2f4c513850309c60b9c2668b23215a199447f838d0352069c8cf855f0172050c5f5848f2966161c3c984ca91ff1e940da421d8b1e15d42d3885f1d52087447f858f144644dc5b4906b16c525163c08a51038e15d42c785a710c21ee442f8ea90a66001410e83d722864fb48be86750e32016c0b0881b179a25141718b6292832f4c4d58bfa927b1df415b42e3876a511405e81a7005e0b8a49ac01703b1248610d8f5a8827086c2098aa4922f163c207491386f6060c39c835b0c4a153a209c58f08262f5a485c11108aa027c27780851a4123fe1ec893c843b289c89b8b6c8437086c10e81c317ad23f62c5913716f5086e10d821d11f3070c60c46fb8df60bca473c4d91571239606280c316e521762718c32902f168444d858b102d1dbe51784df1845086e0e0821a8ecf102c7fe91f68437070c3b3821d0ede239410d8a488c5f056c158c3bd0561086e1de821b02b621740f3858b05524a9c33289dd10ca1e7c64890ad167a0ac61c38b38843721740f383bd043629242c591ab10be214c31782a92356217c89680b9018a0ef46228c8b18fe0ac43498b3d070e07bc8e884cc8c5f03a44488c451916058431748e58efa1dba158c72705611d9e0e1876684370b9c1bd817b12f23ffc8d1889101624b7410d81088ecf08743b7885d03ce162c3b38a4890bb00140e1877d1e3203a42ba8a4919222e3c271885c913744dc0db4893a26e2e8a3b7c1c10edd21c63908c488edf08740e1876e90d31c9c522476f8ede2922158c80d0ffe0db44c782b11a991dbe64983d50ede20465e087f78e4215d49f647d58aea)) (q (ReplayFast.packedGroup 6 0x122a01ec5a1004e01d47a0830b032a0c5401e82c3032207746fa864f0ca219242e187130bda1cf4662942283bb3bfc13382230a9e038492292c70ac20bac14841918b42009c03a8f41061606540ab8315007a00842d081cd0322288ca1540758b42009c0e681a1004e16847a0803d062a090c03a81810586077499585311ef60c32121c3db05ce454c1bb91e10e1a26fc6fa403d8b42009c7a082c3062a090c0ad830b0079090e16183150342009ca218243062e294401e43178b42009c7a08074848706842d08f4105ce242480b8183204a07341bb82431e22088431088cc862b009c2d088c2861b0f6c7be81072626081413d89672496175a133ceff04ce08b203ac00f26260e84174807484875264244824286170b9c4848d3906750b0e01381ff8b421e040e641919dfe064418d92130b5d06460c892250bad01d6007819326264ec403a8fd683bb37d42eb81911dfe489201ed44303ba15c484f803d10be3a8c5a4896d03fd0ade6008c5c832316840c8422b93e2516453a41ff963a4394587419189fa12dc0c88e0a83bb281489b8b16830f163c60d403f8b420734013c1c1004e061c903819f03861684955810106760efc3be830d007e028c15b403f877e040490383e713024cd47d689af007e1c4c1924187804e077490d802703ba0f9c0808103067608ac0be84a3030e038c0ff91f720da3e9c35a86b3058614340ec91f91e5107fe0c38a510946040c080833b062e0e1c396873303fe013c18587f1085e4f542b1877286171ccc2148a988457040c080833b004e0c5c0e181dd070e26043be83bf07ce16840f387670b1608ac8fb82c3150247e41d389af1112038c27d8319009e131447a85f127b2090a115c1c3004e0774081876702020cec18b838713021df41df8719242642ec4e985a104560ade25b82ab89fa389a121c9ff226e2c4a115c48b0912133c81283270dfe23ec2d5886110c621ac3dc879d0f460adc02141dd877e0c5c121844b112205cc0bc8195045607748fb86b50d660cc44c7832505d629520eec891032a0efc909932703ba0c2c155897906610c2e0bc817307ce1f8c3e9827b16a107761df859f07ce3dc40ee898e845722441df83e704561c4c386877506a507fe1f38315061607fc77d444b8202040c19d93c4862f0b9c0bd837b121222449e2810106750c361738ef8856f1d4c89c87e113f9090e0be8793030d08ce66992511745061e14a8186804f0efc01382e702f60dec48489d91ca609ec110833b131d021e644872b1885009e0e18b33004e021c0f3873f0b1608cc2ba830d0b4e0adc121430d83862ccc01380870e7e08cc2ba81e70b1616a412185a11666009c043873f0466038c7138387077e13dc051864512ca4712119c3bf1e16222434388cb0e1a173c27686e92092112c8a884a8810f0e1c1f3859d02fa3dbc14a87bb02ae02649e240278386009c0f38087046629f44a8858b0aea45044a142b789b2216a119c087004e070c0f385ab046621ac3d188610f72217c751858b04860adc39589990f690ade4cc82b58f823222121c8610f72217c751858b0692250c48b8a5e846721ac3d188610f72217c751899d2272010a043c1c3004e079c2c58b33077e16847858587056e1a1c37f8087099e08cc2b88503037e1054261848f03ce162c80c4233912615d451f914314d906fe2b891ab0a063fca043c1c3004e2ccc34383bf1e161c3444485cf209212a437f873f03ce0f9c15a82330332067c18b86711a423a0c6e48ddb061a090c29b81bf1cf639bc04384fe846712b40cb819b266a0c443388e831b92376c29b82331e1e39ba338c4ed089616ba256c75b0dd250aa013cb3303862cbc3388361004e29f42568950804f0d8401381c30dcd0c361df83e7061a0c5c1d382bf11e91b9e0718d570b56218443587b90f461b9c1fc83488dcf0fe459387d527e119c65998b2f004e0f9c7b7810302020cec14a818702fa070c0d08915007e0c9437f867114fa267c370c58d0796103a338cddb056a39341198241120a38a21a4cdb9148d06460c88e2880872c448c58b0e804f15d40718295030e009c1f38f6f0206040419d817d0b3a0efc0e185a1099e13dc4af891503420d845ad897d13ea158c662949d069211c437086e70d8638dc0218e1b1a8238d465f84a50ce127d6373876292fb25f450089f513fa33a45054b5b899e0efc0e183e70dfe0c3418b83a7057e2d6a4becb6112fa16a25b0c86110d61ee43d1913907f22c42597c3e71ede05f459983bf03863c2c44486870dfe1c342e7904903b22cbc1868317074e0afc5b086eb0c2a26d25b0c4cf09da1b145adc8fb056b0ad42d5475b8dd618643ad42b590c21ee442f8ea3056a44e45a4ca0b21ca27ea597cb3311120efc785870d0b9e0f9c7b7810302020cec0be8b49248a2cbc1674b4996660efc785870d1112173c82481d907ce3dbc0818101067605f40d0854f266a0e9479542b596222c7415a8b0e9667070c4e64b2f874a4cd40d04b27818a2e02591c7871279248e0b08922961327cc8918a9c9603271c5bf40d384f603f424b80d3016d2bf62c5916295f73bfc90682678c46153a04bc267042e025c13380251f5a3e0c10c8fc1132e14445ff403d807a2d82575cb0b22862b3254cc3e90ee21cb454c48898b7e17044444adb9e563f8a565c45f1ce1) (q (ReplayFast.packedGroup 6 0x15d41488217804e1df410b82b5027250dc2d388610f7245745448aef0fba2ba209cc3bf06f60c2c8a9870d05ce47841f0818302723bea15ac3b5056a436c43087b922ba275456242b5831e2b3c96a8aee842f009c3be83b5077e1a1c4448f0b0e1a173c8248331042e50dc2d382b510c20b9c1bd83e112120c2c69c901704421ee41ab8949288a1c647a280b92952131c2788b08842f0efc78588890e1a173c82483310efa0ed460d8217056b169c43587a304450a463c3877d15be448489b85a713d221843dc915d15a61a1c278829122862b02148c3bf05ce0dec1f0830b22a647843868efb0b9e08841ab86150dd509f68ae83950f722c2c43090da845708ac1f785a10f1608ac01380230aea09f45638def06be0a44a2b85ab1606135c574429186f6217c430886b10a61ee43d1915d15d22b9c0218999150509f601383c506d629e48de8afd09462b92115c027004615d4115829104fa163489b85a710be214c15a89ef038e2b5a15ac5a1056a071c3c542b587c20dec01e80430246008213ec02704fa2c2a148c023004e15d41158aeb04fa163489b8a072286071c560427d804e15d456f81c7161227cc3dc84e30ebd08ae013878115a9008e1bb802283bb0b9c1f09153135214bc1aa4023804607743c38c8a83bb0774011877d07ae15d43c3858f0b4e4fb49e6885f0e32058475189a910e214cc87282e283bb008c3be85750f0e163c1df91370b4e293c43087b9288a509415a81dd0172050c343888909e2161c78580e9098e232c26486ff0e1a45ac20a9025092a173c1e781bf0cc2313c64f82178e722c620eeca4f12a60ad2011c377004503ee7518ea91e4a22d413d827d0432085c198833b1ba9008e1488023076a15d407d8c9919ce071c1ed8a6b007a448c40087cb25f631aa07dc58f12da29840e38c8a80470a4401380230aea03ec0e38ca307ae450c3ee82e281f7163c2ba85a710c21ee442f8ea31d5244dc53a88db045621fa011c5750b1e169c42f8291077e008c0e380fb06a60774173837b07c241e464943538b1e15d42d3885f1d5244dc1e7906b076d03ee0e385750b1e169c43087b9284a050c431879d055a14cc07d82e307860f5c62781231632454c5a087190dfe2612171c58f0aea169c43087b9076a45ac9e6805b294a0b8a07dc5750b1e169c43087b9284a051ca2280c910be3a8c89b83cf21ca45ac9e6899501f5008e2c785750b4e217c4298ea3226e00f41c3835314c6008ca2c804314890d4e2ba858f0b4e21843dc944501924574a12885f1d5244dc156842906a60f8409144298aea163c2d388610f7250940a394450192217c7519137079e43948b593cd11c203ea148c29106ef0ed44e242918b1e0a4489b8377038e15d42c785a710c21ee48ae8c8109460d7c64a8191188d0dde3c08a4a8523163c89b858f213e0a441bb88610f7245740e384a9085231fc0e383cf089512a66438c9d06be008c626442990be3aa42c781b302c215d443087b9284a050c8ae88630f3a214c0e383e9077e0edc011842908970d7c622442998860dec8a98faf00861bfc38c898516750ede42f8ea90b1e06cc0da857510c21ee4a128147288a0324156898d01f50dde2ba88610f7250940a394450192457442f8ea90522071c2c782ad1bde128c621897f079e227c0d942918b1e30543c0834909460d7c5318023146d099e6f08b90845b462c56340098b1e169c430885f279a45aca5287c700b60022111c18f07ed048e10a93c280870b9c0958923236d00f601e804302b64a9c38a90332775010e021803d077e0a4401385750246088c2c785a710be3aa4751822d14c615d41df82910b1e169c431879d04ce21843dc885f1d463aa41c2878722ba271ca22814301920d4c8a183770f02297c53a888928ca41cc95043779692128c5004353855a28fc45f8a3b028e128c52283178cea03ec8be4267941e450c3c08a16845b41aca2c87811489088e503878113e5048e0218575007a0efc1488027055a048c111822d0b1e169c43587a310c21ee4156915d04ce450c8c58a4f0946291a133ca37147e22fc34e422d94222854459869c844715d42c785a710d61e8c42f8ea914c60c5c83589c3146d048e0218575007a0efc148802713c227a453f89e7140e088c1e289f303ce4e8425189ea80cf019c8c640438246163c89b81230b1e010c1df8267007a0a442ba8b8322860e143c385a111362c545d5836d094613ec70540438246163c89b81230b1e00f41df8291235221ac3d1804313322e3a091c267007a0efc148807d004e15d47ad8787024623fc35f4123804e2a3c54d914309c62a7409184a30459099e133858f226e099c01e83bf052200848d5885f1d5241ac5c1431783ce088c8d5858f10be21ac75487a320d6010c1ba93c685230b9c1bd829084cf00f403e80270aea099c18b8787061a2c0c06184e302450c5e0f3830d8b1644da133c027152e29dca2b886310d61e743d1899915221e1c1338a9b099a2a3a161c0271529099e1c283b704ce00f2148c30b266909ce090827284cf0b9c99d403f87de00fa116c0c501862a4a111c58b044608b42ba85a710be3aa483593c6845b162c1e48a78844715d42d3886b0f460fe4548913713d100f601e8385007d07766238c4f0ae221c48d34191879e05a442a8557279901d677f822d0c32) (ReplayFast.packedGroup 6 0x21843dc909103a506fe0fb8571036a167c0e0800907de079c2c585032356218443587b90f464244965913704362dcc8c5899916de2c342c3817b037d07de0e0800914c646ac43087b903ee070c8b241f78382298c8d588610f7207dc848821a83ef070453191ab10d61e8c43087b90a06162c2b881b50b3e00246c99091035228340668a2d24c628a40bd8587133227e40dfc80323b200fc24790f4836b06fc0da81e38386322a0dfc1b5046606d40e08a60836b06d40df858d03ba305484841dd801223e20e9c1c3001228ac89b8b70837f070c64941b5838206d41d78009010e058c3dc8861037e1e6c5d541bf9816427a0dac3cb0baa0f2c2b88009034a3a645ba41a5801228ba0b1c0091869021e8488a3523662df201fc381222100f63908d988047526c43b400f801e50fc78d80e4801315d40438009254e199417a89ab007a008c016858b043608742d3885f10c221944358ea30f721e7c3d18a9f007e0a049f28adf15a61df49728add02c62b42043c2f5001226ac01e8023005a14cc10d81d3010d00fe17a8023043600f400489ab005a162c2d3885f1d462a7c43087b90f02071c584403d8aea0bd4004803d1356008c10e83d30a2a00b42c5853322d6169c9e680f510be218443581691d521ee43d181dd05022c04a2280c9036900f60e3803c80130bd4011802d043600248d5886b0f4600fc10e81bf0502069456a41bf85ea008c016858b043608740e387af152106960e3803e8013078c19581dd076a0bd4011821d04da0f4c01f8575005a45ac8d593cd01ea218443581650f721e8ca2282810192071c0d2877d19264fb43948008834b0efc17a81e306f607742ba8023005a46ac43087b9284a050c80b81df1aca1bfc173803f043a0f4c9e68161038e5114064886b0f460a04431879d0ff6217c751816522d603dc07a83b504da162ca2c8c9307ca0d6438c8c91034a140c0df828f0a261d3c31886330c05078e0ee82f5004608741e9803f0aea00b48d593cd10d605a43d18281038e31120eec2f5007e008c016821d07a6071c2c5840f171d025e429858b0a0614e42ba84d7029609c43c78799106e18b431585bd087e1c0420b81be807f15d417a8023005a086c10e803f0efa025c8d588610f722c241ea87dc82bb15d49d6403f8aea0bd4011802d0b16086c10e8097092246ac430886b0f721e8c584803f226e0a043c089e8812f0bd4011821b0b42073401ec097007a0bd4011821d07a60dec2ba802d0a66515c9e6886102c21ee4a58881b0f02509431181431fbe359204bc2f5004608741e98575005a162c9d687dd142e1e042078a10807b0bd4011802d0b16086c10e803d007e44dc4f6403f85ea008c10d8a94807b15d42c5803d032244dc51e403d87a64eb49e68169141d009ea0d94568047009c01e8097004626ac52881d30aea085c04b8023135629449538715077e161401f83ef02b616840ae822a83a72a5c9d48a8f0b16287201fc03f012f00f40138097038e2b5204bc57503ba00f40118027135600842c58087062a074c47f885f10c244cc75187b913ce27a487287811611021e4d58a91151e1e048a18a9c807b025c04383af079200f410c81c70046056c2d08715254e24f4935852d06c2078c4ac41b1813a455a043c023135600f410c81c70b1e008c0ee81b10aea071c2d0893d0efa169c42f88611d461ee48ae80871905025e011803d043207740fb809d070e0efc953877d23721b6437186830e7e0e8410f80968433008c4d581dd0432008c01e81c702b616842c283bf0e2a4a9c115c78b07d214b429590250bee159c28493bf064e1dd43bd932724421a544bb80d3109203fc7d641b5836a06cc02d8135029e1ef43c6896b02d2263210cc023007a16840ae41f7870e0b9c10a91d912124e4401280fd04f641da0d8cb7f03222e420aec387038e056c38a92a7237205749648dd50f160e8417582e903ee1dd40d8821f19d9077652880228247234463f403d804e168446180230b1e009c2d081d31e92048c01e8023070e1c54964815b1baa46e41d082eb03ee294401089ab254e163c42f8ea920d6077433e81d904324bf41158c7512da29120eec02314a2008442f8ea920d621843dc803d070e1c540ad8dd523720e844d581dd04571e0462241dd9e4a0ada091c03d00462944010858f0246217c0e9c9dd03a64b9425b41d386322772091c023070e46e41d0871502b6375452889ab1d52099c83587811e4a2e2207dcc4f079e05a49e6404385ce46da011c0230586010c011877d0b1e15d42d3886b0f4621843dc885f1d520bd43c383bf0246074c1e483af07223a44749940727ce091c02d8161028604d401780a906c203ec0ee87dd1711074e5ca8b9102730f5c3ee41238b1e15d42d3886b0f4621843dc885f1d520bd43c38533027250f41e483af07223a44749940727ce091c02d8135005e02a407d40438b1e15d402183c90ab103ee0b787c50f1e074c172893e8087163c2ba85a710be214c011822b024603ec173837b07c241e45d78b95176a071c021803c81f703eca188b9481f7071c1c283db007a008407d81911711048e011858f0aea169c42f822b024650f4011822b0b1e15d42d3885f038e0e141ed803d01f62eaa091c3bf05ce0dec1f0830b024641e499a8b1d04862e52115c781171e008e11580270046)))) (q (q (ReplayFast.packedGroup 6 0x45743dc882110c22d348d58acd137a2c0a0dfc00901ce099c0df8a9309ae518a0dfc39501ce2b92013c313037e039c57b8027062615d4073829303a6039c2d385ab12820b8c57e8d171201009e1898027037f15d40a7c5150b1e169c43587a310c21ee41e493cd0722270c0df805b0012246c7499407005e04d40a780a90bb5009e2ba831301ce0a4c370833102a22bcc1b880268663039c57c432787f20dc4179431587022202189c31319160c4c2ba800901ce2b542c785a710c21ee4564431393960aaa186caf715ca0e5454a42f381ce0a4a171c3c715490b0e1e58af88557039c1558292855f039c5528af1078e1752155c0e7120e2bc2149c009156d0a06640814d182d099e55e8a8d072a2ad2115c90715fd06fe1d58fa2836b3fac0af41799b460c047404173916231fa081c49903b5039e0e080e7020616843be811b89f60c647134103838606d412181bf01ce1df440b811b036a039c3be81c10012040c115841f02e622449b692671f3605e448792af1dee0e7c24a860e82f30fac171875d061905ce20f840b0b060fac2cf817b02f205cc993921302c615ac0cb88c51ee21222115c5a10555040e073811b08160fac2cf81b50456224408081030b8e0b0c388870b0eea41240ed8f7104ce107c99184890a162452133c0e70b3e06d41158891020604042e382c30e221c2c3ba904903b61d643be81c10b4213f4133842d0d564a6c1d2924084cf38ac789422b8236039c2cf81b50b0605ec909932702f205cc0b1856b118a188c284877503720b4208dc1b501ce1df40e0811b099e08ac25b411b8b4200240da81c101ce47dc3be829307d6046c7ab82af1122099c9b692670cbe107c7cd8281073a0bcc4d3831305ca3bdc0ce84970dca0d6a189c7591bbe474c0ce835a85030a041d3830da8d21d8495742af8b421df48fb8f5707d60654157828123a60aaa140c75d0eb20a0208dc1b50236039a172d2af1e250b8e993938f21bd0b0e2c1852b0a5a142c21687ba855f05ec8144281874e1fe4805936a837f039c1f5859f038206d42d0877d037e133c25b841f0456102c84584872556026c0518f9b25e21a34263422b883e046c115889124ce3e6c7b684c70eb21592115c179032e44f208dd1f70b3e046c0ca815902a61eea0dfc1b501ce07042ba82930b1600240df822b0b5221ac3d182811122167c08181010b8e0abc17683ad0e6a1eec8f181db24010abe2c585750b5221ac3d18a49145e2d3451e422b81ce070414981bf0e3206d42ba858b0b3e05840bc81730b52217c42981630a0214ea0dfc1c10aea162c2d4886b0f4606fc1158281843653045244267a07613f4129ce1f1c5e14dc6dd422b81ce47dc44881b5020604042e3811a837f039c8fb81b5038215d42c5816102f6065408d821b0456284450d81bf146d08ae0048d930f423da20b1c5830ada125c157411b8d6a1acc12981db073a14b47c4842b0ee9039e0e181b502c607040f382c304ce06d42c281630382079c283859d02fa152c7db86210e320b0c115858d001215d417180e7221e0a041e192c712a21dac2958d9302362292171c59d02fa3edc283854b0b0a3f2c31087f100e602cc24d85c70ba22fa439e82ed00490b0e0e181b50382058c12181e6850305f407383c32349090e283859d02fa152c7db86211e8612540ed930528d21fc47d980e707363522115c1c3038208ac0b181e7036a090c133c59d02fa3edc283854b0b0a3f2c133910f05da1fc403980b31db9099e2ce817d1f6e141c2a585851f96188407185e90e7a14ac29385c30ba205642198db1093611c40598cf88457070c0da81c102c6079c283822b221e1fc442c9304845706d40b181c103ce16740be8fb70a0e152c2c182430bd24c14a348fcb0fe2420c7e684af19f1058e0b1822b04ce0a0426c8b9c856b285c26c8ba084cf08ac0b18267056a136492881c318fd0ad62ba8163056a457415bc7b910c2515a15ac1c114b1099e11581c102c629f2115c1c304ce058c2c581c100120a4415a82b728ba08aa15bd45d14210ad62ba863916e10a462ba8009142e2e845be8d590b51099e0e1858b226615d40b181c10b5221843dc834922ba262c52f416382c607040da800904ce0a4415a84df16ea070c343812f171651745cd42b5838615d42c585a910d61e8c42f8ea30522002415a82b728ba2e3a15bc3b302c614cc5ca918b1332533499c8b89163a2db41e1817b26f6085401f80a10df21cec35782ce856b2df44a18b7085230c34133c26705030704509426782c6070c121826705020704a2e8a48851f0564216926d11450a060e081b500121dbc343812e84cf090c0e181c10aea262c5244243838229a2119ca5f14ea234450b422b80122e346af8b7082c7070c0e080090466058c11588fd28ba3242115c58b12da08ac5c741638466162c4a2816322662eec4978b94846715d41198a4907961f72119c945149e518c0b1422b89c61b4210bc5a909c631920f1d1d706263c4a0eec3670e4e42aa0dfc3670e4e0f420dac1b503c606d40e0800914c22e8c2ba83fb06e230b20dac1b5120e07720dac1b5120e086a0dac1bf038206d478c8217120e15c4004822b13722dd474c83c5181d08ae074800910ba503410cc00916e9085e0d29377212107de39b803e83a70dc4a0d41bf838206fc149858b2356) (ReplayFast.packedGroup 6 0xa4c2ba858f063244cc2d488610f72457452c4059804e1e1c11582930aea025402c858f004e002405e878119be0f5c3ee8a67018644e48998c3319ae1f2c3e887cf0f724c147548ea30ffa202c43086ff1fe2439402b821717e60df44a540bd8526163c013896d0f0209f4149858f12da08ac534405984560164149858f004e294c4b687871959016613680270f020024013829304560aac146858f22560ed42ba81730b4e052442f88611d523a8c3dc9445017a016446d8a7521ca1b3c521837d1449016614985750b1e08ac2d388610f72511405e80b910ca1e7c41f8009004e0aac14683b502e605140a482312256168426e863104fa08cc4708059082a3bcc36d405980b211ba146c58f22560a32155c0950b0a009c1dd82930b1e44ac11580090c9e439c146858f22561e041558a0904fa282a146c78105190aae0f0863506e6100c6f24293804e1e1c0738af7004e1e0411580e7183625b44f641dd8f02009a0d2c4dd0b16225c0ee4095812a06945d142739d520f5c8be82730f8d025613680948523357c5ce4219856a0a4204ac2ab034a08641158a130b1e42443dc8861012906960138787034a0a4c0738af10b1e25b46684293834a08ac530413182622a920d2c1a504db1e1c01341a5834a039c004890704da266c55e426d89c615c435f41a5845609b467181a484db08ac073800904d90a3651a827d146509b648389e48457071c013407580e201d20b9c58f0f9a169a07dc0fb193d03f6181828c81a7162c4e74095836e168c5d1407f87364c2a013c0270efa01fa037cc1d03223022013c0e7012a01bc56a802701d2324c8be80d30fb101be07385a1039a03f404a80e7094201fc0138009062613c42ba80e90d0e1df40b9880700de01cc649830726963a9a0b9c57502a2053c1d98c9322fa3a9c3ec871910e21ee40bb81a923da3eda0a7cc21228630220a0c3d707a62f7203fc575012a039c250807f0fca16a443080d38f7205ca03fc07f01a503fe427909117b103f604a829281a7039c7ad409581ce16840e683af004e03a44a3809501a61df40a040d381ce0c3404ac0950efa039c0698095004e1df40738c1b01fe03f42ba82f3126213c4073814f0b8e08ac0a88851004908ae0c7933882a305d4176414f81ce4d3c115409582a20bcc0a7857501ce0abc04a89312981053e073814f15ed079655e8abf1192213a0a8c0e7152a15d4073800903ca2adc1938821104e1ee440e909115e2515c0a88af283cb15d40738c1b15f20f2c49891fc811f249c48e403f82c200fa013c0e70b420734047877d004d023e04780e7062a0c140048c9315aa0f5c5c783b517ae31fc60c8983116209b406687cb0fa21f1c7548ea30ffa0b7416f917d209a43f414680f701ea182435081e4860b0c14047831519260f5c2ba80e722420c4c63f88b10f961ee43ee8ea310c2323487e83390b52141c8e1869707c2133c4cf9147013e04cc2b08410862b039c047802706262b542ba84f101ce448464983070a0e2e3c34385750b4e217c43091c30f725314864430799260f5c2d3885f1d4642c4646430581ce2b54047c0270efa023a0dfc3ab037d0b8e2ba94070f72208455b934f15f1023e04789cb0283039c2ba8c1b0012169c430886b0f721e8c0a082e322ba2b92171d34f15390506546915d1569023e013877d011d025657e89bd0129023e4e5808e82470dc461a408f811e039c069cc1b0f5e2a9204aca95154a23dc563408f804e0c4c04a85750b1e13c4069808e812b034c27880e7183615d4047d1350aea3a4ca038143017243c4099808f012a065c01282ed0a1605041d083a525b1009e0138c9100fe0b8c01381228193498431884a508d614dc21d87030e9d01fe24e807f05c6009c088830501923242182c58f0aea169c43087b9001224945b88b65243e51541e9802f22d64f3407a830681930b8c2c785750b4e21843dc831300fe009c00489c7288a050c05c8f59060a30642c785750b4e21843dc89c70286218c3ce85830192323428389bd0a561bfc5eb83d3279a31e462286310665032606485750b1e169c43087b9288a02f44e388630f3a21943cf8bd707a618ac8b5898318f203dc31890ef0da61b5434d866d0e0616f438e874e860b0444171827d004e324a13ec58f0aea169c4a7834882472e3c2c7812280ff01fc2ba82e30b1e169c43087b9004e05ca03fc0271922009c5c7833105c6009c18980090aea163c2d388610f72271c0a1944501723d640648151183201fc64640c989ba31e203fc5750b1e169c43087b9138e050ca2280b91eb202f406483b5093a218c3ce88650f3e20fc3fa880910be3aa428a8353062a260c63c8b3d0c620784856837304fa11bc369866d0cd242ac03f860906090d4e2c785a710be3aa48358c448693217c754867510c21ee42ba83b5138e511406483488663009c19882e2869304d418b43318aea163c2d388610f72217c15681110012306419883b3243e51540a48145062e2e52198c0090aea30642c785a710c21ee442f82ad02220ed44e39445005e051464983179d520f5c0298316862b0fa418a42e3804e0a4e0738ad484fb078485683730da63bbc12486690eaa183420e871d1065099e2c2852a837f0dc44ac414f875e306c552896315f1009e01383130aea053c073800904ce06fc54d8aed04fa)) (q (ReplayFast.packedGroup 6 0x6cc90f9455019610143d380851a1d035e0e38029019e027c5eb80d3879206fa067c1c7017e01ec01481c1019e2a9456a890715e215d41e3933910421ee4a2a81431086202440f8371287602e41d980271eb20f042c28af315ca45244de850718f6274420a8ac70a56157425382db0dfe19944c340cf83820ecc2ba80cf01922b52067c57528ae21ac3d181c129822a82064c3c701a502fe3be807b838e01ec4e640a9876615d4069407b838e02fc03d8575019202a40168c18819301ec0a080270052027c2ba88d506ea032488a802d0fba2d5a064c02900f602fc279809f0aea032405c813301d20e42064c3af280e47d461a40bf8052027c03d8141037e241c2ba80a91916009c01482f5035a15d42c28b37017e02e406b80d1243e324c3e58ea3191a0ce482681510e324ad401240bf8d120f04279809f054e0a940998277021e002c0398921207d02a60a087dd192501ee0e3857500f60704054884f15be2acc1ea87dd005902a6013807b0382061c0148575155e02a488a802d0fba29e41ba8a8a8153070455b407b80f6070456a407b85ea009c34483c1005213cc013809f03820b8c05c82a7054a04cc13b810f001601cc4908cc080b31dc42a64029838e016401489cb18f1016601481c115c100a60e380bf005201643be85750b1e169c43587a307d2009c13a85a1078200040db893b196213d403d80a9079e462c2d9916b00de0584074811d21aa0b347908552815315d42c785a710d61e8c43087b918120e444cc940701d211b4592407b804e0f0413a893b0b4213d465885750b1e169c43587a310ca1e7c43087b9243e02e476c82a10cca41c464886310d9a1a5c4b7864b1cf501660e38029017e009c0db816d017e009c01481c104ea1684000893b196213d402c863100f647046a586471cf501ee327838b14fe393a02ccacd15ba091c0544029838e05b402c82f50052044c05f8575004e01ec0c883d3279a05844e58c45077a0f94173837b1f5e4a94190407b838246ac43587a30f522b5202cc07b139630640b6805900f6272c05f8c9109ba18c448385750b1e169c431879d019e0f4c6228c8b279a06441b380c8819f15d42c785a710c61e7443087b9178e2ef407f81910b6603263aa8c8d02c21c642cd8fb680f7016401383c102da07042ba80a910c2218c43587b90f3a1e8c0648ab315ba2cb4560863106ce06943ab8ad90dfe141c76a807a8193462ca608ab081531e542d5405982da02fc0ea89cb1832044402c84dd192101662ba858f0b4e21843dc9455243e00bc48388630f3a21943cf883f10be01645eb83d313063244645916b279a26f405480f7080a323487787ad019e09c406441d582da070456a83af03aa213c55e83c709ba11f20eac371075e02fc2ba802703aa3b5437f820115fa169c4998863155a1e7478141d586e232c4a0e416d8efa02fe0e380bf139905162c685751251039e26e85ab10c61e7443087b90c6215d48258367034a515457f87571ae22c1203dc5850a5601ec29340bf838e039c01380bf038209d42ba8aa9193624ec05c814518fa2b8c62983c90d6105167708575028a31445838723133e46920a2cad11b5e2b0a05fc1c701ce32bc0738eed0382009c34485750b4202fc49b80db09e2077481b8b23071e3b1411e863b1b5a1a5c7b040bf9dda2b8463c8ca50aea1f740168c23160e15d43ee83af0b1a0dc49a7943b0cee2d7475b881f017e032c0a2805b1fa2014c92a40e7838e009c07381c1030e15d42d3885f10c23a8c3dc85751552326c05c94070671039e0e381d509e2009c06d868b03ba3d4424b84950ad616e486489370382061c2d083c11e162c8c37f81db207e18ec04e90f11b5a039c8bd91930c3a22b40b6826c83ab071c11980270382061c2ba85a710d61e8c13e8c9313322d5c0ea8c3484fb15d42d3885f1d46213c1ea928b005a309460c84d1285108ce01382f50466102406d84f121e2070434581dd1ea2125c0878073232612542b58187013a071c86483c11e163c5437f81db0c7606842a580e704db0d842ba85a727b22aec4318ab90f3a30aa119c1c1004e1a240e385750466061c2d3886b0f4609b463f4233804e061c1d9857509a216a443087b9035202e406580bf054a3cfc0c385750b5221ac3d18233192609b6557933884670ecc2ba81870b5221843dc81a7028621ac3d1885f1d463aa49a7823315aa260c3674233830e15d455080ff0d220c1a0f4c1e9187908ae344831c836f0fa40db929103f633fc347866b1d7d08761bd830a8433160c1cb4217876635e20f8c3a50705077627882ba829715dc0a54141879205020dbc0d7129905ce4278bc280b30a0c02c402d85ea00b209fc13f0df5044e17a821c81cf3b640f840bd88a6146204ac3bd1671009e013878102e6016404a822b0b1e08640048a1305222dd204ac0270f0e02f4115809501ce0164004811316ea2a542c78575142606dc5cb85a910c21ee45d28d1728a9044e013878100b2039c2ba945710be3a8c54a9459175502f6013878700b207745d4800900b2009c2ba817316ea1e1c11583df0b1e16a443087b928aa05140a4921f10ca1e7c41f885f1d520ecc318821707ae51bc3eb917d017a014c304871b0d32044c090846f1dde205210bc059175505ce0738059152902f645b831680b3009c3c380590456) (q (ReplayFast.packedGroup 6 0x4c0674055800a03d4a1b8051005601c45778055237e21943cf802709c6001431792a71516199485640719216034c4274055800a2afc0478aee802700ac002805111e203d4a1b805510be3a8c43087b900e2044c45c8aff15de2434432879f0f6e138c0629307023e03c407687b9029618b4315801280e300140f28071219e034e6af8aa2812f0014557839880e3001448e8aee80a3033c015800513c627cc1ea80050fee27ca015c07117e6033c028809700e200ac24e857509c60f5c427858f0b5246946ad888310be218407780eb0d323aa433a85350abe124c3dc83b328aa529487740978aea00ac038800500a2301c04b8bfb09c6213c2c785a10b5221843dc80270d26515490f814301724dac71384af05c9025e42784e30b1e02fa038c575275a014650f805114ce15d44a74051800a29a2015c02b00a201c45f18d5f109d01c6427858f000a2fac0478c0680a303d4079911300a24afc7538721198501468898005247e332a015c0f514c600140288a270056151a028c57507a603d453180050fba1e948b540058efa01c4028800500120fa494880290f0200045e080d72356218443587b90f46025c8c58c90812f290c62692cb18b501c604b8051000a00241f49291005200045e0858b04ea0ef490c807101ae034c8d540d784ea1a4c52b81fa81a721ac3d1831901a6195443587a310c21ee44cc92cb1661034e2ba80d3078a50a2069c99913f5025e0028051001209d41de83e924324a44014878100e200240008bc12356218c3ce8c45001200045e0872701171bf459e4071877a07bc8e09243237500a61de837b1a7208741739017121207e2002c001004e0144038800507821a4c13a8bc10aea515c43087b92922501a002c071000a1e0407a81e70b1600a46148a330ae613642d240298f0203d40f3858b00e2014400289cb012e00a404b84e3000a009c2d5941d10c221941b0837506d61ee43db808b25963032045d2e901d2047c062808b165100a655a92170051025e00280270f0203d40f3858b145a46fc43587a31332462c4fc8a290702022a038c0050f023062028c001000a086c0ff401384e21ee40a38797012e1c7440a4005800200140138bc106e2235a002c0d301f603dc06b80270efa1e04154877d0f0232442d588630f3a3b5438586ff0782269c349859f0f02443400291e30eea076c8fb801323821e22002cbc11daa1bfc34982f500a20d841b38781188a16ac431879d10ca1edc00283c1134e1a4c3be85a125d203a4933811f01724dac24a849700e2183c0c28225021101462d588630f3a443443287b710c21ee442f87ff0f021d4c3ab87190e4e1c9431891f70d2e03fc02880e925d2311207fcbd50aea515490f841f028602e4172405198da047c15c8051108e414a07bc77d01ae1e0434285ab10c21ee448e8c7e81af1e0452440d38002033c8d581d301ae033c3c0857505ea515c43087b901a6138c3be89071931035e067877d05ea16ac43087b9004e0f04431879d0a6615d407d80f70d263b5482a913f01ae01c676a86ff0d26161c1e086bb23ee1c6479c860f0ea64ba476185fd06c23e4c9038071234609943e440f78f020bd42d588610f7203dc06940fb800207fa045cd4b011503de483891d190103d6002802681af09d41d994910351034e8b28a4a81174d5c10a808a819f2f0401340cb8386279205fcc412121027e30c835a810b1304446406f87564cb2018c68d0cfa2362016c39d288100a655a91bf1579007e6178bdd079a313a000c1c7005a009c00f82750aea0f0449d803107d206dc3be800100521f940428c0900de0f3c2d9859b023a075c6ad4085805a15d42c7801f004e00c43be8275127600a43f285a910ca1e7c43088090f72217c406800107d20f041d9921f01720a8476c892b03be199416c8c91188a0f3c1b390e91ab603a486a82cd0d2e082c98186cc8053009c00f8031000200a40db802d013e0f2406980be806327340188085004e007c13a893b005a00a404f85750686326c82c80cb222a033c62280d7228603ea06bc29503d1033e1e486a311a9032e2ba814f079202fe46a836b181d02160168029013e241c0698c8b006300a40138031003d01ee26282ce805b071c013801f038200b403d8ab30b4206dc40c912115be2b0487288a9103a246484f8ad680f700b4013801f038201ec0168027003e0704042818f030e2b1c1b58a78810b070440c8ab680f706dc55b40318b4200c43c5402d838200b456a403184ea13cc1a1838f045607cc32285cf1b5900b6016801f004e070400089070aea00c4a2b8af3158e2bc42838b4d1d96049a018c01f004e0704000886b0f4608b2016c2f50b421e2c013801f03822aa405c82e2803f071c05f8085003e213c03d80cb005a306403d801f109e021405f80cb005a0f4c2c78029013e009c1d788d506c200c461280db09de04cc0748eae80630f4c24e80308197163c1e9857522d6032ca2b88650f3e21843dc93cd02ca058407a80f710be064401389cb1306324462283e506f626ac7d78c8b0e320c8404b8279127631fa065c40f183102160e3801f03822b5442781c10f6600b455b401f838e033c06b802900f61df4483809f01a6322c013808501b6007a042c09f01a60f4c2c784550aea04443f285a91ab6217c43080f701ea3aa43dc898318fe) (ReplayFast.packedGroup 6 0xd7c08888c302810be61af814105f20dde08888c286af0d5c06542658222099217cc2f906bd0d9605d811c85f3070c1b282f9019d0da68f3812685f3049c04782f916990d9608881c305b202ec13e821b03fa0f148f3435f8032035a1acc0b5074d0996062826503e50d5e079811e86ab021c115416582ca03cc0ae435387560b8606182e0860f09ec8a380b7059a228477183fc84bb09743274305a7b20c141838d1e84d309a4868825e8693170c474433f9c7e1b2472242919c761b1c71e41ab8b02006207ec1e10e5d031e1e28b4d05b63de2024c2910092031c0fe404985220124063c57b07f501261418291018e03bc2bd80fd029a08cc02481110506127407180ef018e34da07ec3b101fa06aa148c11105b1099606180cd0521012e0258e38845b18347f4404b935a012ca33416d885e4f5481e4169845a05b41ea8168845b0f2c1e3815c82e705cc848822c844b08942bc826486730ebc0ae81fb0aa208aa138c1fd04e2412c11940978e46025c884821d04f3155474c4225875e4b2c0d3821b029a09920b8c22502e2497c13c43338d1a341a198c0411f750c9e0db81bf03ba0644848806f9d9601ba190c27d12e2091a18cc3ab06d2453c6f14317934e1c2c6ce431586f2434a189c6bd12e90c363248e5b0c9d0c2e728830b1cc61b2c730430b9ca20c2c3648e5e86171b1c728430788ba3492182c46915950bce1798cb88607160476142f399761a7c5f142ef86f645d2176d0c508623aec6a442178392299a082c36305b6085c2bc81051699095612a8a7085cb500468742e39a1e38842308e3085bf1c8486642dd8616432a154c379008503f63e887cf0ffa202c07e42a18e4608aa054c2a901520aa41b580bb05410b6615d80cf06e2047215dc0bb01ad02861f0821502f64dec90a80a105de04048758f6b0b9d062e0c5827f00490ae62408041086900060008672856f00043bb42b580022d1a157c00106c90aae000931a855300049af42a180022902149c00109cd0a460008a5a851b0004274427d8002304a13cc00118b109c60008c4a84db00046394265800232f2123c00118d108ce0008c96845b00045fb422b80023392112c001190908760008b788437000461341ff800230da0fec001183d07ee0008c3e83f300045c341f380022e7a0f4c001172507960008bac83bb000459541d780022c820eac0011635074e0008a86837f000459a41b780022cfa0d2c00116bd06460008b58831b00045a54187800213920c2c001136d05c60008be682db00045ed4169800232820b2c00114e505760008c04829f00045dc414b876a1d02092c0ab024a4cfa0a3c00116a505160008ba68283000466d41398002333a00cc0010031049e0008cb6823f00045f8411d800230c208dc00103920062089c41f24de1d64293410f8ee2005c46c40ff93821bfc42b888f1d1503ee0fe80fb1cf6119473440fb88d2504207bc001183e1c1c64b40f59a16382c08c8d3c81e3045c6b540ef80022e4c9c68c1e81db00049c140e7800232aa02cc59b00b1035e0008a6481a738c43a68e0c819f000464740cb80022bd2064c3cb1e4d02fe10a92368177000405d40a98002293204bc36702e1023e0008c6280e31c84434402b800200aa02ac00118e101462c99068805735f45c3402799be29a42708cae8027000466e40098cde285a002c41f29450006009800500120ef413a8001004e0f9c90c802b1346428c2e782d30d1249e2015c0050012004c45e8070804f00140008009002622f47ad4005800215d401582b70026009c0288aa9017200142ba80550055014603880050026009c1dc802b00a21a4c76c80b90aea46ac43087b900ab234c3ee405180a201c40158027002600140e18575011e09d41ed88e728ae051402a408f805601443ee83d70195015642f8ea310c21ee44f28ab5233e0e348584005800a30d4028c00100261684013802b0aea46ac43087b9243e02e455480511dea1a4c08d40518026009c2ba802b235621843dc921f01722aa40384013802600ae01380011781004e00981c300a2004c10d945d00562f5a028c02b000a2fd2015c02b011e01540888051004d023e047801304360154000802728ba2f02047c001149101c600289cc80ab009c00080711782004c10d857500a901c600981c3000a324a02ac3ab019100ae0e180138002004c5528027005601461ea88108057023c009c0130056033c3c380050282213c02887f7000a23745ee402b804e00ac0098bc10f0e503c02a83d30fed01561e9815d000a293c0548a3480a3289ca2e8a1a805715d40138bc10056057409c884f000a338c5fd402b802600ac4278ce3144100ae0138bc10aea00ac1e987dc80570f4c01386891782001453691ab19c621ac9e68a350f4605a452286ad141626643c38a4e802700ac57b80cf0026014401584e3000a15d4098833e80270154009802b000a01c455f8ead001101c6002802b002601542ba805109c6162c2d488610f72487c05c94550286009c04b8adf0772218c3ce85330d263b5437f82e5221a107c1f18ae30712039c31882a7054a38c456783ff074a3af4325835680ab033c0098051005601540048071011f001457c4055805601440098055004e01c676a86ff00e2213c0c68aa680e322e42b88af080ab162c271800515fe02fc55f401380aa))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc21b862513923c84238805501ea33e20dec29d069506ee2b681bd0215021e312807901ea04240d081530a46171c35580b31e223e74a5381dd010e0732084c195037204042be80ed03990406295905b020103d62838fe2817702a42ff804d086e18944e48f2108e2457c02a8cf9022201e42f39157017606e40ee80f502033cbc28e40f5a2e23f8a054c5ff009a18944e48f2108e2015467c811100f202a42f380bb1f22077407a856d1e22125424b8f2f03b2009408481bb03720bc415f830e81eb013479084710bfe18944e480550152179c05d8f9103ba33e42b580f524ee3f8a07ac0a90bce013431289c91e4211c402a8cf922be093c03c802501ea06ec0dc81011e223c3429e8fae81eb013431289c91e4211c402a8cf900f2009405880a90bce457c127811101ea0c3c162810a83ab343468886c91a2503d667c81a10a7e3f8a054c04d1e42107c31289c908e2457c127805501ea33e40f780a9003a02c4059815f03aa1a4c55541d588e233e4088862500f207540f48545034107a67d9856d0de215fc1dc93c5039902a631289c908e233e40888079020e042410a80a883ab11c47f18cf880ab0444026862500f217fc0ea80ab004a07a491480551f9a1e4478840558a1e144402a8b8483d304447c541e19c5a1b243658e4083bb189403c88ee83af1bac0a08f110b2e49da0eac62513923c84238861e81e3382c0788d0a82cb24e40b28cfb1a59074e3289126837f1c2c8f741b7861a03ee07d848d018106ce060864f01f506ae26980c0831b383c0c68e0a8347096c327418d8d92384a0bec019057505ce0d58581057501c60388a62815307140e180a882cb045c08a8cf2820b122c18280c081430e0405040eb882e0302073c0b30e3d00ae05d80eb01da0874073802a81d70dcc015c1c3017600ac07681d48057077414180eb06ce00aa075c1dd05ee0bec08280eb0f020692075c1d303ba0ec41b085950ba6075c06181d32462068a073c1e10239030607380c118f1039e0e580e6818303043bf80e6818332bc0738785195a05f40b98a53036e0f2c1d783f7103e20847548ea300a61ee45708595257e06348f481b321fa03ac34c81bf195246cc2bc8971172e501c0d38c23018204d40b292ef04e506fe0b980e707de05c20dbcb45036e039c0e28ae0836f0ebc0c685950796244440f8ea91d4647a40d9904d21fa03a40b087190d2e442c5838c50831b16544b18bde82fb071407341738392039a0b8c59507ae3aa475186750ed651640b087191d9a079a0b2c81918a105764729184829f1ec448a41498866520c218406f884a01ba097cebb0bf607ac28e8495086502fe1f080be825b046c0e640ed838e03b43c080c681db1e04009878701da05240e3812f0386032c06b814104ea0f6479287cb1aee088411883b926c604b41d3924305323bd40f88f9501721d8c34b856f243e086c26d88848293070c0658787038e035c0a08149257e047a0a4c1c703860dfc0b28f0501da07ec1b9812f83861e0404381a501da071c06b81d3025e07740eb83db04ea3c943e59363123a0632043c087023e004c0e181c701ae032c097d2bf020b1e1c0a040878386021c009837d0195021e0e3808681db071c15d40c7810e1e2c3618044810f070c065808f010e4bac00940978806382a043c0d701e6047c06b80450d861e2c05d83db023a4e2c009406f8ee24f7c3ba405580e63ff2022c1410f0e0d7c05d804500930ecc1d781fc808b0d7c04380550176011415781dd037e06340db806f233d0116043814106be015405d82af022201243448045054a2aa404b8ec520ce0e2c7088e09094a05c2022c2af0d120f048f29351008a0d0c151822704ee4cfc1c59034808b0abc3448ec5008a0a5c81f8207063a170c2df877d02be1cf41c58d971c2e382470a8517018d025e1c58d3c809302ec08881470f0e0abc076804901c6099404b916f101e41d4a288d42812f07a40fc922703e5012610d8049043900ae015827c80ab05041af808706ee1df405d8787071604bc15e82af055601540be80970dea3b541939253227e0fe41908229103e20843dc8173041a37f46da8337075e4acc19c409785560abc08880ed028a0fc440f88211d461ee41aa8149029d015615587870222079c02a873f012e03b40a2815d03ba064408281be82bb1e1c1c582af02ba379c40794511ee643ca0aec1e1105207ea097c2bd0f0e02ec15781110d0e1df4121838b0556079c02a873f1c86025c076812f266e0fc46f3881f028a039c14582871aa21f1c8c182b70102346a04bc787055e1bd41fc881f1d46023c39581fb02ba0c640d2408786be050417c838301761e1c04b877d0dea03b40a2811105b2021c02a824304e20aac1fa88210f7205268d980c78542091a043c787012e1df437a80ed028a0f9c156811105b208c413c820b057a0aac1f9881f10423a8c40687b9029e07ec1368087018620ac06381a3045604d4135826f0292090c166820f0e7e2b6c71242bd8f0e033a076c0ed076607f213cc0cf028a044416c82ab07e6207c751814f03f625ec136414f84f21daa04bc7870d0e161c04b877d019e02ec1d7816902220b64047811d07e6208416d82bc812f1e1c3be816902220b6406780bb07f203b4410809703f60574170814e812f0fe440f80bb01da023c04b811e8707) (ReplayFast.packedGroup 6 0x38c470d81551c41098e2fb826712d1093e0cf80fa848f033c414877d00250916329886c845b026c04985888453354c0aa8d5481cf15f428390a501ce15b2099ccf90266035a0ebc60d00ba0acc35241b58ee2465a02fc05f03ae06d2113c5971e85088644e818683af20d40eb421f9e42097a10dc171103d013e0278024842f072c06b420fa4664024264420da04a3ed48c38f00840f0684103420992ba0cca103c1290da907e60d581f7825239ea089c41f0226058c2938495012618020f9c9fd1ace282a0f8ce771d0204fc73641eb8afa42f2043c597010e42920f4c8210f724b2c09341e188aa18da0ebc455052506fe22a828c837b115420d41bb88aa10620dcc455088106d622a843c830f11540c340c188ce0302040c081018106c626a80c083431384060419388ca03020c6c463018105de22f80c082e71174060415f88b603020aac459018104fe22b80c0827711a406041298c620302084c37b05b903960c181f681b716140df405d80ba08b200fd44b003d03462a09246817b17c415c40bb82e6508a05bc693048902d644a946101f502262f880f8810f15f42cb8ecd0a0e519c31085291e5a002c097408581820b947ae82e280df141c2ec8fb702ee058a02ac86f05ad007654280f3163d003e02685ff00f2189479089c908e2021c0078f0d003a04cc02a843700de0544131406f801e3c342f385ff009a015421b8625003a457c03c8f4b036101560268f2108e2021c31289c9003a04cc03c8d2b01b6171426084bf0bce022402a850f1e2101567e690652771007631285ff009a34ac790847100aa00740588079010e035c7c881dd001e3c34042843700de19640ec8f110936257439880b50e1e44940de820880df01bc2b640b18dd603d453340859f223c4402c81d9092a49dc012827f010a005a02cc95d0e621bcc89284971e3d0076007862500b21aec312805900aa035c007801c80b3016402a80d703ba17fc0268f91001e3c34043915f049e189403c8495229a3c442878fcb0a7e2ecc2f38faf07ca1e14086405980aa035c0ee85ff009a3e44007862500f210dc02c914d00df141c78840598d7600763c186c0801f021c02a804d1e4211c48af86251392085402c806f003a003c06b86d90efe4662007c5ff009a10dc0e0813323360a7c0d8815b0252003a00ec5ff009a3c842388055010e0164037843722be093c31289c9003a04cc8cd829f0cd602c42388625139204cc0e08437042a003c8ab40b188e204cc25a80e5043e0e6c0588f9d0a3a0c8a058c54522ad00760268f2108e20154043805900de007414f80e2803b01542ff804d1e4211c4043805900de10dc8af8215049e189469580b104f602dc32c81d9003a02f49ef401d84f6451c1f4908d009a00745a180d70f0a299c0c680bb06ce28ac51a833d13c902ee51b8371145102c602a80d703ba17fc0268f911e4211c4043805900de10dc03c80250a16446c2b6406f8c4a272403c84c1096212f4099887d01ae02c4012405982121b0c2ff804d1a563c848af824f00aa021c05d82c7058218944e4807900de08240688f9103ba04fc0d0815520b2057c0da813b092a3ff402c86b682ab18944e481a1058e01e42e3851f02aa3ff402c8306827f17fc0268d2b1e42015405d82c1058e01bc10480d100f23ff429f81551e620a9a068c08700aa0134790847122be093c31289c900f2035c09980d104c63c4414d8f33082501be2ff804d0c4a27248af824f1e42015408486c31a56021c10a80bb058e0b048e3830f0342046c16382c100f2035c09f8ffd11be0c1c446806f086d04fe0e2807901be055400e853f0325042608485ff009a34ac790915f049e015405d82c7058218944e48079027e0c3c0d0835f02aa14fc788413f858e0b048af8215010e015402680790bfe082414d83a7027e055406b814104c64d4c49641559f2207740e48fcd1e4615b2084cf2100aa021c2388625139204cc06b878514cd02ee23886eb01ea085c0a0408981ea12cc0eb408780aa013479084711a56022416480870dd603d40a08a6719fe01e402a81c9017503d671681e1052102ee00e80d7038a041a043c6251fc6021c82c84bd22be022415f82c500aa013412785ff0c4a272405480bb0ace03d40848209053a0552084c2e9061e441205dc4bd096215b428686810bce0c3c0d040b19e22077493b4089810e41648af824f009a18942ff8f0d0176161c08484b103723f2c058859d239615b40448208816306e404390590212161c085917b016224ec82c84b11f9618942f38505066506e63128fe2821317fc790808720b202ec2c384710c4a3f8c786862500f241bc080caab219213242a68495173102ee786862500f23d2a054c53f0a8a3eca043c0870a3e02a402680550176054c07ac079004a33fc05980d703ba15b205dc079009a02a4043852522be093c6958fbd0c4a01e478880b31f9603fa043d15f049e18944e481a10c4a02a403c81b9010e03d40804087a2be093c0268f210c4a01e40438f0d19fe05dc78840a9809a3c8402a915f049e189403c857d0a46035c0548cff1e2205dc6e940a9a2be093c3128f210a4601542be80d71e1a021e6e981831fc501560268f2108e2457c12785ff0c4a272403c811100aa33e405484370176021c7868151004a02cc0f48109102606ea0f4c04d0152)) (q (ReplayFast.packedGroup 6 0x2454a4f412d87de1e2a039c0731e5d02ce05980ab1e11040628784ba802f18fc37186dd002e231206bc1ab01630a64533409f99f202c200cc7590411002600c8009013e00140968401038e13dc78584fc813f16dc00440478c9e0e04146802b8112027c3234009830600242a7802b020a02243c38785008d015e2f880548057060c004854f0e32230400c819f0056027402b81c514ba06940e5878501121d0c07b81a101ae27b45248d6714d103de6198cdf1922255c66840d783423a5a05fce5502e6392a02bc02b013a035c002819f0012060c2a7801912ba015c05f810b06ae35ba05fc0bf042a1b742e782610bfe099a02bc019028202240d087428057015c07b81c7033e03b400280d71da2460c15d829f101e00ac6ee40f7808e015e0cf8183001229740e480f700d60294198805681ef1db404b80578f0a193c1334009830600240cf86b880133c840c1805706b60dfc0048047800a04b2004c1831e42015c1ad837b0702040407d837f040600640e281c91d9a1e1400480f71e5900267628f2106b60d842df861d086a10bc3138f7d008e222c76a8cf91bba1b5c004410183063c8402b835b0702023402a40579e421ce42a1853d06523cb402b80fb030a04040e481331f9a4792099c737030a04040e581c901f61c6467c915902a20d841bd81331d8a23ea0a8d159120504ce0f989de80af14f40c287391e5a0ca42a1808900ae0406099812d038e03b4a1940898c9e0a3477340578b6a0064371805700164fcc02a4057830614ac4d680890be23f340804019830600642cb85b700ae3b34852873921063cb4005812f0f0a413a097c12f01f5015e00c85b70b2e060c3c280570a9e1534790850d06b60dec1c0819f0e2e17ec0d940578eba00643c285b70e72413c02b90831e5a03ec07bc00b05d9015e00c87850e72413c398875d0eb21dfc2db8057038a060c25d81050ad6066c04b819127d2415438b86b70bfa03dc07191e5242200ec052935702a20a6480d415194ce07e452c40f7854a006c07b814d14b103de1148d5c812f010417640578392006600c8005039a0aec02b850702a2035c002818301da0dfc3c3814109fa068404b82650eb20a3c88b8ddb00560b540b1821909fe49f412a83571ad9015e82a913f0eb2015c3c38781028213f482786b701e9015e02b80f68013299c4fb89f913be002435e89fc834b0dec0e4819b22a60c941cd9485278506461bd82e71226165c6f7818305de454c80b91e10392521497c835b1ca60e8c398875903b21e1408686b91f32198a0bdc4c91556131c8928495119e12ea0b4c21b269d053606280c3173902863758cb8800b02840e180048143070c00980cf0142070416c80d707960da2050c1c105b20aec024878b0142090c12381e6814302840e180f7800a1e2a077c59107963a7c86b40a184f204440e180578d86011406782a10576012402b811d05b205a41f888210f72424409c40578576073415080a101de015c0fd822b034a42444b8836f0f9e0e4c405866680af03bc0e680a102f60aec06b804907960b641f8881f1042209475187b90ff620243fa92cb044a1bd4343814d2122015c0f280f711c6435a0a6c1ff2366087202bd09103220794061805681ef1c6437f8d490406082c07b91b3029607fc0c887470602092207bc1e50e0e0872077c1cd01420aec0fe823321221f3c4058233057607f40a6804905b203dc18481df068603ba150c6c3008a1e1c00240e581ca0a3476f429f9a7a382c08a8d6a853b15fc7f2429b9cfa39ac09f8e72853306840d88cb884cb035c07680e304ca34fa149c0b30156132a148ce8f1e5e132a0afc15f1ccd0a36148828d1c4d0a4632186410b6e006427e415f9a1a057c70f428d851a17c470d428d8c8604fc2f885bf1c42133c7fa805485171b1c70e813f1c4507a62df801583d2005479642719976470c572423d866608f2137c7212162423c3a7426d86b215b20f4c5c10856126a0c2c7f1221d051e1bc825b0649039636e864e80ab386c71381931a1d00161af811105b2001406781e907f1001606783af0032035c15d82d90efa05041fc8821104a1ee43cf800500aa061431380e50d2e1b4c0a382b4830b00640f380cf075e006406b82bb0efa0b641fc88210f72001402a82ad10461e74412879f02821d940c2811d028e04a414382070da6182438e87570ca61c14353414780320b6406780d707f220843dc82bb023a424409c8005075e107c0a391e304021d7418b8567068215a2100ced50a5a09bc0a2414780320b6406783f910421ee415d811d212204e400283ad039901562c38141099e068408e9091027226f40a8841f1a06044c715890f0d1a1d6402a8f5e800b006416c80cf01ae1df41fc88210f72207c754858702820aec13686931daa08040f38005099e068408f811d2512424406581390b3e0544937856b0225001600c877d01ae09b476a820103ce1bfc0a082d90576033c08f83f910461e74412879f10421ee440f8ea92512047406591ff04e2424403b86290252051c002813884db006416c80cf01ae0aec08f814504da0472143c1290ea909f60a1831484f3070406b427786fa051a12ad2d107b6085420691b104be17bc988825480ef01dc859876684e716dc08242718c6647fa137c143029509b68da8353104109ae3ac8e2a84cf) (q (ReplayFast.packedGroup 6 0x4c6a794b70bf60114213806f208a06140e386150306237c08792c680df141ca5b8045084e353c0a880ef088a111c03788cf0a3a1264012818902664b1a037cd4f0a0e52dc02280ef088a109c0a8819111be040c28e404f9d2e0c2a022c507296e353c00c8151016e0704077800d0016172428e40198a0e054400c93251a9e52dc05b842d00de03bc3108ff5025d0066283814502a2054c0898195038e05447db86210336141c08d8013016e0ca407d81b308563f3424a81d9008a3b8c04f401382a2035c3ac80130a0e3ecca34401381ae013c0a08013025a046c0998693003200c65098a6714d229242ca83af160e258c51e80c9143d006606b8693009e04b400c81610306020a00cc0970062035c346867d0d2604cc0a880fd009e05040098127025a046c23b865113764c3c051801901c214340a184470212153419d8107118a12d40b280a923861f2c40f891102962e3a054c1231925025e01880d70d2604cc0278141025a046c00481e502c2025c041c1330152319c6498cd301062eaa054c6751d521f7c40f88a9209a1c8ca678c44812f29a451e8b07149100c63b080a90062025c0e680a90eb200c4009908301fd00c605480d70026041401880fa8153035c069810501f602a40f140d381ae1a34349875902a20504009819b032e026c051820501a60ccc28682f103e5034e222854f1fc2188c11b874301a60cfc5aa41f3821205040a888df004a152c22380f7016e431407d410981fa3b5a06bc759021204b463f811b025a0424524811b025a050408481f303a603146ab80e302a204b4084813319260314332811b0282013c0e980d7183224743e587d11d52470c0b888450cea143464584ab02c2490c32880ea83e7046c09681410212074c009874283a731fc524816d89b63242084c16d009e050409381330eb21d840e98cb902a2533c40f82711976141c58392bf196631545f18957021230920e9c16d11e6013a0b6c11b028204b40998a5914ce0e54509867f02a21d64027801301ae074c0b681f303ca26ec987850d028623b43e587b9238620848388a3483e7046c0ca81831a9e264a0b6d0050c2a185c0f9818502d9074e07f871914d23a5c6b3416d8306264a06bc68f0cfe1d843ac81410026046c528928f086e05b40db819b032e0c8c23b82eb0e8607640e980d682db1a3c52880130eb24a3c21b867f0ec2050485381ef05d60c940ec819b032a30ec0b641c582a2065c227854a81ef0544841919081df070c0cb8104816f0544024808914dd013e027812702662be2041c3c50509013e096812715aa049c08d89ed0282049c3ac8af7079619941d78cc7253a2b9441088250d261ee43cf8a95040e46cc9828af0805f00bc3544031a18a02a419840138282066401881e50062067c07d811b002602dc2fb810502a23ecc286808301de299a018c0b70332067c0f1819f033207ac0a880b7033a17b423b82590702013c2a7803101c1013e7e38447066603f40a8850d05e215b424b84b5009d004e05b80fd0332067c093811b02a204cc33e868d038a004c23b81e503d626ec070850d088e15b479784b519f1004e0ce80b70eb2353c3b081330332067c093812d023603ec260801303c60bb47be8289034203da0f1c0fb02a207ac25c8332838b02dc0cc819f001207ac00c4013816e067c07d84b1020a1d843ac8693033a0e1c1bd81c51dfe4efc9e980132432389c199844503c507ce2f6847683c706845aa40b78236049c0cf819d0332078c08887610eb2353c0b681eb0bee10dc82c905f026602dc34a86570cb63df467c81f305a60d149e9899283e72ec471a40b78bee10dc00681512486143405b41eb8ca24cba0f1c19f03321d840ce87591a9e05b408d80fb03a640141c083870eb2353c4c9889903d6078c61241eb89b6389a0b6c11102da03ec0f2c049011226d20f1ccb3209631520eece4b1c9a04fc72441d59c42389c09f8e1a839b05547338e6502e639a20aac1cd1cde055473d41cd827e063473840b39bb604fc6f4400181660002080c101000105a60b4800082f705ec00041cb853a00020e4c3030001071e52e8000838b083400041c3897600020e0c1eb000106ce1138000835707740004087810e00020b8c171000105260a480008097012c00041a59a0a00020c8cecd000106167fc800082fb26b400041639f4200020a8c597000105162be800082831e14000413b8f06000209cc599000104ce3bf8000825b072c0004127838a000208fc4eb000104762d880008223160400040fd8afe0002060ce1b0182343a079c5b70001004e118801281df38c40ea80ed8276389a073c72101dd033e4ad8000819716fc21a40c78532035c52c408f84e6000203bc0010b2e039a024c64f051a191a022c8d900dd004e07d90250dad0006000835e800b421c78692030209000600087870222073400086c3000a0112000c077000a032c02480770f020dfc076836505ea0504000814500260df407e82768003047c024878100ee00140a08111055a03cc085800080ef01243c08111018d000608680011ae50126067811102fa0fbc02482d907f220843dc919f024e161c0a0811102fa0fbc09682d907f2208c3ce88210f72207c406923d000a047404790910272090c01080770e4e101c1438161083e224410081e30dfe1d6494d87510526) (ReplayFast.packedGroup 6 0x381a02dc003032e067c02d8e59065e373a02dc19f032e00c40098e1b0336015c1978d9f009e395a02bcd8d1b9a013e01b85e50d8e127c11081ba8063000c00980011c36066c00f8197033e049c08d853300123b4400b818d027e016c02e805f009e015c0aa80310c9d015e2279083279e01dc02b8e85110e075a02fce03089e37fa02ece87089e39d202dcd85089e35fa027c2b305a22f2a00bce011cfe368c6e487ab1b020184306813505661fbc0b74003803e065c0a88017089e184c2a780030ee2038200bc111032e050400b80130002386c00f819f009e0d6c02d805d093e3d3202ece571d0a1d2c721404f809e1dc47718f8f1f96000a027c1510ad6449432e81b50a95005e0098197024e046c07e93e9098e449401d8067008a013c00b405b889238349d58b30805b35a46bd8d631b02361c6c28037093e181c11d88728003066c00f8197023601ac57d80090312026c48a800101e6050480f886705820b1c009869102663b8c45083071fce01141e081a48007002446084850dba401a000c19b032e007c57d818900122454053832b1c36067c29980031b5239646e78037026a000423c854f1cea188c031805c800314cc0098e7f1d1a179424f81bb105a1f0c0b7805b00c6362473a800108f6017a001c197003e2bec004800308f611e400980770c4a410c70d819b033e04b408d815100de46446628141005a26a47158763069e30cc65c8a670106376c6d182fb1c99020e24f816d06e2395a03bce2d0d921b1c742406f832e007c57d80030a7a002423c80130336062448a904304f60f8423d815102120b4c02fc0ab003603d40504003832e007c57d819b0312002448a832b1c361a440cf811b0a66153c0e187192492188c1a887310a0236f40018e4b1b3e018c3058039826a001e7d881b8800709ec053800300c63882001c32b00ba368430581b9106e20e44178f3d1f5605bc0038003026e017c6c885eb007206f424e857700de36ac28d8fe7109a17d437782451b4d01be6c886ff05fa0c940f6828301c60574699405fa06203cc242405d806e04d40b787c51f561efc3c78839179216ec0e781b91bd20d3c73b404f832e00ec036819b0a7a19ec08d801f014a18740a88fcb229a1dc40578f650d8233bc11683a10599005e009803b003e065c08d81510a9e070c30d85630ad638ac3b891e5267e02942428017200d011606f80e3015e4fa2018c54f0c2a054409d80e0803f00c4079801e8063028c0048099032e00c40e3854f086a04cc1ee40318146024404c819703363cb404380ca803f004c00f80a3032e054471580f70a95007e079819b014602640a486910012067c096804500620174027801f039a39ec3a18f4d02521884963813b1971013e3488e4d1b46013c140405d814601140a0829880af39240c68e54809f0dc419a40458336028c04c8149023629640228141018d01160cd8691008a399a025d14521f9011604e8031014603ac24e804501c628540668d56808b02740518009147e004c02582a5008a4cfa025c25703de28c47268363042e292a022c0ad0026012a018c49d013a004c018825b008a0a9499f80ad00970f0415140458146027424e81b101c62682018c0a3012200c424e89891f9e0732018c0a3036212740098031024a2682018c0a3036212744c4809d046200c46ed8e67008a3c840e64045893a39fc00d8e011b02038c02e82831d7100c605181b1093a262412886eb05a21f6c07a8bf901d6386200fc01d0c2e006400f919527e5007e018801d0c2e007c3268009002601146e1917704ea3c32022c11b0062007430b801f0c9a004c0a8804503ea012c07180df1c560422025c013003a185c018811b098e0ca467c8a38808b0e1c10f4031889e007200fc057033e066c995401d82a20114025801d0b7e17c4995819f0332121c070813b0091007602280130266007430a92c7017500760098133028205442a480bb0eba14342b1854f0302065c0cc81611fb2049c08d804b008a0a5400c853300ee007400f804f0c7a26ec4cb86630d2e017c12f902100de00c44f6406f81e201bc56a8fa9192501be041836b158d017e243831120b20e9c24e82cb1c42389c037805f1add007e1f692ad04be0c441d3818b1376083c042401d8c9e131418d81b7204a173411a831f07420b3c00f8b3d02160ebc111881f1d52280c00e80f1035e29fa03bc0bb0eba25cc3bc80951a6a00940db80d520bd01be18883a70596187a027c04901ca09a430c82d120a20a4414d815f051602c2025c0450032055c00981510236066c0ca81c30a9e158c2b5850d0c2a3e3c070813b03ca121c2f8810f118a10dc19d91dd28662aaa022c29500260544004818306f6244c0e1854f0ac615ac022819b090e17c4462814108ee02ec3ae852105aa097c19d827f06990116489837b03060a540a8932b05de4c3c48a80170c9100660a08014801b05140e0800d179d0056283814502a20064022819b032a05647db81c70c42013c05b812f1f9603ec00a804a809f01140ca81c702a23edc310815902a6056c0cd819d0032051409385070236004c22385c700de03ec8068425021e01dc7e58499015e06940ec86b7075225740278165012e32e40628d60812f05443a181d309b6088c138881e809f013c533406f8c420514822817d0ab6076a022c0190a0e)))) (q (q (ReplayFast.packedGroup 6 0x47c07e861708e617cc0ec84950b5a461ca6840558046047c02a847501210156011811f01f6003c6fa402583b226441024023823608c401293cf0045009602a806d0006008e0128055004501b679088950dad015611886c5004a0152024c141009101562278054804b08c404680f30462006c0128e308037046c00d405f80be377411f82411a21017e6ee90c71a15001e2438006804b03b4687401f823e03ea005c11b025a007c0cf8025099e017c051800b0122006c0cb800303ce16bc7188e0d089209048308ddc80bf009400f8003033e38c40b98e2106ba3d1a005c025099e007c04a806d0016026c02f844d04cd02560a08b550236006c088801f004a065c096811b0006079c2d7819b1c621b2c364811d1c6638d42fb86570c363efc462856b0962098a036c025099e007c048801f0236029403682668127533c76589da804b03cc713401f823604b4049801f0a6611440a08024803f120c71381970902120c051853308a2066c2d7801f0bda484c1a48139007238ac084814e8073046c01c401f8b5e18540a086488033046c267812d0282120405e85f100323b9c024801e8127000c0f3409181f6067c001908b1e8d012630b8048810f170c999408587920b0a041c0c515dd003607d800d020901de7d9843680df04b4035c11b03cd01a60968a48803f007c0f34067823a1472032cd571aaa05dc67a4063816a0752020c0411aad018607e84c880bf000c07d405d825a006202bc115022e33d2027cd23022a046467e4039828204b40e98127026600e402783af00ae165402e8a59299e3ac440f8821022a05c43dc89db196501762ca83af12c6136c1ca8313143e284c1b58e9700b7206451e405793da136c572404f94d2136c65d4039825a074c0938cb914ce23cc57b4035806a355a01bc0bf1c9900ce6ab8d53027e3552018c2df0e91008e0608e30804303cc0098039006e1b8c07980e50236031c73f80f3007200dc01080070dc63b040118f3f0ec226cc099803305e5008601c80370bda00c437180f30236031c010819704a501066a9818d1ab900e607980390082000c44a4041801a03ea01cc0f300265182019c0f3023600dc2f686e3004600c406382831d06355c3ac8e810dda00cc0038d211e7e4f5483e944f1bb614540bc870880673e1412e81a31cce0774059803301d60bf4384403781e607348c0808e806b35540b98d5c80631b8c773400d80623a542838151028a15b40f4843301f2002c00640319eba10bc4c484310b7e465408240178b5e079a000c0070002001c0108017004b193c1468ee7003f065c2d740178276005c0108e1b1c4204fc07e8007033e065c0cd81dd04a6368c30a873f06921cec75e864d0dee149c0f881470a2e0bfc61640178002001e0af80071a3a04fc68f400782be05dc0c98e648007046c0cb801f0002006c0e3854f038604042868003000e005c01289151bfe2f1457d924906a209ec3a693751ced00b6812905901aa072a012c017000600040cb811b003e006c0048afb1bfd005e00380030002065c08d801f0036071c05e8041033e066c09380251b2a005c94f90511d760c946db8e031ad2375c09a81cf006a0bec2f182410fd227e40908a7a802f14cc0cd81970002046c00f801b038e02f40018007004a365423f80131c0a36dc7018e010bbe018c30286cb002e06e441d887506da0782012c007032e046c00f80010036070c286854f038e02f40808041033614cc830806b15f649241a880a5004a0cac13d80a726ea00c46e58da51bd6018c09a802c806300c43a68daa8063181400b874d1ba1005e0318038800f000c00081970236007c00d81c7017a067c0cd8533002e37ec6cf8dc51c96395457d813500c618141958006805b3f440e7803524a9005e0018197003e067c0048afb1bf5000e08d801f0002006c0cb819f0336000c00b8e4a8037010403684750149005e02081510a66005c052806900da02f475d8e710e9a39da00bc475178a371c2fc8da080070004020801f032e067c0cd85330872019430881c7017a000c6e28dcb0476005c23f81b90026372441d8dcd10ea177c36581e0802f371421c81c7025a00248288ebb0fce0c9447540038002065c21c81c7017a1844032819b0a66000c221832f041620e441e8fab0fe605bc108813512c1000e0cf8e0c800303cc0008e1b032e067c0cd8127023614cc0098003006200b473e8e011b4637243d580170bca0184988801b00b900b6018809b0006004c0008e1b032e066c08d8533009e016c0168da91b9e3a3403085e5093e0172016c19b032e386c009803100ae14cc08d819b032e386c0008013000600c404d804f00b6007c0308037005a1b0c03b86c7089e369c2a7805d0bba3f6a01bc0610c1a074424e801b093e049499f8da71b0e029c01b813505661e3c3f68212805b14cc08d81270336386c0008013000600c404d804f00b601843068093003e067c033805f01fa38ac14881c50059019e30682b30426212c0c3405f80c2017c0928d631b0e179402e405f80be17742f585e50bc2361c6f68e850216438c81c907280bf018402e8d331ac600cc08581bb055a1faa02ec037026a3f540dd405b9b2a381470380370bca1b1c24f81bb106221ec4208fd3037e0a0c02284c7029a34ea027c0310006004c0008e1b0336016c6ca8e05009e) (ReplayFast.packedGroup 6 0xebc000811f134a02047134001825a0002013c0c503ed000607981ad02660004001819f032e22540378027003a072401588bb04a603140384027912a3b5437f8267006e525c75680a907ae09bc0638129103e006c838806880033b54349813301e603f400084c700c22aac24a8027011e01cc04188cf009e00b4390872300de0024038402781e60134072801d009202dc03780670e4200c4013804726ae026405e40679cf23a0c0bb8d28800303cc03380d30001019e76a84b300ce3a9206ac0071e6a03ea069c04901f502b6129854f00d5020e07d80c5010602b403980bc819b108c06688de819f04741364083823a15b2006c1410019007e0a0801e80e7046c0394029810600a2007c141001d033608e8108816f050405b40458236011202bc0570051032e08d81688057050401540c9829a00a2063c11b02e103160d0802880a3014401440278236050401340c3828204c2060c61f0051013e0278028817f046c7be40bd851200a205ac91d005102ce8f38028816341a401440af9d3200a2056c11d1f9902ae9658028814f4c1c01440a5a57e00a2050d1b30051027e8cf8028813b04748e1409b82823f1a04cc11b1e75025e08e854c811b030c0144089818a00a2040c115005101fe08d80e280fb05045854069828230ca02dc1411971014e0798d3e802b05040798014809700a40a0807d003e0202017ccc7005304b408d8a49024e046c1d783ef0266012c0148a5914320fdc40f88210f7223b40448a69023605047518ea914ce014c0174029826600a2000c11b000201fa014c127023600a403483ef00b627b40b88169103e28bc48f8ead0119025608e80fd023e107c715811302a652da014c05b0052046c0348a6112ae28ba014c11b024e27b40a0811b00b6299c014859500d20ebc4b18a1f228a413438c8b19160e28f2046c11b1425016e08d8a688053046c534811b00d2049c53189ed14c200a4a2c811b13da298c45288a911561ee43ef87a32122247c8358a2f00b6284a014c141023600a2044c11b13d901a608d8068805f4404017408781fa05ea018c533006100560968014808f0504023407f890a073203dc14115ed01e607e85ac80ef0504668407582822ea2038c14118c9017e0a08bf280b304b463f40558282021a026c1410c9d012e08d804b07ae0f24527404b823627a41e589f2805b050466f40299762012a012c1410016193c047402381e639ea006c11b09f2003200fc11f001d00760a08088801f00142e18231010e04140db8423001e1b5c07e81ab1e1e016477f400f800a170c11881b7204a021c082800f084637d46788ed4802f0614067940b1555004609c93d6800b004402f811f000a002c003400580be047c008802d00be047c00f85ff046240940028055002e3b1402684810c2a186400e881906f63fec011401d80220504096811b003e17fc0268231204a017c20f8017000a047c02a8ec5003a009430c86150c2612040148a7119f22ec40388e4680530044096811b00be047c093801f0bfe01341189025083e001402a8ec5003a009401483ec809f348c0278d2f022e33da012c1e70c2a04e47b8816b0b5e04f403b4005802e017c00f8231204a3b1402685ff023e049c0968011052e01d40058105000a008c09983ec8047047c0a08db306f6043401288c70c320d6c0ba817f1765001602f811f002208c400f85ff028201d400581051d8a0134011810d000a0094173837b118e5232011c13925e1001603a823100be047c0028011003e17fc08d812d0282002c0828023033208e203ac01f0462409414b85ff002e3b1402f811f023604b40a08011103201d496c895525ea0b4c0828775004501d602f811f002200a4016c00b020900a61f4801f04623b148128819002e01342ff805f023e046c0968141002212040119047098a0b42011c02303ce1d142d740239fb6153a00bc05f083e007c11890251d8a01342ff811f024e046c09680111eaa042c01482750016041403a8023005a3b3c03c82cb004a231c328801680f30504118807a8047007c11886932049007e005801100be007c01180070be205041188fdb0282001c2f882310636192408d812d046a01fc03c81e680ff06643284079833216ba02fc01f028208c43274023803e08c40a0811f0c9d007e008800b011d006e0a08c90802301fc0088625046201e400d8023003e050402f86d680ff008c03c84210462006c00f814100be004408f80fd03b2125436b8095099101e61188023003e050402f801100f2189411b811f049d01e6011801f0462050402f811f01f6000c902405f8c2e11cc8028162803f046c011811f00fe004400f808d01f612cc917823100be03f436b81ab1e1e01e43128eff20860d1c93b87bb231a0674177861f1426275c517407f804611cc30b801f0022047c07e823100fe07642d686790c9102560098f0e8123046ca19407f823e17bc2f6863f08e64fa403f844f27d501fe24b8231208601b406c81331a92401c093807e80db046c06f401f8046047c07e806d003e185c34085ad0392076200fc011003e02360cf80031e1e08da00fc06d003e008a036c23100360044011847301fa037406a84b300da3c3c36b406d82a2111c637405581fa07643409476802308c40469025004601b402a80111da902361188023023e01b4127805480db)) (q (ReplayFast.packedGroup 5 0x6140378e830e421c9c57c8011158d001e09680150092007400580ad032e00540058049000e4fcca0580bf017900560008127004e01ea005c00100150036000803d1361002e062807a800b047c20f932304d614b2001c8210f7202aa000c12d0002000c002800b003e00340078015171e2cf464580a10f9604cc7548ea3192616541eb80a521fa19d48be876b17ae1a5c0b080e90e321c8c8858c44802b0004001800500160ebca67881f002e20843dc81330029005e7518ea90792047c2ca80e721fa19d43b5806b0d2e058438c8013013a07ac2a7850d155638ac04d922f00da108449a401599a602845d5400f823e107c04a8e5b01b60cca006c00100060014005811f001e005420f913d1cb6024406d823c800b0004064807f0072014a001c0f3004200040018005098e0244022803b01a9001603f80c9006601240204003835a0084000800300920074002806b00320074072804900ce1c84393800d011a0194048918d018100365d58011170500162f8801d0092017400b842e800704440d680210002000c006808f0266006c035805d001e0314041853d15563a94002401b8a660cb42269099004e024402787210059000e0008003033e065c44a806b004a009c01b807500360dac1b883b500a201c4034804300bd0086000802101e6004c03580630982008c013807500360ed404689a51aae00d444a8056804700840098063098201ac024801d026600640328067011a1c845d54019832e0064056400f800201d400d8077011a024a002ce8300461d1c7404001826600141e4812d0002003c0158031103200bc65d8b0718a900c61d783c9005e32ec02d8ea117c500ae0178c24801f0f248388371104202cc3dc8cbb2122032c6594005825a000402c801b0266324c0528bd704ea0014622881907c2306405a8f250f950016096801b000201640998c93011215ec391904d114a229c3dc879d243e029c60c81430562022a000c12d0002047c002801b02661a4c1e08ed51926025437f83d7014a322c5eb8579100a01bc001801f167a46ec9ad81ef045d00160028001001e01dc1d78133005a16545838957016201c4034881900bd003e3498094800b04b4000811f299e207c007841f002a031c00280a301f6396c06d811f13761a0403c4005883e047c015800502662d5a015c5cb00aa4812007c02b299e20943fa8001023e00c45a783750c66012c002800f049a092c02a819f03be082c11b40318056533c40f8ea31d520ebc018813319a500c62ca90d70e46258c33a871918be00fc5f6402ba99e20843dc8001023e276c05c802b00de004c0b181cb0846237c0438ed48057) (q (ReplayFast.packedGroup 4 0x457c812d0002002c391872100d600245634005800204b456a812d00020014035805d15e200341e5800f000e00040448ae4800f04b4000800d07960014035805d15e2004c003800b0e32003c05c8aab0396131c04b842311bd003e1d78579115d00360968001000e00140358adf002e0174009882115e21ee484889db157e02e401480bb010e2aac06684c6800b0004096800b000e14cc390800d15be005c41087b9075e02ac0088aef000a2bc48488abf06f63832005c00b025a000456a400b8002002c061800100320e341e5818f002a004441087b9013e003c5774019800200640178aef00362b3c00b836b001d006e0008019005e2bbc00b83af001e0046000801710421ee41b88375157e2a2c4d5801115e10066488812d0002207c75190d900d61dac2aa88230f3a20843dc8019005e0ebc05781a901722b940008a950036047c0048129158e0dac3aa401b84ea004c1e082a68033000403d400b8016005e43c8015800226641e183cb031e2abc54583f9070247641b88abf05ce04ac15489091356034408883bf019e059a005c085103e3a8c3b4800a802300042bc80a1034e09f454e400f800201f4411879d10421ee4143800515e2028454e8f070dbd002e0008af8800b003c0cd8004800f049c000801501ca0074024800b000e) (ReplayFast.packedGroup 1 0x938133025a000456a8005000e047c00183cb10f20014003811f10421ee4055800115c9000e096800115be2bbc0018016800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34266 : (runProg 6 (evenMask 217) (s34266,get4 s34266 0) p34266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h76 h80 h88 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u60 Z3052 60)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u61 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s34266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z4790,Z930,Z930⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5576,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2575,(R (R Z7605 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z160,Z3823,Z160,Z160⟩,⟨Z1091,Z5198,Z1091,Z1091⟩,⟨Z1860,Z5718,Z1860,Z1860⟩,⟨Z2770,(R (R Z7800 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z340,Z4226,Z340,Z340⟩,⟨Z1327,Z5298,Z1327,Z1327⟩,⟨Z2083,(R (R Z6772 u44 44) u108 108),Z2083,Z2083⟩,(R u60 Z2949 60)⟩,⟨⟨(R u76 Z547 76),Z4520,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1447 76),Z5445,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7145 u44 44) u108 108),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,Z4819,Z980,Z980⟩,⟨Z1750,Z5607,Z1750,Z1750⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z186,Z3880,Z186,Z186⟩,⟨(R Z1142 u88 88),Z5224,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,Z2802⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4322,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1355,Z5335,Z1355,Z1355⟩,⟨Z2179,(R (R Z6856 u44 44) u108 108),Z2179,Z2179⟩,(R u60 Z3005 60)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4592 u39 39) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1489 93),Z5480,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z7258 u44 44) u108 108),Z2435,Z2435⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z4844,Z1004,Z1004⟩,⟨Z1789,Z5653,Z1789,Z1789⟩,⟨Z2667,(R (R Z7678 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u14 Z258 14),Z4002,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1187,Z5247,Z1187,Z1187⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z455 u77 77),Z4366,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1384,Z5372,Z1384,Z1384⟩,⟨Z2231,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z2231,Z2231⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4635 u39 39) u103 103),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5515,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2507 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1037 u88 88),(R (R Z4876 u39 39) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,(R (R Z5681 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z7719,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4045,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1266 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2049,Z5838,Z2049,Z2049⟩,(R u128 Z2874 128)⟩,⟨⟨Z512,Z4436,Z512,Z512⟩,⟨Z1413,Z5414,Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R (R Z7019 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z894,Z4769,Z894,Z894⟩,⟨(R u93 Z1590 93),Z5546,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z4795,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5587,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3830,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1113,Z5204,Z1113,Z1113⟩,⟨(R Z1868 u108 108),Z5724,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2775 126),(R (R Z7820 u44 44) u108 108),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z349 u103 103),Z4236,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1333,Z5306,Z1333,Z1333⟩,⟨(R u109 Z2115 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2971 u62 62)⟩,⟨⟨Z554,(R (R Z4524 u39 39) u103 103),Z554,Z554⟩,⟨(R u76 Z1456 76),Z5453,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2382,(R (R Z7154 u44 44) u108 108),Z2382,Z2382⟩,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,Z4826,Z984,Z984⟩,⟨Z1754,Z5621,Z1754,Z1754⟩,⟨Z2628,(R (R Z7661 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z5229,Z1146,Z1146⟩,⟨Z1946,(R (R Z5761 u39 39) u103 103),Z1946,Z1946⟩,Z2815⟩,⟨⟨(R u80 Z388 80),Z4332,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1359,Z5343,Z1359,Z1359⟩,⟨(R Z2184 u108 108),(R (R Z6867 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3011⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4608,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1500,(R (R Z5484 u39 39) u103 103),Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7274 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u24 24),(R (R Z4851 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1811,Z5657,Z1811,Z1811⟩,⟨(R Z2676 u124 124),(R (R Z7690 u44 44) u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u14 Z264 14),Z4012,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1193,Z5252,Z1193,Z1193⟩,⟨Z1974,Z5810,Z1974,Z1974⟩,Z2846⟩,⟨⟨(R u14 Z476 14),Z4378,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1395,Z5381,Z1395,Z1395⟩,⟨(R Z2236 u108 108),(R (R Z6979 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4648 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1556 29),Z5523,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R (R Z4882 u39 39) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨Z2738,(R (R Z7748 u44 44) u108 108),Z2738,Z2738⟩⟩,⟨⟨Z300,Z4196,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5279,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2056,Z5853,Z2056,Z2056⟩,(R u128 Z2883 128)⟩,⟨⟨Z531,Z4466,Z531,Z531⟩,⟨Z1418,Z5425,Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z906,Z4773,Z906,Z906⟩,⟨(R u93 Z1594 93),Z5555,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R (R Z7532 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3854,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1118 u24 24),Z5211,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1879 45),(R (R Z5728 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2779⟩,⟨⟨Z353,Z4252,Z353,Z353⟩,⟨Z1342,Z5316,Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 Z2989 126)⟩,⟨⟨Z558,Z4534,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R (R Z7208 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z4831,Z989,Z989⟩,⟨Z1760,(R (R Z5627 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u60 Z2645 60),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3988,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,Z5235,Z1161,Z1161⟩,⟨Z1956,Z5779,Z1956,Z1956⟩,Z2822⟩,⟨⟨(R u80 Z397 80),Z4342,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1369,Z5354,Z1369,Z1369⟩,⟨(R Z2188 u108 108),(R (R Z6905 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3041⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4623 u39 39) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5494,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7318,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨Z1018,Z4859,Z1018,Z1018⟩,⟨Z1815,(R (R Z5664 u39 39) u103 103),Z1815,Z1815⟩,⟨(R Z2680 u124 124),Z7707,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z276,(R (R Z4019 u39 39) u103 103),Z276,Z276⟩,⟨(R Z1197 u88 88),Z5258,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,(R (R Z5819 u39 39) u103 103),Z2041,Z2041⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u76 Z488 76),Z4397,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1404,(R (R Z5391 u39 39) u103 103),Z1404,Z1404⟩,⟨(R Z2240 u108 108),Z6990,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5527,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),Z4890,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,Z5698,Z1845,Z1845⟩,⟨(R Z2755 u62 62),(R (R Z7776 u44 44) u108 108),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z306,Z4208,Z306,Z306⟩,⟨(R u93 Z1299 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2072,(R (R Z6719 u24 24) u88 88),Z2072,Z2072⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z537 u12 12),(R (R Z4483 u39 39) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u60 Z1426 60),Z5432,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3242 128)⟩,⟨⟨Z921,Z4780,Z921,Z921⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5561 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z4814,Z969,Z969⟩,⟨Z1735,(R (R Z5600 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3864,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1128,Z5217,Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z5734,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2789⟩,⟨⟨Z366,Z4316,Z366,Z366⟩,⟨Z1350,Z5321,Z1350,Z1350⟩,⟨(R Z2157 u44 44),(R (R Z6832 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2999⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4556,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5468,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2411 109),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z4839,Z997,Z997⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨Z2660,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),Z2660,Z2660⟩⟩,⟨⟨Z247,Z3996,Z247,Z247⟩,⟨(R Z1171 u24 24),Z5241,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,(R (R Z5792 u39 39) u103 103),Z1963,Z1963⟩,Z2835⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5363,Z1380,Z1380⟩,⟨(R Z2210 u44 44),(R (R Z6959 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3045⟩,⟨⟨(R u80 Z755 80),(R (R Z4630 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z5502,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,(R (R Z4868 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1821,Z5675,Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z286,Z4030,Z286,Z286⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨Z2045,(R (R Z5827 u39 39) u103 103),Z2045,Z2045⟩,(R u128 Z2868 128)⟩,⟨⟨(R u76 Z500 76),Z4418,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1409,Z5398,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z7013,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5535,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5194,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z5709 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2763,(R (R Z7780 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨(R Z322 u39 39),Z4220,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1315,(R (R Z5291 u39 39) u103 103),Z1315,Z1315⟩,⟨(R Z2079 u103 103),(R (R Z6736 u24 24) u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z543 76),Z4500,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1441,Z5438,Z1441,Z1441⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7120,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u128 Z3246 128)⟩,⟨⟨Z926,Z4786,Z926,Z926⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5568,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z931,(R (R Z4791 u39 39) u103 103),Z931,Z931⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5577,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2576 49),(R (R Z7612 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3825,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨Z1863,Z5719,Z1863,Z1863⟩,⟨(R u126 Z2771 126),(R (R Z7801 u44 44) u108 108),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z343,Z4230,Z343,Z343⟩,⟨Z1328,Z5299,Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u76 Z548 76),(R (R Z4521 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1450,(R (R Z5446 u39 39) u103 103),Z1450,Z1450⟩,⟨(R u109 Z2360 109),Z7150,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4820,Z981,Z981⟩,⟨Z1751,(R (R Z5609 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3881,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1143 u88 88),Z5226,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1940,Z5749,Z1940,Z1940⟩,Z2805⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4324,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1356,Z5339,Z1356,Z1356⟩,⟨Z2180,Z6861,Z2180,Z2180⟩,(R u60 Z3006 60)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4603,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7265 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z4845,Z1005,Z1005⟩,⟨(R Z1791 u39 39),Z5654,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2670,(R (R Z7680 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u14 Z261 14),Z4003,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1190,Z5248,Z1190,Z1190⟩,⟨Z1971,Z5803,Z1971,Z1971⟩,Z2840⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨Z1385,Z5373,Z1385,Z1385⟩,⟨Z2232,(R (R Z6976 u24 24) u88 88),Z2232,Z2232⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4636 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),(R (R Z4877 u39 39) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,(R (R Z5682 u39 39) u103 103),Z1830,Z1830⟩,⟨(R Z2731 u125 125),Z7723,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z297 u78 78),Z4046,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1267 29),Z5276,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,(R u128 Z2877 128)⟩,⟨⟨Z524,(R (R Z4439 u39 39) u103 103),Z524,Z524⟩,⟨Z1414,Z5419,Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z7046 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z896,Z4770,Z896,Z896⟩,⟨(R u93 Z1591 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R (R Z7515 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4798,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3833,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1114,Z5207,Z1114,Z1114⟩,⟨(R Z1869 u108 108),(R (R Z5725 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2776,(R (R Z7821 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R Z350 u103 103),Z4240,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,Z5309,Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u126 Z2978 126)⟩,⟨⟨Z555,Z4526,Z555,Z555⟩,⟨(R Z1461 u124 124),Z5454,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z7176 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z4827,Z985,Z985⟩,⟨Z1755,Z5624,Z1755,Z1755⟩,⟨(R u60 Z2633 60),(R (R Z7662 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5230,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1947,(R (R Z5763 u39 39) u103 103),Z1947,Z1947⟩,Z2817⟩,⟨⟨(R u80 Z390 80),(R (R Z4338 u39 39) u103 103),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1360,Z5347,Z1360,Z1360⟩,⟨(R Z2185 u108 108),(R (R Z6889 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3018⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4618,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1501 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7275 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1014 u24 24),Z4852,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1812 u103 103),Z5658,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2677,(R (R Z7698 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u14 Z265 14),Z4014,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1194,Z5253,Z1194,Z1194⟩,⟨Z1975,Z5813,Z1975,Z1975⟩,Z2852⟩,⟨⟨(R u14 Z477 14),Z4386,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1400,Z5385,Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R (R Z6980 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4654,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z4885,Z1042,Z1042⟩,⟨(R Z1839 u44 44),Z5689,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2746,(R (R Z7749 u44 44) u108 108),Z2746,Z2746⟩⟩,⟨⟨Z302,Z4200,Z302,Z302⟩,⟨(R u93 Z1287 93),Z5280,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z5856,Z2067,Z2067⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z534 u12 12),Z4469,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u60 Z1420 60),Z5426,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),(R (R Z7107 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z907,Z4775,Z907,Z907⟩,⟨(R u93 Z1595 93),Z5558,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),(R (R Z7546 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R (R Z4805 u39 39) u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5593,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3860,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1119 u24 24),Z5213,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1894 u39 39),(R (R Z5731 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z2780 126)⟩,⟨⟨Z354,Z4258,Z354,Z354⟩,⟨Z1343,Z5317,Z1343,Z1343⟩,⟨Z2133,(R (R Z6825 u24 24) u88 88),Z2133,Z2133⟩,(R u126 Z2990 126)⟩,⟨⟨Z564,Z4538,Z564,Z564⟩,⟨(R u29 Z1473 29),Z5459,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z4834,Z991,Z991⟩,⟨Z1761,(R (R Z5628 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u60 Z2646 60),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3989,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨Z1957,(R (R Z5789 u39 39) u103 103),Z1957,Z1957⟩,Z2828⟩,⟨⟨(R Z402 u88 88),Z4346,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1370,(R (R Z5355 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2189,(R (R Z6910 u44 44) u108 108),Z2189,Z2189⟩,Z3042⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4627 u39 39) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5495,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2476 80),(R (R Z7320 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R (R Z4860 u39 39) u103 103),Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z5671,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z7708,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,(R (R Z4020 u39 39) u103 103),Z277,Z277⟩,⟨(R Z1198 u88 88),Z5259,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2042,(R (R Z5822 u39 39) u103 103),Z2042,Z2042⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u76 Z489 76),Z4401,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1406,(R (R Z5392 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2241,(R (R Z6994 u44 44) u108 108),Z2241,Z2241⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4694,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5531,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,Z4897,Z1065,Z1065⟩,⟨Z1847,Z5701,Z1847,Z1847⟩,⟨Z2757,(R (R Z7777 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z308,Z4210,Z308,Z308⟩,⟨Z1304,(R (R Z5286 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2075,Z6720,Z2075,Z2075⟩,(R u113 Z2927 113)⟩,⟨⟨(R u76 Z539 76),Z4486,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u60 Z1428 60),Z5434,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),(R (R Z7114 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3243 128)⟩,⟨⟨Z922,Z4783,Z922,Z922⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5562 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z4815,Z970,Z970⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3866,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1138,Z5218,Z1138,Z1138⟩,⟨(R Z1920 u103 103),Z5737,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2791⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4317,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨(R Z2159 u44 44),Z6837,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4560 u39 39) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1484 93),Z5472,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,Z4840,Z998,Z998⟩,⟨Z1773,Z5639,Z1773,Z1773⟩,⟨Z2661,(R (R Z7673 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u14 Z249 14),Z3998,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1172 u24 24),Z5242,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1964,(R (R Z5795 u39 39) u103 103),Z1964,Z1964⟩,(R Z2836 u103 103)⟩,⟨⟨(R u65 Z441 65),Z4354,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5364,Z1381,Z1381⟩,⟨(R Z2212 u44 44),(R (R Z6964 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u80 Z758 80),(R (R Z4631 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5505,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2498 49),(R (R Z7335 u24 24) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,Z4871,Z1031,Z1031⟩,⟨Z1822,Z5676,Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z4033,Z289,Z289⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2046,(R (R Z5828 u39 39) u103 103),Z2046,Z2046⟩,Z2869⟩,⟨⟨(R u76 Z501 76),Z4420,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1410,Z5403,Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z7014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨(R u93 Z1082 93),Z5195,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5710,Z1854,Z1854⟩,⟨Z2764,(R (R Z7797 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4222 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1321,Z5292,Z1321,Z1321⟩,⟨(R Z2080 u103 103),Z6737,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u76 Z544 76),Z4514,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u76 Z1442 76),Z5439,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7121 u44 44) u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3263 u125 125)⟩,⟨⟨Z927,Z4787,Z927,Z927⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5571,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z4792,Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7613 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3826,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1101,(R (R Z5200 u39 39) u103 103),Z1101,Z1101⟩,⟨(R Z1865 u108 108),Z5720,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2773,(R (R Z7818 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨Z347,Z4232,Z347,Z347⟩,⟨Z1329,Z5302,Z1329,Z1329⟩,⟨(R u45 Z2089 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z2961 60)⟩,⟨⟨Z550,(R (R Z4522 u39 39) u103 103),Z550,Z550⟩,⟨(R u76 Z1451 76),Z5448,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7152 u44 44) u108 108),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z4822,Z982,Z982⟩,⟨Z1752,(R (R Z5617 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2617 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R Z1144 u88 88),(R (R Z5227 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,(R (R Z5753 u39 39) u103 103),Z1943,Z1943⟩,(R Z2810 u39 39)⟩,⟨⟨Z380,Z4325,Z380,Z380⟩,⟨Z1357,Z5340,Z1357,Z1357⟩,⟨Z2182,(R (R Z6863 u44 44) u108 108),Z2182,Z2182⟩,(R u60 Z3007 60)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4604,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7272 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z4848,Z1009,Z1009⟩,⟨Z1799,(R (R Z5655 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2673,(R (R Z7682 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u14 Z262 14),Z4006,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1191,Z5249,Z1191,Z1191⟩,⟨Z1972,Z5806,Z1972,Z1972⟩,Z2841⟩,⟨⟨(R u14 Z465 14),Z4373,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1388,(R (R Z5374 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2233,(R (R Z6977 u24 24) u88 88),Z2233,Z2233⟩,Z3051⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4646 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1554 29),Z5520,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,(R (R Z4878 u39 39) u103 103),Z1039,Z1039⟩,⟨Z1831,(R (R Z5683 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2734,(R (R Z7734 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),Z4048,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1278,(R (R Z5277 u39 39) u103 103),Z1278,Z1278⟩,⟨(R Z2051 u39 39),Z5846,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2878⟩,⟨⟨Z525,Z4442,Z525,Z525⟩,⟨Z1415,Z5420,Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R (R Z7056 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩,⟨⟨Z900,Z4771,Z900,Z900⟩,⟨(R u93 Z1592 93),Z5553,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z4800,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5589,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3835,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1116 u24 24),Z5209,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5726 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2777 126),(R (R Z7823 u44 44) u108 108),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z351 u103 103),Z4249,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1337,Z5314,Z1337,Z1337⟩,⟨(R u109 Z2121 109),(R (R Z6821 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2979 126)⟩,⟨⟨Z556,Z4529,Z556,Z556⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R (R Z7181 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z4829,Z986,Z986⟩,⟨Z1756,(R (R Z5625 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u60 Z2639 60),(R (R Z7663 u24 24) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3982,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z5231,Z1148,Z1148⟩,⟨Z1950,(R (R Z5764 u39 39) u103 103),Z1950,Z1950⟩,Z2818⟩,⟨⟨Z392,(R (R Z4339 u39 39) u103 103),Z392,Z392⟩,⟨Z1363,Z5352,Z1363,Z1363⟩,⟨(R Z2186 u108 108),Z6890,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3037⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u29 Z1502 29),Z5489,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7308 u24 24) u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),Z4854,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1813 u103 103),Z5659,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2678 u124 124),(R (R Z7705 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z4016,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1195 u88 88),Z5254,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1976,(R (R Z5817 u39 39) u103 103),Z1976,Z1976⟩,(R Z2861 u64 64)⟩,⟨⟨(R u14 Z478 14),(R (R Z4390 u39 39) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1401,Z5389,Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z6984,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4656,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1564 29),Z5525,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z4888,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1843 u44 44),Z5693,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2747,(R (R Z7751 u44 44) u108 108),Z2747,Z2747⟩⟩,⟨⟨Z303,Z4202,Z303,Z303⟩,⟨(R u93 Z1292 93),Z5281,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z5859,Z2068,Z2068⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z535 u12 12),Z4470,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u60 Z1422 60),Z5430,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7110 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z908,(R (R Z4776 u39 39) u103 103),Z908,Z908⟩,⟨Z1604,(R (R Z5559 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z4806,Z967,Z967⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3861,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1121 u24 24),(R (R Z5214 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z5732,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2783⟩,⟨⟨Z357,(R (R Z4282 u39 39) u103 103),Z357,Z357⟩,⟨Z1344,(R (R Z5319 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2136,(R (R Z6827 u24 24) u88 88),Z2136,Z2136⟩,(R u126 Z2991 126)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4549,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1474 29),Z5463,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2398 45),(R (R Z7220 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z4837,Z992,Z992⟩,⟨Z1762,(R (R Z5631 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u60 Z2648 60),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3990,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1169 u24 24),Z5238,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1960,(R (R Z5790 u39 39) u103 103),Z1960,Z1960⟩,Z2831⟩,⟨⟨(R u1 Z408 1),Z4349,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z5358,Z1374,Z1374⟩,⟨Z2205,(R (R Z6920 u24 24) u88 88),Z2205,Z2205⟩,Z3043⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4628 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5498,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7321,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,Z4864,Z1025,Z1025⟩,⟨Z1818,(R (R Z5672 u39 39) u103 103),Z1818,Z1818⟩,⟨(R Z2705 u61 61),(R (R Z7712 u44 44) u108 108),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z283,Z4022,Z283,Z283⟩,⟨(R Z1199 u88 88),(R (R Z5260 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,(R (R Z5823 u39 39) u103 103),Z2043,Z2043⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z495,Z4404,Z495,Z495⟩,⟨Z1407,(R (R Z5393 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z7002 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4696,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5532,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4900,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5704,Z1848,Z1848⟩,⟨(R Z2758 u62 62),(R (R Z7778 u44 44) u108 108),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z314,Z4212,Z314,Z314⟩,⟨Z1307,(R (R Z5287 u39 39) u103 103),Z1307,Z1307⟩,⟨(R Z2077 u103 103),(R (R Z6724 u44 44) u108 108),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z541 76),Z4493,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u60 Z1431 60),(R (R Z5435 u39 39) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7116 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u128 Z3244 128)⟩,⟨⟨Z923,Z4784,Z923,Z923⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5565 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z4817,Z971,Z971⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3868,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1139,Z5221,Z1139,Z1139⟩,⟨Z1924,Z5739,Z1924,Z1924⟩,Z2794⟩,⟨⟨(R Z375 u16 16),Z4318,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1353,Z5326,Z1353,Z1353⟩,⟨Z2170,(R (R Z6841 u44 44) u108 108),Z2170,Z2170⟩,(R u60 Z3002 60)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4576,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1485 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R (R Z7236 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R Z4841 u39 39) u103 103),Z999,Z999⟩,⟨(R Z1787 u39 39),Z5642,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2664,(R (R Z7674 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u14 Z255 14),Z3999,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1173 u24 24),Z5243,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,Z5797,Z1967,Z1967⟩,(R Z2837 u103 103)⟩,⟨⟨(R u65 Z447 65),Z4356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5365 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2229,(R (R Z6971 u24 24) u88 88),Z2229,Z2229⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z759 80),(R (R Z4632 u39 39) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1035,Z4872,Z1035,Z1035⟩,⟨Z1824,Z5679,Z1824,Z1824⟩,⟨(R u113 Z2719 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z4034,Z292,Z292⟩,⟨(R u29 Z1260 29),Z5264,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2047,(R (R Z5831 u39 39) u103 103),Z2047,Z2047⟩,(R u128 Z2871 128)⟩,⟨⟨Z505,Z4422,Z505,Z505⟩,⟨Z1411,Z5408,Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R (R Z7016 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4720,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5541,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z2522,Z2522⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R u93 Z1083 93),Z5196,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,⟨(R u126 Z2768 126),(R (R Z7798 u44 44) u108 108),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z329,(R (R Z4223 u39 39) u103 103),Z329,Z329⟩,⟨Z1322,Z5293,Z1322,Z1322⟩,⟨(R Z2081 u103 103),Z6746,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u76 Z545 76),Z4516,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1444,Z5442,Z1444,Z1444⟩,⟨(R u109 Z2356 109),Z7125,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z928,Z4788,Z928,Z928⟩,⟨(R u128 Z1639 128),Z5572,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2557 113),Z7586,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4794,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5583,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7614 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z164,Z3829,Z164,Z164⟩,⟨Z1102,Z5203,Z1102,Z1102⟩,⟨(R Z1866 u108 108),Z5721,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2774 126),(R (R Z7819 u44 44) u108 108),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z348 u103 103),Z4234,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1330,Z5303,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z2962 60)⟩,⟨⟨Z551,(R (R Z4523 u39 39) u103 103),Z551,Z551⟩,⟨(R u76 Z1453 76),Z5449,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7153 u44 44) u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨⟨Z35,Z3618,Z35,Z35⟩,⟨Z983,Z4825,Z983,Z983⟩,⟨Z1753,Z5620,Z1753,Z1753⟩,⟨Z2626,(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R Z1145 u88 88),Z5228,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1945,Z5757,Z1945,Z1945⟩,(R Z2813 u39 39)⟩,⟨⟨(R u80 Z381 80),Z4326,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1358,Z5341,Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R (R Z6864 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4606,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5483 u39 39) u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7273 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1010 u24 24),Z4850,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1800,Z5656,Z1800,Z1800⟩,⟨(R Z2675 u124 124),(R (R Z7683 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z263,Z4008,Z263,Z263⟩,⟨Z1192,(R (R Z5250 u39 39) u103 103),Z1192,Z1192⟩,⟨Z1973,Z5807,Z1973,Z1973⟩,Z2843⟩,⟨⟨(R u14 Z466 14),Z4374,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1394,Z5377,Z1394,Z1394⟩,⟨Z2235,(R (R Z6978 u24 24) u88 88),Z2235,Z2235⟩,(R u60 Z3054 60)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4647 u39 39) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1555 29),Z5521,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),(R (R Z4879 u39 39) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,(R (R Z5686 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2737,(R (R Z7741 u44 44) u108 108),Z2737,Z2737⟩⟩,⟨⟨(R Z299 u78 78),Z4194,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1281 93),Z5278,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2052 u39 39),Z5849,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u128 Z2880 128)⟩,⟨⟨Z529,Z4450,Z529,Z529⟩,⟨(R u60 Z1417 60),(R (R Z5423 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R (R Z7095 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z901,Z4772,Z901,Z901⟩,⟨(R u93 Z1593 93),Z5554,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z7520,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,Z4801,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5590 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3847,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1117 u24 24),Z5210,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,(R (R Z5727 u39 39) u103 103),Z1871,Z1871⟩,⟨(R u126 Z2778 126),(R (R Z7830 u44 44) u108 108),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z352 u103 103),Z4250,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,Z5315,Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2982⟩,⟨⟨Z557,Z4530,Z557,Z557⟩,⟨(R u29 Z1469 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z4830 u39 39) u103 103),Z988,Z988⟩,⟨Z1759,(R (R Z5626 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u60 Z2643 60),(R (R Z7665 u24 24) u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨Z1951,(R (R Z5767 u39 39) u103 103),Z1951,Z1951⟩,Z2820⟩,⟨⟨(R u80 Z394 80),(R (R Z4340 u39 39) u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1368,Z5353,Z1368,Z1368⟩,⟨Z2187,Z6899,Z2187,Z2187⟩,Z3038⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4621 u39 39) u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5493,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2470 80),(R (R Z7313 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3384⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨Z1017,Z4858,Z1017,Z1017⟩,⟨(R Z1814 u103 103),Z5662,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2679 u124 124),Z7706,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z270,(R (R Z4018 u39 39) u103 103),Z270,Z270⟩,⟨(R Z1196 u88 88),Z5257,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,(R (R Z5818 u39 39) u103 103),Z2030,Z2030⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z483 u12 12),(R (R Z4392 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1403,(R (R Z5390 u39 39) u103 103),Z1403,Z1403⟩,⟨(R Z2239 u108 108),Z6987,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4674,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5526,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),Z4889,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1844 u44 44),Z5694,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2750,(R (R Z7769 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z305,Z4206,Z305,Z305⟩,⟨(R u93 Z1293 93),Z5284,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z5865,Z2069,Z2069⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z536 u12 12),(R (R Z4482 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1424,Z5431,Z1424,Z1424⟩,⟨Z2329,(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),Z2329,Z2329⟩,(R Z3237 u61 61)⟩,⟨⟨Z920,Z4777,Z920,Z920⟩,⟨Z1606,(R (R Z5560 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z4812,Z968,Z968⟩,⟨Z1723,Z5599,Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,Z3863,Z179,Z179⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z5733,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2787⟩,⟨⟨Z360,Z4314,Z360,Z360⟩,⟨Z1348,Z5320,Z1348,Z1348⟩,⟨Z2156,Z6831,Z2156,Z2156⟩,(R Z2996 u124 124)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4550,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1477 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R (R Z7227 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z4838,Z993,Z993⟩,⟨Z1763,Z5633,Z1763,Z1763⟩,⟨Z2651,(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R Z244 u77 77),Z3992,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1170 u24 24),(R (R Z5239 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1962,(R (R Z5791 u39 39) u103 103),Z1962,Z1962⟩,(R Z2834 u103 103)⟩,⟨⟨(R u1 Z420 1),Z4350,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1376,Z5359,Z1376,Z1376⟩,⟨Z2209,(R (R Z6947 u24 24) u88 88),Z2209,Z2209⟩,Z3044⟩,⟨⟨(R Z750 u13 13),(R (R Z4629 u39 39) u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1527 93),Z5499,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7325 u44 44) u108 108),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,Z4867,Z1029,Z1029⟩,⟨Z1819,Z5674,Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z4026,Z285,Z285⟩,⟨Z1200,Z5261,Z1200,Z1200⟩,⟨Z2044,(R (R Z5824 u39 39) u103 103),Z2044,Z2044⟩,Z2867⟩,⟨⟨(R u76 Z499 76),Z4406,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1408,(R (R Z5396 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4705,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3801,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5193,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5708,Z1850,Z1850⟩,⟨(R Z2760 u62 62),(R (R Z7779 u44 44) u108 108),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z317,Z4216,Z317,Z317⟩,⟨Z1309,(R (R Z5288 u39 39) u103 103),Z1309,Z1309⟩,⟨(R Z2078 u103 103),Z6729,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u76 Z542 76),Z4494,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1440,Z5437,Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z7118,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3245 128)⟩,⟨⟨Z924,Z4785,Z924,Z924⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5567,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R (R Z4818 u39 39) u103 103),Z979,Z979⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3875,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1140,Z5223,Z1140,Z1140⟩,⟨Z1936,Z5742,Z1936,Z1936⟩,Z2796⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4320,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1354,(R (R Z5332 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2171,(R (R Z6849 u44 44) u108 108),Z2171,Z2171⟩,(R u60 Z3003 60)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4591 u39 39) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),(R (R Z7241 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z4842,Z1003,Z1003⟩,⟨(R Z1788 u39 39),Z5646,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R (R Z7675 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z256 14),Z4001,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1186,Z5246,Z1186,Z1186⟩,⟨Z1968,Z5801,Z1968,Z1968⟩,(R Z2838 u103 103)⟩,⟨⟨(R u65 Z452 65),Z4365,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,Z5368,Z1383,Z1383⟩,⟨Z2230,(R (R Z6974 u24 24) u88 88),Z2230,Z2230⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z776 u77 77),(R (R Z4634 u39 39) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5513 u39 39) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2506 113),(R (R Z7338 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),Z4875,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1825,(R (R Z5680 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z7718,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4036,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1261 29),Z5267,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2048,(R (R Z5834 u39 39) u103 103),Z2048,Z2048⟩,Z2872⟩,⟨⟨(R Z510 u78 78),Z4426,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,Z5411,Z1412,Z1412⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7017 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z883,Z4768,Z883,Z883⟩,⟨(R u93 Z1583 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩⟩,⟨⟨⟨Z151,Z3820,Z151,Z151⟩,⟨(R u93 Z1088 93),Z5197,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,(R (R Z5717 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u126 Z2769 126),(R (R Z7799 u44 44) u108 108),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z332,(R (R Z4224 u39 39) u103 103),Z332,Z332⟩,⟨Z1323,Z5297,Z1323,Z1323⟩,⟨Z2082,(R (R Z6767 u24 24) u88 88),Z2082,Z2082⟩,Z2946⟩,⟨⟨(R u76 Z546 76),Z4517,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1445 76),Z5443,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2357 109),(R (R Z7138 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z929,Z4789,Z929,Z929⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5573,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2558 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34266 ok34266)
