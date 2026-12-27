import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s21628 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1134986279256752144) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 91269867372582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 133055068520594) (lf 8707746009480191049784) (lf 133055068520594) (lf 133055068520594)) (lf 3440943)) (node (node (lf 7453250302387237781643) (lf 1144008871808598060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 1098987171132375110) (lf 65424767508503) (lf 65424767508503)) (lf 1990887) (lf 3473755)) (node (node (lf 12013707411) (lf 1135012667535818816) (lf 12013707411) (lf 12013707411)) (node (lf 12953559197) (lf 891787501600555016) (lf 12953559197) (lf 12953559197)) (lf 8523735087) (lf 89620667432988)) (node (node (lf 1026919682631049378) (lf 85221546786828) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 936838887815643172) (lf 44535120453701) (lf 44535120453701)) (lf 2072701) (lf 1144019869408149568))) (node (node (node (lf 1089541) (lf 819740900531290140) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 1130538757541249062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1540295949585891350) (lf 891820486949388356) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3506487)) (node (node (lf 112709673787525) (lf 95663954755630) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 1099008061853302892) (lf 1515577) (lf 1515577)) (lf 16443613413) (lf 3195253)) (node (node (lf 5838921751) (lf 1135019264605585484) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 7305649321597894688782) (lf 8523341871) (lf 8523341871)) (lf 15973810384) (lf 107213927219244)) (node (node (lf 3288653861) (lf 828747553117241358) (lf 3288653861) (lf 3288653861)) (node (lf 13758980235) (lf 9002947946860493013028) (lf 13758980235) (lf 13758980235)) (lf 1148555360443678942) (lf 1144026463994478659))) (node (node (node (lf 13221666949) (lf 1134992876326518812) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 10402922544) (lf 12282405043) (lf 12282405043)) (lf 2056403) (lf 3293509)) (node (node (lf 3154255887) (lf 98962489540660) (lf 3154255887) (lf 3154255887)) (node (lf 516139) (lf 9002677715489687502856) (lf 516139) (lf 516139)) (lf 16577781959) (lf 3441023)) (node (node (lf 1269907) (lf 698136016694919176) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 828743699055116308) (lf 106115624304824) (lf 106115624304824)) (lf 16980549813) (lf 878307492533633076)) (node (node (lf 3825606665) (lf 85222083657748) (lf 3825606665) (lf 3825606665)) (node (lf 121510062301381) (lf 8560118003799113007142) (lf 121510062301381) (lf 121510062301381)) (lf 3449251) (lf 139646433230915))) (node (node (node (lf 13356032135) (lf 7527136367765052981292) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 936856485035114564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16980353229) (lf 3244369)) (node (node (lf 44531361882121) (lf 100062001283126) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056363) (lf 882780298319101960) (lf 2056363) (lf 2056363)) (lf 15906726093) (lf 79171280199696)) (node (node (lf 532509) (lf 936833943771676680) (lf 532509) (lf 532509)) (node (lf 46734412128261) (lf 1107967979624464406) (lf 46734412128261) (lf 46734412128261)) (lf 16577896681) (lf 918839882200670272)) (node (node (lf 59926672416781) (lf 1130512368188047382) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504262754050588686) (lf 1044942872669356080) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 3359007) (lf 7084360451406527102992)))) (node (node (node (node (lf 1204357) (lf 1143993478645809168) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 882796796832153638) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 8560181064089500958776) (lf 64327135043605) (lf 64327135043605)) (lf 3244337)) (node (node (lf 24740957921293) (lf 7084369475098456277038) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 1044949473161969744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925283) (lf 3375457)) (node (node (lf 46731190509587) (lf 1144019866924793920) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091061) (lf 6789077436038792790028) (lf 16980091061) (lf 16980091061)) (lf 16040911023) (lf 1144000075715338268)) (node (node (lf 1368103) (lf 891797947766325260) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1098968476816900132) (lf 44535120453641) (lf 44535120453641)) (lf 114852675792889672121417788) (lf 112163272884296))) (node (node (node (lf 4630585349) (lf 864776896133988380) (lf 4630585349) (lf 4630585349)) (node (lf 26941189365777) (lf 138001863180336) (lf 26941189365777) (lf 26941189365777)) (node (lf 680011) (lf 1071964472044535876) (lf 680011) (lf 680011)) (lf 3440955)) (node (node (lf 95118293049477) (lf 7084369478396991160372) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543157) (lf 8559919828922833928200) (lf 4362543157) (lf 4362543157)) (lf 16443547813) (lf 3187075)) (node (node (lf 10134659209) (lf 1144026463994642508) (lf 10134659209) (lf 10134659209)) (node (lf 17114341567) (lf 891790796242944014) (lf 17114341567) (lf 17114341567)) (lf 16577896691) (lf 864786796906020910)) (node (node (lf 3825606695) (lf 1130511268139532302) (lf 3825606695) (lf 3825606695)) (node (lf 59928551710733) (lf 1062939680603734052) (lf 59928551710733) (lf 59928551710733)) (lf 9408965512754617893054) (lf 6443139139))) (node (node (node (lf 1543577607) (lf 1144000075715575836) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 891813891691561016) (lf 16308953267) (lf 16308953267)) (lf 9224371956932425629850) (lf 3375437)) (node (node (lf 783705509597364358) (lf 1135006070466068532) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548467) (lf 7305649318299359805448) (lf 1548467) (lf 1548467)) (lf 1908841) (lf 3178881)) (node (node (lf 10478164998020038557708) (lf 1130485978969063432) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953551032) (lf 7231952420594004721684) (lf 12953551032) (lf 12953551032)) (lf 69826975260759) (lf 107214464090164)) (node (node (lf 10920940896786848202788) (lf 936833944576983060) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 8117504253868195217548) (lf 1044926381605847078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178761) (lf 1144052856904466556))) (node (node (node (lf 9731907719) (lf 9298023798844391161900) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573461) (lf 1062957274601717828) (lf 134702322573461) (lf 134702322573461)) (lf 2080991) (lf 3424597)) (node (node (lf 3288473609) (lf 105558754000960) (lf 3288473609) (lf 3288473609)) (node (lf 4362575925) (lf 1098953083654111240) (lf 4362575925) (lf 4362575925)) (lf 15906676909) (lf 774708756574732316)) (node (node (lf 794689) (lf 1062934733338279944) (lf 794689) (lf 794689)) (node (lf 125358017388738) (lf 7305793441184017317910) (lf 125358017388738) (lf 125358017388738)) (lf 2023609) (lf 107215269298240)) (node (node (lf 90673421238059478307651596) (lf 1071941933532561430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448841) (lf 1098987168514752560) (lf 5436448841) (lf 5436448841)) (lf 3490079) (lf 819734303461523472)))) (node (node (node (node (lf 1335431) (lf 774704904257503260) (lf 1335431) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 936839992360697894) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308434414017740820) (lf 8560226100085774745656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391797)) (node (node (lf 81000834017446539126980612) (lf 864786790799114286) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 1098992668690514000) (lf 101717107859607) (lf 101717107859607)) (lf 7852597349) (lf 3162467)) (node (node (lf 10537312389) (lf 112156629106760) (lf 10537312389) (lf 10537312389)) (node (lf 4362592311) (lf 738667313292935180) (lf 4362592311) (lf 4362592311)) (lf 1144045712696983726) (lf 864785697394393132)) (node (node (lf 127005875364007) (lf 1071941932861472780) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 7674674287159932289060) (lf 57729259970569) (lf 57729259970569)) (lf 1139548161054572732) (lf 139651063988296))) (node (node (node (lf 9463472261) (lf 918820090991411228) (lf 9463472261) (lf 9463472261)) (node (lf 3288702993) (lf 138002668585008) (lf 3288702993) (lf 3288702993)) (node (lf 1810635) (lf 1071965571556163654) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 7527136372163099492404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953526455) (lf 8559928836122088685576) (lf 12953526455) (lf 12953526455)) (lf 7449927751) (lf 3416479)) (node (node (lf 1237129) (lf 1144052852273938516) (lf 1237129) (lf 1237129)) (node (lf 1144019871287656622) (lf 8560172033800502018062) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 9224480056519836713138) (lf 918841538044854318)) (node (node (lf 7046897703) (lf 1044920335231418382) (lf 7046897703) (lf 7046897703)) (node (lf 59928551661581) (lf 882796790993518630) (lf 59928551661581) (lf 59928551661581)) (lf 70926889394241) (lf 139651063988308))) (node (node (node (lf 10134560903) (lf 783720899605282860) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579221) (lf 1044936279022436408) (lf 31339638579221) (lf 31339638579221)) (lf 8389402717) (lf 3490125)) (node (node (lf 95667109314694) (lf 7527136373262611120182) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 738665114269679624) (lf 1564851) (lf 1564851)) (lf 16040960235) (lf 810727102260609040)) (node (node (lf 990878240020267148) (lf 85221278351368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 8560181044298291658772) (lf 680003) (lf 680003)) (lf 17114783987) (lf 1144021519816441908)) (node (node (lf 11611234443) (lf 1071941933398343700) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 936849882931986480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3195149) (lf 702640713149677584))) (node (node (node (lf 1006739467) (lf 918828887621337132) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 936857584546742342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 942181) (lf 3408215)) (node (node (lf 114908697059465) (lf 1144019866924679232) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094074925) (lf 8560117987306438590472) (lf 4094074925) (lf 4094074925)) (lf 139104127590605) (lf 864780749122306076)) (node (node (lf 1368227) (lf 1130537656016338952) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 747687701318516772) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135256306679992) (lf 105559559241763)) (node (node (lf 130303739125901) (lf 828752501791981604) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436416017) (lf 1062977062656868400) (lf 5436416017) (lf 5436416017)) (lf 3375405) (lf 864770298930003984)))) (node (node (node (node (lf 1597579) (lf 9371729701549977747484) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 1062940781927301158) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003799) (lf 7674737355146901635140) (lf 65426781003799) (lf 65426781003799)) (lf 3359031)) (node (node (lf 112709673787531) (lf 864786792409727022) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925142) (lf 1130534363923857512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906709733) (lf 3309933)) (node (node (lf 810733704834072708) (lf 138546787385416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309039) (lf 8560172032700990390284) (lf 4228309039) (lf 4228309039)) (lf 15906709713) (lf 918828892922937388)) (node (node (lf 1035927981531652258) (lf 747682759824424974) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 828752499980042276) (lf 1663051) (lf 1663051)) (lf 70927023792239) (lf 112156629106755))) (node (node (node (lf 10000375941) (lf 918820092333621276) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 130852286480432) (lf 3691421747) (lf 3691421747)) (lf 1827019) (lf 3522881)) (node (node (lf 7527046286980976582788) (lf 9298023803242437673012) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953526453) (lf 6789068426640514777096) (lf 12953526453) (lf 12953526453)) (lf 15638257863) (lf 3539325)) (node (node (lf 1515669) (lf 1144052852273938528) (lf 1515669) (lf 1515669)) (node (lf 8657575993) (lf 7674584206371291693076) (lf 8657575993) (lf 8657575993)) (lf 13724904574675183108148) (lf 1135002774548742190)) (node (node (lf 7046832165) (lf 1130534357884059662) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114947084) (lf 1107976775717486630) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3187075) (lf 138549404860512))) (node (node (node (lf 11208351879) (lf 810742497369554988) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 1130534360702631992) (lf 64325255864357) (lf 64325255864357)) (lf 6241820701) (lf 3440975)) (node (node (lf 3288473615) (lf 9298023804341949300790) (lf 3288473615) (lf 3288473615)) (node (lf 1466539) (lf 7674593206973476683784) (lf 1466539) (lf 1466539)) (lf 1941613) (lf 918813493921603600)) (node (node (lf 188431) (lf 882790748243132424) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 9002749780780306956310) (lf 1728707) (lf 1728707)) (lf 16577781943) (lf 107214598307894)) (node (node (lf 8633859947400709554314) (lf 85222217875478) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449698319) (lf 1107986671322202160) (lf 7449698319) (lf 7449698319)) (lf 3440925) (lf 774698307187736592))) (node (node (node (lf 11476770955) (lf 9371864818334892130348) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 1062958374113345606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1925349) (lf 3539287)) (node (node (lf 114358941237388) (lf 9298077853035035983936) (lf 114358941237388) (lf 114358941237388)) (node (lf 8389107757) (lf 8560172030501967134728) (lf 8389107757) (lf 8389107757)) (lf 1957999) (lf 89620667334684)) (node (node (lf 3557138469) (lf 698136016963354636) (lf 3557138469) (lf 3557138469)) (node (lf 13356253318) (lf 747687706687225892) (lf 13356253318) (lf 13356253318)) (lf 2072827) (lf 1135012667535654947)) (node (node (lf 846771849111306380) (lf 1044925283906158628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632368042000) (lf 129750962896944) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3506477) (lf 9371810759746200797200))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1143993478645710864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 137999849750566) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 9002893914660080746552) (lf 46734814781461) (lf 46734814781461)) (lf 3457327)) (node (node (lf 1155085) (lf 9372080991117006307372) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 1130537660177088582) (lf 65424633159703) (lf 65424633159703)) (lf 1892547) (lf 3490139)) (node (node (lf 14161207443) (lf 1144019866924777536) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 8560226073697495678984) (lf 16980123837) (lf 16980123837)) (lf 17114718443) (lf 85768349966364)) (node (node (lf 1026915284114751620) (lf 828747552983023628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 1044925280483147812) (lf 57729259987013) (lf 57729259987013)) (lf 70926889558125) (lf 1144019866924638272))) (node (node (node (lf 872488965) (lf 864776895194464284) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 91268056047654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1540295949585793046) (lf 8560226106682844512324) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3522871)) (node (node (lf 95118293082253) (lf 95663954772014) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737953558581) (lf 1108015261108060268) (lf 35737953558581) (lf 35737953558581)) (lf 15906676933) (lf 3162487)) (node (node (lf 12282159251) (lf 112156629188684) (lf 12282159251) (lf 12282159251)) (node (lf 1040447) (lf 7674584203072756809742) (lf 1040447) (lf 1040447)) (lf 15839592656) (lf 1144008874291871788)) (node (node (lf 3825524773) (lf 1130504671069667342) (lf 3825524773) (lf 3825524773)) (node (lf 1053954476615417994) (lf 9076734923155465437220) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1148555360443678910) (lf 1144026468625399884))) (node (node (node (lf 13221798021) (lf 1144000075715477532) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 8590942256) (lf 12148170899) (lf 12148170899)) (lf 1728667) (lf 3342661)) (node (node (lf 385039) (lf 918833286473154612) (lf 385039) (lf 385039)) (node (lf 417835) (lf 6125057697579801018376) (lf 417835) (lf 417835)) (lf 16577781927) (lf 3473791)) (node (node (lf 1269899) (lf 1130481580922486792) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 882786895388868628) (lf 106115624304824) (lf 106115624304824)) (lf 16443547829) (lf 918833285130903604)) (node (node (lf 7046897713) (lf 882790749048438804) (lf 7046897713) (lf 7046897713)) (node (lf 130306155323589) (lf 828753599491670054) (lf 130306155323589) (lf 130306155323589)) (lf 3482023) (lf 139651063988320))) (node (node (node (lf 1122313) (lf 864785692092792876) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1130517868833275972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832738461) (lf 3342673)) (node (node (lf 3288473613) (lf 1135007169977778230) (lf 3288473613) (lf 3288473613)) (node (lf 2056347) (lf 891787497708060680) (lf 2056347) (lf 2056347)) (lf 15906726061) (lf 107212048171024)) (node (node (lf 794653) (lf 1130517864806744072) (lf 794653) (lf 794653)) (node (lf 97926090784102505085681668) (lf 7231952421693516349462) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023669) (lf 918841539252813888)) (node (node (lf 59926403915789) (lf 936833944711200790) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504262754050555918) (lf 107760730013744) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 3408159) (lf 810727104206766096)))) (node (node (node (node (lf 1335429) (lf 9372080975723843518480) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 1130511269750145062) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879364) (lf 9002902921859335503928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3326257)) (node (node (lf 42334217707533) (lf 819750795464851502) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104703966975552176150) (lf 1130531063778312272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1990851) (lf 3408225)) (node (node (lf 46732801187861) (lf 1135012667535917120) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 738667307924226060) (lf 12684992669) (lf 12684992669)) (lf 17114718383) (lf 1144021518205829148)) (node (node (lf 3691372583) (lf 936833944040112140) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 90168543805476) (lf 57729259986953) (lf 57729259986953)) (lf 114852565098911132447113276) (lf 10939531336))) (node (node (node (lf 2483134469) (lf 864776896805077020) (lf 2483134469) (lf 2483134469)) (node (lf 4362477615) (lf 108862053597232) (lf 4362477615) (lf 4362477615)) (node (lf 1558312547454173258) (lf 9076897070334237114436) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3473723)) (node (node (lf 112710479093893) (lf 7527091336166825705524) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115288719541) (lf 5534662808028219293704) (lf 106115288719541) (lf 106115288719541)) (lf 15369543845) (lf 3219847)) (node (node (lf 12416376981) (lf 6443155540) (lf 12416376981) (lf 12416376981)) (node (lf 12819292335) (lf 1062927584633159694) (lf 12819292335) (lf 12819292335)) (lf 16443662547) (lf 878307492130979886)) (node (node (lf 3288653833) (lf 891797947900542990) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162629) (lf 1098968477622763556) (lf 59928820162629) (lf 59928820162629)) (lf 70927023841377) (lf 13087014996))) (node (node (node (lf 2617319431) (lf 9372080982320913285148) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 1130512370469748792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810525) (lf 3391821)) (node (node (lf 79174434898054) (lf 1135006070466150452) (lf 79174434898054) (lf 79174434898054)) (node (lf 1548459) (lf 7674584199774221926408) (lf 1548459) (lf 1548459)) (lf 1908967) (lf 3211649)) (node (node (lf 103914386137229) (lf 738675560167014408) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 8707691946493453205524) (lf 565315) (lf 565315)) (lf 69826975031351) (lf 1135006073083625524)) (node (node (lf 1400875) (lf 936830094608564244) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1098969577134391334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211529) (lf 6346382602065745772560))) (node (node (node (lf 9731907717) (lf 9371810775139363586092) (lf 9731907717) (lf 9731907717)) (node (lf 101716973625493) (lf 1071964473856475204) (lf 101716973625493) (lf 101716973625493)) (lf 8657838173) (lf 3473749)) (node (node (lf 44533509398537) (lf 105558888218688) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362575917) (lf 74775381016584) (lf 4362575917) (lf 4362575917)) (lf 16980484301) (lf 878296495806578716)) (node (node (lf 6510092317) (lf 1130533257969762312) (lf 6510092317) (lf 6510092317)) (node (lf 112163408068740) (lf 9002893895968383074326) (lf 112163408068740) (lf 112163408068740)) (lf 2007273) (lf 105564055715904)) (node (node (lf 90673421238057828838834188) (lf 1130534358420930582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223437) (lf 108860241657904) (lf 6510223437) (lf 6510223437)) (lf 3522847) (lf 9297978747454954586128)))) (node (node (node (node (lf 1597575) (lf 7084333436405832597532) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169894) (lf 1130517866820010022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726246480931749908) (lf 936849886153408568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3424565)) (node (node (lf 81000834017453136398098436) (lf 7527136368864564609070) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135802102669479) (lf 1107999867945271376) (lf 135802102669479) (lf 135802102669479)) (lf 7047258181) (lf 3309923)) (node (node (lf 12147990677) (lf 1144026463994478664) (lf 12147990677) (lf 12147990677)) (node (lf 4362592303) (lf 828739301008605196) (lf 4362592303) (lf 4362592303)) (lf 16040960233) (lf 864785690951942188)) (node (node (lf 127005338427527) (lf 1098963530625744908) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 8560118002699601379364) (lf 57729796874249) (lf 57729796874249)) (lf 1139548160517701820) (lf 112155823800387))) (node (node (node (lf 10000343173) (lf 85768350007324) (lf 10000343173) (lf 10000343173)) (node (lf 4362477585) (lf 127553751547952) (lf 4362477585) (lf 4362477585)) (lf 2056413) (lf 3375425)) (node (node (lf 7527046280383705464964) (lf 864790090139303988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953526455) (lf 8707502788712033533960) (lf 12953526455) (lf 12953526455)) (lf 7986798663) (lf 3441021)) (node (node (lf 1515671) (lf 138546787385430) (lf 1515671) (lf 1515671)) (node (lf 1581121) (lf 8560181040999756775438) (lf 1581121) (lf 1581121)) (lf 2007157) (lf 95668451049518)) (node (node (lf 7046750217) (lf 1130531059349127182) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947140) (lf 936839987327270950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1729453183866994784) (lf 6443155523))) (node (node (node (lf 11208302727) (lf 7084360466799689891884) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 1130531062167699512) (lf 29140480991253) (lf 29140480991253)) (lf 6510321693) (lf 3539277)) (node (node (lf 1187857) (lf 864791189650931766) (lf 1187857) (lf 1187857)) (node (lf 1564843) (lf 747672308155727880) (lf 1564843) (lf 1564843)) (lf 15906726091) (lf 864780748316999696)) (node (node (lf 990895282651873428) (lf 137997836484616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 1098959681529741332) (lf 1614019) (lf 1614019)) (lf 16577880247) (lf 864791194952532022)) (node (node (lf 15772000427) (lf 1098963531162615828) (lf 15772000427) (lf 15772000427)) (node (lf 7449747527) (lf 1044936275599491120) (lf 7449747527) (lf 7449747527)) (lf 3244301) (lf 6420241635954756255760))) (node (node (node (lf 2885787659) (lf 918828887755554860) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424759956) (lf 1130517868967493702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 827427) (lf 3424599)) (node (node (lf 114908697043081) (lf 918839882737614912) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 828737106817253384) (lf 4094074909) (lf 4094074909)) (lf 139104127590573) (lf 864776894858919964)) (node (node (lf 1400995) (lf 1107970729612066824) (lf 1400995) (lf 1400995)) (node (lf 5839069255) (lf 6789149506826970382372) (lf 5839069255) (lf 5839069255)) (lf 1024123) (lf 105564055797824)) (node (node (lf 103915460010125) (lf 882795697320525860) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223377) (lf 1071984262045827120) (lf 6510223377) (lf 6510223377)) (lf 3391789) (lf 864770299064221712)))) (node (node (node (node (lf 1335443) (lf 7084360458003596869660) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260774) (lf 1071947981182058534) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 8560181070686570725444) (lf 65426780905495) (lf 65426780905495)) (lf 3408183)) (node (node (lf 112710479093899) (lf 9298023799943902789678) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076626847213796245654) (lf 1099005862830047336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16443580645) (lf 3342701)) (node (node (lf 1237015) (lf 139646433230920) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 7231799294908138962958) (lf 516151) (lf 516151)) (lf 15973843176) (lf 918841537910636588)) (node (node (lf 1035923583015338118) (lf 1130494775464869902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 630859) (lf 7674728330355460833316) (lf 630859) (lf 630859)) (lf 14093889002893577470014) (lf 112163273048140))) (node (node (node (lf 11074117765) (lf 9298077833243826683932) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 138004682096688) (lf 3557187603) (lf 3557187603)) (lf 2056415) (lf 3547567)) (node (node (lf 1171471) (lf 9371810779537410097204) (lf 1171471) (lf 1171471)) (node (lf 1515701) (lf 7231790284410349322248) (lf 1515701) (lf 1515701)) (lf 15638257831) (lf 3359103)) (node (node (lf 1515657) (lf 108862054031430) (lf 1515657) (lf 1515657)) (node (lf 8657575985) (lf 9002749779680795328532) (lf 8657575985) (lf 8657575985)) (lf 16980549875) (lf 819754099167117364)) (node (node (lf 3825508361) (lf 78073916514318) (lf 3825508361) (lf 3825508361)) (node (lf 100344827939107644646129676) (lf 91268055433254) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3195139) (lf 138546787385411))) (node (node (node (lf 13355835527) (lf 7084369473998944649260) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 891820488761327684) (lf 64325255864341) (lf 64325255864341)) (lf 8389369933) (lf 3457359)) (node (node (lf 5435957263) (lf 100062001168438) (lf 5435957263) (lf 5435957263)) (node (lf 1466523) (lf 8560036922513145774088) (lf 1466523) (lf 1466523)) (lf 68726792233005) (lf 918841536031588368)) (node (node (lf 516111) (lf 1130511267736879112) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 738672810851074070) (lf 1613893) (lf 1613893)) (lf 140204310421687) (lf 1135007172595253302)) (node (node (lf 1417261) (lf 828747553654112278) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 101163660148784) (lf 7449665551) (lf 7449665551)) (lf 3473693) (lf 6715398548333900709904))) (node (node (node (lf 13624254603) (lf 94564443127852) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1130533262130511942) (lf 1499191) (lf 1499191)) (lf 1876163) (lf 3359067)) (node (node (lf 114358941237384) (lf 9371864829330008408128) (lf 114358941237384) (lf 114358941237384)) (node (lf 8389107741) (lf 882780302345797640) (lf 8389107741) (lf 8389107741)) (lf 8523735147) (lf 85767544659996)) (node (node (lf 99517413499013) (lf 698139315498287116) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 828752495148138532) (lf 126457193447558) (lf 126457193447558)) (lf 2089211) (lf 1135012670153392192)) (node (node (lf 1062952877763674276) (lf 1062939682415673380) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432081) (lf 134149009473584) (lf 14027432081) (lf 14027432081)) (lf 3522861) (lf 79171280240656))))) (node (node (node (node (node (lf 1106053) (lf 79171280355344) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 828753601303609382) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 882806690624864312) (lf 64327135158293) (lf 64327135158293)) (lf 3506479)) (node (node (lf 24740957888523) (lf 7084360467899201519662) (lf 24740957888523) (lf 24740957888523)) (node (lf 93694038668630720082395158) (lf 1130538759688732742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1892515) (lf 3539291)) (node (node (lf 7748434236364146507923) (lf 105559559422016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 1044909888931430408) (lf 12685058221) (lf 12685058221)) (lf 16040943791) (lf 107212853477404)) (node (node (lf 1026919682161262724) (lf 882790748511567884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 1062939679261065252) (lf 40136939708425) (lf 40136939708425)) (lf 114852675792889672658419804) (lf 1144021520621748288))) (node (node (node (lf 1409359877) (lf 7527136358968959959068) (lf 1409359877) (lf 1409359877)) (node (lf 3288719405) (lf 101165472088112) (lf 3288719405) (lf 3288719405)) (node (lf 761939) (lf 1044942874280263748) (lf 761939) (lf 761939)) (lf 3359035)) (node (node (lf 112710479126669) (lf 1135002771931267118) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 1099009161364930670) (lf 3825655861) (lf 3825655861)) (lf 15906676901) (lf 3252619)) (node (node (lf 12282159239) (lf 1135019264605601868) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 828740400520232974) (lf 12953575607) (lf 12953575607)) (lf 1990771) (lf 1144008871808360492)) (node (node (lf 2617548809) (lf 882790748645785614) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 8707908128071660404772) (lf 1679437) (lf 1679437)) (lf 1148555360443547838) (lf 5772050499))) (node (node (node (lf 7231862348606289805445) (lf 85768350122012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 882806692436803640) (lf 16308936883) (lf 16308936883)) (lf 2056395) (lf 3162439)) (node (node (lf 96216999387275) (lf 98962489638964) (lf 96216999387275) (lf 96216999387275)) (node (lf 11585104751533025017898) (lf 738665108900970504) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 15503777959) (lf 3506559)) (node (node (lf 1946329101) (lf 698139315229851656) (lf 1946329101) (lf 1946329101)) (node (lf 12953567420) (lf 1062930883168043028) (lf 12953567420) (lf 12953567420)) (lf 1135041812513980596) (lf 98966986031156)) (node (node (lf 7046832137) (lf 1130511268542185492) (lf 7046832137) (lf 7046832137)) (node (lf 114912724033677) (lf 7674737338654227218470) (lf 114912724033677) (lf 114912724033677)) (lf 3514795) (lf 1144052854756982908))) (node (node (node (lf 4899086345) (lf 864785692227010604) (lf 4899086345) (lf 4899086345)) (node (lf 93091568025196665124454420) (lf 1044942876092203076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16980353181) (lf 3375445)) (node (node (lf 5435957261) (lf 1144014369366736950) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150015983770) (lf 936823494652854280) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16980484325) (lf 1134986279256612880)) (node (node (lf 532497) (lf 1044920334828765192) (lf 532497) (lf 532497)) (node (lf 97926681079912863791333380) (lf 7305739397988488773654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023657) (lf 105564055699520)) (node (node (lf 90671650296583557193433100) (lf 1130531059885998102) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1504262753647902734) (lf 936857579513495600) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 3440927) (lf 9371756716550672252944)))) (node (node (node (node (lf 1597573) (lf 7084324429206577840156) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 891803996086911014) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200348022960848916) (lf 9076689898154307928120) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3162419)) (node (node (lf 42334217805837) (lf 819750796135940142) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 1062963871671484496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990819) (lf 3490145)) (node (node (lf 10537312403) (lf 1144019866924875840) (lf 10537312403) (lf 10537312403)) (node (lf 16980091053) (lf 6789140486433576091660) (lf 16980091053) (lf 16980091053)) (lf 140203773485231) (lf 783720904101576748)) (node (node (lf 88859811120685952352403462) (lf 1044920335097200652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 7231952429390097743908) (lf 57729796874309) (lf 57729796874309)) (lf 1139548161054703836) (lf 13087014984))) (node (node (node (lf 4630618117) (lf 9298023790048298139676) (lf 4630618117) (lf 4630618117)) (node (lf 3288719377) (lf 138001997414448) (lf 3288719377) (lf 3288719377)) (node (lf 1827037) (lf 8560226107782356140102) (lf 1827037) (lf 1827037)) (lf 3506491)) (node (node (lf 112711552966797) (lf 819754094670823476) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 639585917098639368) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 3375485)) (node (node (lf 1237141) (lf 138546787385428) (lf 1237141) (lf 1237141)) (node (lf 17114325175) (lf 7305739393590442262542) (lf 17114325175) (lf 17114325175)) (lf 16443662515) (lf 95668450951214)) (node (node (lf 7046832167) (lf 1130512367651176462) (lf 7046832167) (lf 7046832167)) (node (lf 44535388872717) (lf 1107975676877520932) (lf 44535388872717) (lf 44535388872717)) (lf 70927023841345) (lf 138546787287107))) (node (node (node (lf 4764803079) (lf 7084333445201925619756) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 936849887965347896) (lf 1482805) (lf 1482805)) (lf 6510321749) (lf 3440973)) (node (node (lf 95667176464522) (lf 1144013269855109172) (lf 95667176464522) (lf 95667176464522)) (node (lf 1548443) (lf 8560027915313891016712) (lf 1548443) (lf 1548443)) (lf 1908965) (lf 774698305241579536)) (node (node (lf 121506572181645) (lf 747682759421771784) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 7305793440084505690132) (lf 581699) (lf 581699)) (lf 13798732086116386390102) (lf 1144013272338382900)) (node (node (lf 3154485291) (lf 1044920335634071572) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 882806686598234160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227913) (lf 6420169578360718196752))) (node (node (node (lf 79174032212100) (lf 918828887084433452) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025317) (lf 1130538759554515012) (lf 134702591025317) (lf 134702591025317)) (lf 8657838161) (lf 3539285)) (node (node (lf 79724190736521) (lf 105559559307328) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362575901) (lf 7231952413996934955016) (lf 4362575901) (lf 4362575901)) (lf 16980484269) (lf 810737553593761820)) (node (node (lf 319523) (lf 1071941932593037320) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 936831194455736342) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16443580601) (lf 105558888177728)) (node (node (lf 90673421238059478307602444) (lf 747687708499165220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448785) (lf 1044949469739221040) (lf 5436448785) (lf 5436448785)) (lf 3326247) (lf 864770298124697616)))) (node (node (node (node (lf 1204363) (lf 7527055294175667142684) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 1044926383417786406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509764628) (lf 8707908139066776682552) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3473717)) (node (node (lf 86321394720907) (lf 864786791604420654) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010591510958326464662) (lf 1062977065811017832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315693637) (lf 3342691)) (node (node (lf 12147925125) (lf 6443139144) (lf 12147925125) (lf 12147925125)) (node (lf 532543) (lf 8707691942095406694412) (lf 532543) (lf 532543)) (lf 16040960209) (lf 878307491996762156)) (node (node (lf 127005875298439) (lf 1130485979371716622) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532530700077023300) (lf 8707691955289546227748) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 9335178535360133824700) (lf 112155958018115))) (node (node (node (lf 11074084997) (lf 1144000075715379228) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 138004279394352) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1810587) (lf 3408193)) (node (node (lf 7527046286980976582794) (lf 864790090273521716) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515703) (lf 9002650693891923230728) (lf 1515703) (lf 1515703)) (lf 16040927463) (lf 3473789)) (node (node (lf 12416360585) (lf 139646433230934) (lf 12416360585) (lf 12416360585)) (node (lf 4362543153) (lf 738671705970737172) (lf 4362543153) (lf 4362543153)) (lf 68727329169461) (lf 107214061338670)) (node (node (lf 3825606693) (lf 1062934733740933134) (lf 3825606693) (lf 3825606693)) (node (lf 100344237589254090412032012) (lf 1044926379994775590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1729453183866994752) (lf 13087014998))) (node (node (node (lf 13355786375) (lf 7527082324569524437036) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 1062950677531951160) (lf 64324987412517) (lf 64324987412517)) (lf 6241820749) (lf 3359055)) (node (node (lf 1140973581) (lf 864791189785149494) (lf 1140973581) (lf 1140973581)) (node (lf 1564827) (lf 6789149491433807593480) (lf 1564827) (lf 1564827)) (lf 15906726059) (lf 864770297789153296)) (node (node (lf 990895282651873420) (lf 828747552714588168) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 7305649325995941199894) (lf 1630403) (lf 1630403)) (lf 17114783975) (lf 878307492667850806)) (node (node (lf 11745452171) (lf 738675561106538518) (lf 11745452171) (lf 11745452171)) (node (lf 5436399631) (lf 1062950674377408560) (lf 5436399631) (lf 5436399631)) (lf 3375389) (lf 7084324422609508073488))) (node (node (node (lf 5033271307) (lf 918828888426643500) (lf 5033271307) (lf 5033271307)) (node (lf 9002839869819446395028) (lf 1044943975603830854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 106994141370981130044981282) (lf 3473751)) (node (node (lf 79724123619464) (lf 918839882871832640) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107765) (lf 7305793433487435923464) (lf 8389107765) (lf 8389107765)) (lf 139104127393965) (lf 878307490923020316)) (node (node (lf 1466531) (lf 1130538755527983112) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 7674593222366639472676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1040507) (lf 105559559266368)) (node (node (lf 130304812884133) (lf 891802896575283236) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 1099005860212703280) (lf 53331750395977) (lf 53331750395977)) (lf 3440941) (lf 864770299735310352)))) (node (node (node (node (lf 1597587) (lf 810733701276532764) (lf 1597587) (lf 1597587)) (node (lf 1071952929991475342) (lf 1130534359494672422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1540295949585891398) (lf 8707755023276515573828) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3424567)) (node (node (lf 86321394720901) (lf 95663954657326) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651826838) (lf 1130538761970434152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638241477) (lf 3482023)) (node (node (lf 5838659603) (lf 1144052852273938504) (lf 5838659603) (lf 5838659603)) (node (lf 8523341879) (lf 7305586271203111387150) (lf 8523341879) (lf 8523341879)) (lf 130857723298000) (lf 94568939520044)) (node (node (lf 1035927981061849222) (lf 85221681004558) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181279307) (lf 7674737337554715590692) (lf 7181279307) (lf 7181279307)) (lf 14093889002893577404478) (lf 1135019264605519939))) (node (node (node (lf 13221601413) (lf 9371864809538799108124) (lf 13221601413) (lf 13221601413)) (node (lf 7717953587) (lf 134150821412912) (lf 7717953587) (lf 7717953587)) (lf 1826971) (lf 3195205)) (node (node (lf 3154255887) (lf 918833285130944564) (lf 3154255887) (lf 3154255887)) (node (lf 1581241) (lf 7305577260705321746440) (lf 1581241) (lf 1581241)) (lf 16040911047) (lf 3383707)) (node (node (lf 101165137297544) (lf 130852286586990) (lf 101165137297544) (lf 101165137297544)) (node (lf 96718788228421268288241712) (lf 7231871355800711905300) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16443662517) (lf 864790095440904244)) (node (node (lf 7046897701) (lf 738675560972320788) (lf 7046897701) (lf 7046897701)) (node (lf 100344827939109294114897932) (lf 7231952430489609371686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3219847) (lf 138551552344160))) (node (node (node (lf 11208417415) (lf 819749696624312364) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 891820486613844036) (lf 64324987297813) (lf 64324987297813)) (lf 6241755165) (lf 3490127)) (node (node (lf 1140957193) (lf 918834385984782390) (lf 1140957193) (lf 1140957193)) (node (lf 2056371) (lf 747672313524437000) (lf 2056371) (lf 2056371)) (lf 13429720636300764741676) (lf 79170474893328)) (node (node (lf 157234323701774) (lf 891797947497889800) (lf 157234323701774) (lf 157234323701774)) (node (lf 46734412161093) (lf 747680004737122326) (lf 46734412161093) (lf 46734412161093)) (lf 140204310323383) (lf 1135007169977540662)) (node (node (lf 26941055082509) (lf 1130511268676403222) (lf 26941055082509) (lf 26941055082509)) (node (lf 1504262754050588742) (lf 891820483057057840) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 3490077) (lf 7084333429808762830864))) (node (node (node (lf 11476787339) (lf 94564443144236) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1071965573368102982) (lf 31339772698647) (lf 31339772698647)) (lf 1876131) (lf 3391835)) (node (node (lf 114358941221000) (lf 105558888316992) (lf 114358941221000) (lf 114358941221000)) (node (lf 12953559221) (lf 7674737322161552801800) (lf 12953559221) (lf 12953559221)) (lf 69826438291503) (lf 107212853379100)) (node (node (lf 125906229502117) (lf 738675560435449868) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457193447558) (lf 882795691481890852) (lf 126457193447558) (lf 126457193447558)) (lf 2056435) (lf 1135012667535679552)) (node (node (lf 1062944631225090188) (lf 1071946881670430756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027423888) (lf 7305793459875714990136) (lf 14027423888) (lf 14027423888)) (lf 3359023) (lf 918813495263854608))))) (node (node (node (node (node (lf 1138821) (lf 1134986279256850448) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 1130504672680280102) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 7674737348549831868472) (lf 51132995510293) (lf 51132995510293)) (lf 3522863)) (node (node (lf 42334217674763) (lf 810743596881182766) (lf 42334217674763) (lf 42334217674763)) (node (lf 93696104730989123407855654) (lf 138001997889606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1925315) (lf 3318163)) (node (node (lf 1220629) (lf 1135012667535835200) (lf 1220629) (lf 1220629)) (node (lf 12685058205) (lf 1071931486695702536) (lf 12685058205) (lf 12685058205)) (lf 17114718439) (lf 1134992876326379548)) (node (node (lf 8412526040113556504708) (lf 1130511268005314572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1071946878650023972) (lf 57729796874311) (lf 57729796874311)) (lf 114852675792889672658288700) (lf 112155286896675))) (node (node (node (lf 2483101701) (lf 864776895999770652) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 107762541953072) (lf 35737416622125) (lf 35737416622125)) (node (lf 761931) (lf 1062957272789778500) (lf 761931) (lf 761931)) (lf 3391803)) (node (node (lf 112711552868493) (lf 1144009971320225838) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543159) (lf 6789032397843495747592) (lf 4362543159) (lf 4362543159)) (lf 16443547845) (lf 3449251)) (node (node (lf 100065692762246) (lf 1135019264605683788) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575599) (lf 882783596853985294) (lf 12953575599) (lf 12953575599)) (lf 7986913395) (lf 810743601377476654)) (node (node (lf 7046750245) (lf 882783600545136654) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710789) (lf 1044925282094219300) (lf 59928551710789) (lf 59928551710789)) (lf 1148555359906676926) (lf 10939531348))) (node (node (node (lf 1105927) (lf 1134992876326617116) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 1130511270958104632) (lf 12282388627) (lf 12282388627)) (lf 1663131) (lf 3375433)) (node (node (lf 96216999387271) (lf 98962489655348) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564861) (lf 6789140484234552836104) (lf 1564861) (lf 1564861)) (lf 9076870068535266164902) (lf 3539327)) (node (node (lf 33537050976269) (lf 698140414741495816) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953567416) (lf 1098959680723877908) (lf 12953567416) (lf 12953567416)) (lf 2023543) (lf 98962489499700)) (node (node (lf 7046897673) (lf 891797948303196180) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898132676) (lf 936839990548758566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3547567) (lf 1144052852273938499))) (node (node (node (lf 9740205138888510980100) (lf 864785692898099244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593222676) (lf 1130531062973005892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 138553297830044) (lf 3391829)) (node (node (lf 44533509398541) (lf 918839882200711232) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548349) (lf 1044909887320358920) (lf 1548349) (lf 1548349)) (lf 15906676941) (lf 1143993478645571600)) (node (node (lf 794641) (lf 1130531058946473992) (lf 794641) (lf 794641)) (node (lf 97926681115941660810297348) (lf 7674674279463350894614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577798329) (lf 105558753960000)) (node (node (lf 90673421238059478307651620) (lf 1062934734277804054) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 1044943972181000240) (lf 1712209) (lf 1712209)) (lf 3473695) (lf 7084369458605781860368)))) (node (node (node (node (lf 1138823) (lf 7527046286976412385308) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 1130512369261789222) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879316) (lf 891813889879621688) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3375413)) (node (node (lf 81000833945388945089052676) (lf 9371765740242601426990) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730988573316399126) (lf 1071971070926241872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8929278100447367282850) (lf 3514795)) (node (node (lf 12147925139) (lf 9372081002112122585152) (lf 12147925139) (lf 12147925139)) (node (lf 16980091037) (lf 9002749775282748817420) (lf 16980091037) (lf 16980091037)) (lf 140203773452463) (lf 878297596391964716)) (node (node (lf 100617059360903) (lf 1062934733606715404) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 7305739405685070168100) (lf 44535120437257) (lf 44535120437257)) (lf 1139548161054703804) (lf 138549404860488))) (node (node (node (lf 4630683653) (lf 9371810766343270563868) (lf 4630683653) (lf 4630683653)) (node (lf 4362477613) (lf 114359611818032) (lf 4362477613) (lf 4362477613)) (node (lf 1810643) (lf 1044943973791891526) (lf 1810643) (lf 1810643)) (lf 3522875)) (node (node (lf 6346382602072256233604) (lf 864790089333997620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 6789041405042750504968) (lf 12416639157) (lf 12416639157)) (lf 7047274535) (lf 3391869)) (node (node (lf 12416376969) (lf 139646433230932) (lf 12416376969) (lf 12416376969)) (node (lf 17114325167) (lf 9076626824669780443150) (lf 17114325167) (lf 17114325167)) (lf 16577880275) (lf 918829992434565166)) (node (node (lf 3825524745) (lf 936833944174329870) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162573) (lf 828753594659766310) (lf 59928820162573) (lf 59928820162573)) (lf 70927023611969) (lf 139646433132611))) (node (node (node (lf 9597689991) (lf 7527055302971760164908) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579237) (lf 1130517868027969592) (lf 31339638579237) (lf 31339638579237)) (lf 6510321741) (lf 3457357)) (node (node (lf 95667176464518) (lf 864791188845625398) (lf 95667176464518) (lf 95667176464518)) (node (lf 2056381) (lf 9002749773083725561864) (lf 2056381) (lf 2056381)) (lf 7449976939) (lf 783715955024183312)) (node (node (lf 846763051944411276) (lf 1130494775062216712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 8560172037099036901396) (lf 614467) (lf 614467)) (lf 13798700558169410289718) (lf 1144013269854871604)) (node (node (lf 11745468587) (lf 1062934734143586324) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 891813885987192880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326217) (lf 7084252365015470014480))) (node (node (node (lf 1138699) (lf 94564443029548) (lf 1138699) (lf 1138699)) (node (lf 6936804533563976614036) (lf 138001863671876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1585337444088905808) (lf 3359063)) (node (node (lf 114908697059469) (lf 1135012667535720512) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389140541) (lf 7305739390291907379208) (lf 8389140541) (lf 8389140541)) (lf 15906480301) (lf 819740898585133084)) (node (node (lf 1351843) (lf 1130534357481406472) (lf 1351843) (lf 1351843)) (node (lf 125357547602052) (lf 1107967980296126486) (lf 125357547602052) (lf 125357547602052)) (lf 1908921) (lf 107215269314624)) (node (node (lf 95119232770189) (lf 90170355744804) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 114357799878704) (lf 6510223433) (lf 6510223433)) (lf 3424553) (lf 7527136352371890192400)))) (node (node (node (node (lf 1335435) (lf 783712103512260636) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1130531060959739942) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834326425623) (lf 1044936277210497080) (lf 47834326425623) (lf 47834326425623)) (lf 3522869)) (node (node (lf 95117487743115) (lf 864786791738638382) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925158) (lf 1071984265065775208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852564549) (lf 3178861)) (node (node (lf 99516339626117) (lf 6443155528) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523358271) (lf 7305793435686459179020) (lf 8523358271) (lf 8523358271)) (lf 16040927441) (lf 918828887084204067)) (node (node (lf 819750800901554310) (lf 738675560569667598) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101424440460528091144) (lf 9002839860469435924516) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 2089087) (lf 112161125564492))) (node (node (node (lf 13221568645) (lf 918820091528314908) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 129752774836272) (lf 1466419) (lf 1466419)) (lf 1827027) (lf 3473729)) (node (node (lf 7527046286980775231620) (lf 864790090944610356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526453) (lf 6051198663690790535176) (lf 12953526453) (lf 12953526453)) (lf 16577798375) (lf 3506557)) (node (node (lf 1220745) (lf 1144052852273938518) (lf 1220745) (lf 1220745)) (node (lf 70922862534705) (lf 7231862348601457147924) (lf 70922862534705) (lf 70922862534705)) (lf 13724936101522781798484) (lf 95668451147822)) (node (node (lf 3288637449) (lf 1071941932995690510) (lf 3288637449) (lf 3288637449)) (node (lf 100344827885064449117683724) (lf 1098969576328527910) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3162371) (lf 139651063988310))) (node (node (node (lf 10134610055) (lf 810742496564248620) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 1071957876786708536) (lf 31339638464533) (lf 31339638464533)) (lf 8389369941) (lf 3408207)) (node (node (lf 26939175854093) (lf 864791190456238134) (lf 26939175854093) (lf 26939175854093)) (node (lf 2056383) (lf 7231871349203642138632) (lf 2056383) (lf 2056383)) (lf 9224444023324234301610) (lf 878307490117713936)) (node (node (lf 8117414155484147122316) (lf 1130504670667014152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 7674584207470803320854) (lf 1663171) (lf 1663171)) (lf 17114783927) (lf 100066497658934)) (node (node (lf 15772016811) (lf 747682760361295894) (lf 15772016811) (lf 15772016811)) (node (lf 7449747471) (lf 1098979471933243440) (lf 7449747471) (lf 7449747471)) (lf 3391773) (lf 7527046280379342618640))) (node (node (node (lf 9597722763) (lf 9298077842039919706156) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1130531063107223622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892581) (lf 3490135)) (node (node (lf 936828446616682632) (lf 918839883542921280) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094009373) (lf 7674728314962298044424) (lf 4094009373) (lf 4094009373)) (lf 9298226494919463764140) (lf 918841536836894748)) (node (node (lf 1351717) (lf 137997837139976) (lf 1351717) (lf 1351717)) (node (lf 15436669122) (lf 8560036937906308562980) (lf 15436669122) (lf 15436669122)) (lf 1007731) (lf 107215269396544)) (node (node (lf 130303739076749) (lf 1130512369127571492) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 127551939608624) (lf 53331750395921) (lf 53331750395921)) (lf 3457325) (lf 9298023783451228373008)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084369465202851627036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 1098969578946330662) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1540278906820018198) (lf 9002902928456405270596) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3473719)) (node (node (lf 95117487743109) (lf 918829987938271278) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653868811560468630) (lf 1071986464089030764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638241445) (lf 3178869)) (node (node (lf 5838659591) (lf 112156629172300) (lf 5838659591) (lf 5838659591)) (node (lf 516143) (lf 738668407435853838) (lf 516143) (lf 516143)) (lf 15973843152) (lf 94564442988588)) (node (node (lf 8486322024707295297670) (lf 137998239137806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 8560226089090658467876) (lf 15772262603) (lf 15772262603)) (lf 14093884496544902529086) (lf 1144026466477916236))) (node (node (node (lf 11074183301) (lf 85768350105628) (lf 11074183301) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 135250333057072) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1728715) (lf 3227973)) (node (node (lf 139279) (lf 98961818452020) (lf 139279) (lf 139279)) (node (lf 516147) (lf 8559955857719852957704) (lf 516147) (lf 516147)) (lf 16040911015) (lf 3408255)) (node (node (lf 1286299) (lf 698134917183275016) (lf 1286299) (lf 1286299)) (node (lf 106115624304824) (lf 9002758786880050085908) (lf 106115624304824) (lf 106115624304824)) (lf 16980549861) (lf 864790088998453300)) (node (node (lf 7046733833) (lf 747682760227078164) (lf 7046733833) (lf 7046733833)) (node (lf 130305886871693) (lf 7305739406784581795878) (lf 130305886871693) (lf 130305886871693)) (lf 3293443) (lf 139648916504672))) (node (node (node (lf 13355901063) (lf 864785691287486508) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 1130512371275055172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8389369885) (lf 3539279)) (node (node (lf 26939175837705) (lf 100062001266742) (lf 26939175837705) (lf 26939175837705)) (node (lf 1400987) (lf 828737101985349640) (lf 1400987) (lf 1400987)) (lf 16980484331) (lf 89619862126608)) (node (node (lf 237585) (lf 1130512367248523272) (lf 237585) (lf 237585)) (node (lf 55531042086981) (lf 828744798566744086) (lf 55531042086981) (lf 55531042086981)) (lf 1144050111280365750) (lf 107215269199936)) (node (node (lf 59926672416805) (lf 891797948437413910) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504246260973486094) (lf 936856480001851440) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 3522845) (lf 783705506442493968))) (node (node (node (lf 13624270987) (lf 1135001672419639340) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 1130534361642156102) (lf 65424767508519) (lf 65424767508519)) (lf 1925351) (lf 3440987)) (node (node (lf 1543675923) (lf 105559559405632) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 8560181037701221892104) (lf 12953559213) (lf 12953559213)) (lf 7449927727) (lf 107212853395484)) (node (node (lf 810742502000967812) (lf 747682759690207244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126457193447558) (lf 891802890870849572) (lf 126457193447558) (lf 126457193447558)) (lf 2056427) (lf 1135014321366990912)) (node (node (lf 1062952877763674252) (lf 1107975678689460260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 8560172056890246201400) (lf 5839167571) (lf 5839167571)) (lf 3408175) (lf 79171280338960))))))
set_option maxRecDepth 524288 in
private def p21628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1672311c63b0c4517ae31d85ea8bbf18ec2ef462b8d1e18aa32ec68f0d191946347865c8c631a3c328460b8c62182a2e7c6310b9d16fe34385be8c9f1a7432746138d4e184a2f7c6a70bdd18a635886288b6f1ac42db464b8d62192a316c6bd0c59186635e86188cc31a9433045d18d56174211fc6a9047d000e354800288eb1a5423a467f8d2611d2215c685085519f633f842a8cf71a04215462d8cf610aa315c683085518a633e842a858b18b416246278c520b12306c62b058916de31382c4847f183411f40038b6e000a2dfc5bf00052e4625e837684f30d5413c4b8182de32b22c9c5790b2516f61a985bc96eb017c1bc45a786a6320a082c141020914c62be853083b305cc0ec45a18af616822d2c57b0b4916462bd85a6833705c40cd419982e206621d1c3570745053e09f814e82a304fc0a84157827e055a0c3c16f030d06160b78184830305bc0c0418382de060a0cbc171032d0dae1a9836a89af15fc26b458f8af216422c6c5790b1d10062bc858c849705d4125435986b210020bfc16f02fd16562bc859486db0d4c1b6436986a60da21bec4c106f90a4602e829096730d4c63c4acb878a0db2101c2d905a60a5a0fec1fd0596080a2f6c42b058a17b434148bf897a0dfa333c32b189517762ee82c50bdb1a3c316436f8c6217b2047c145011d06761b7813b172206740e18b80852705c414944278d62199a081c4270892040c200436786960d9a1b7cb8106de2b2a339c41d06f710ac33986a70cfd0a4e261829286df07140cecb8106de2e7c0ce84b906aa06ac1bd8aca8d4717b423a86310d29153e02f8c7686fb0d5402f837c86df2e7c0ce84b906aa0dbc5ba453986aa0dee02a837a86df01841bd419d973e331c0ce836f1596014c6688b7486df06740028013173a22fc5cf8385173612741b7419d973e15bc5c88b9d19822b2c5c08b9f03522dd425d8b9f0aca2e8c2b58ba10a4e05c40ce813704f62ce412d854f0a722e6c34fc49d192914e624b84090a71153e5cf856b174222fc2b28ba30a4e12cc34f86a90d460dcc2a744dd83c212541d884dc96af127465e46258d7a18941624b2386520d1245fcb9f117e15bc65f805116ae013c5914cbf97222b2c65f805d00b22d5c591c159164532fe0d78b74917f2e7c63b88be98cb05c463248bf997e2b2c5cf856f026222fa668c1a9170122fe5ab8b9d172215942b5813717462e8413a8b390836096c45f4ccf86a60dba26ec4cf09b933362418485003d332e1aa84b706f933262a8848e997f2e7c65f8cc78ade2e42662c1710339330e35486a299832e4465fc1c117010a4e149819c997b0d4c65e4c9b83ae0b9231ecc9b0c7932f6020836e852312ec14840cf800a004c0674c9386aa324a65dc06118d932e62538c9486eb0d4c067429d8966106c1ba429b85360b4414e4cb78b4a14421bbc35506ed09e602d837a84eb09e4164827498cb01846324cb5886610b419685a49903155c6404cb382de00ec0bf4cb18d6a17de34e85f68bf718ec2fd4caf839a0852656c4ab030d32ae1958294987b08542ba8c3c88f311dc23c85110a3932a6363862f858a18ec3174ca785121b0430ec6a70c390dc61a984a706e1055609f8154994b050c09f80b08d431aac3504ca380ee032a650c17303a2007a015c02300562b3a64fc24105c932760b884bf091d326e35585ca8c131a9430446458c8a1aa42e44c998816325e35986698d4e19a264ac353192700dc1b7452f891e15f4297844899230c4c19e436586960d92647c6a90c89323621a8447079116162b98584884f15f4213452b8696124c1c68364884f14ac22440b98736113c1da40b5816a001c05c43bd85f2136c2c443b7876e109c1de4c8b889a11ba644c5c10bc9164e2308592894315e42c885930a521284247434982de00d4254826d03090d1e1a482c7068d16f6020836a8b77000c2de85ba990f15ec2a885a5086e14c2642c6bb0d11320e24e8368852305c4148819c99030cb42d14c7f84920b9263ec241052d16a62bd85a898f70d4c0b78043003d26e60e781f8936f26e44db844898f312ac021836c8c831a1c3204c7789720dfa040c14301010de61aa837898eb131410d4c73802a049a620c3df0b86179a32dcc410cb531c630b86ac833f05c40cf4c6f839e087a1bfc35506fd31b61aa84c506fd318e09f8c6298d70c041a246558c7e174e35285d28c2f1af432a45c78b8e185a634c5790b25319e355863c98cb13140ce466f8d7a19ba2e1c5c30cb517ce35885f28cef1a3c33b45c18b8219ca62fc13f18bd318e231830102a930d62318c3498bf119462f45a38af6168a630c1430195317e187815498bb184c35386b298b7073c10d4c598d761ab261bc2b7186d315e16c822298ab05cc0ba82e498a7073c0ff4c438622310a2ebc6b10bad3146623833c8c231ac43084c4f86ae0d642244c4d87fe1082625c2411893073c18282e4988f1abc31a4c45860e044c0a94c4384720a22067c4a706dd0336066800f019d1a46363833d0c73171c31c46078b8e181a2dcc5b90d2211d261ecc3d0b39310634e86c2987f085461ec6c30c071a7430145fd8d7a17f2357c6b10d5d178635e85e098771b142f4c68f0bd11aee35e86ba98730b2414b4c3785fa0cfa61ac13f015a0c2c0aa45c58b8a17720a9c13f02a530ce26b82df0891) (ReplayFast.packedGroup 6 0x5441658083043e0ee405d8dc10c9136ee2b9844f11220c7c1f580c31b8217c46dd4dc18bc2185c316815d07be105c4754dbf87d636e26dec11311d214d44574dbb839a08940f481e7010605e44578d87860e361a6dcc44f1a460ef26dbc2251b6b07340f44db3873618b420183ba9b6313ac1e34daf873618aa6d6c3ff0c5936a62858da89b57080c10d4da9865e16426d3c1131b4536960528c5e9b470c3c0a94da1845e35926cfc0c31b3b140410a4d9b814a05426ccc64f0bcd365e1948c36987f140461f859e9b2b020c0a74d93844a35926c8c30303e10c9e1938c6a86870af41a14c3b8646152c61d4d8f80b2065a1bec37d18da0a5a6adcd5b0d653636191859c9b17184c1304d8986520d0a6c3c113029d181e10a860707c136161938c36987704842cf8c3b02b9360e31285f103cd360615c83429aff01740cb4d6585e208e4152817904be35940f64d7d894a06026bdc5570b4934ee0c5860d8636189c306861d0c0634ea6bcc18b042135de18081f09aeb31741304d7383ce0b0c1304d71895212942ca4c63814a318a6b7c3031adb13ac2c94d6b82f209826b4c4db08b6162a6b3c30f18d1357622d83bc85830bac6ae8635067a0b0415f81e904c6359630985f49abb17cc3088d5c9a2314d46884d638a1632026b0c1070819357e1cd83b89abb07a416182629ab719a42074d55831e32aa6a9c4e91aa3138c2474d4f80d603f26a6c3170b35350e1548c909a7f0fac2374d3d85ea14d42c345299a5214a468d8c3511ce23a422a8d4d1aa223bc45785730a6a353c47583ff1a79328618580a3029e04340888069194234e269ec40f0cca0e6c3164d2f813e025c00f45298a5234a468d478b8946333a315c62b0d6d14a669f8d29186a0c2c0b28169062a058469e8d2f0ff624440aa8c5f029e10b42258919020e044c088810d0b7a245446085350a520aa417785870d7218e435986130f163444133833d047205dc46d8d4304562272294c9151232230429a85ad06720cec48d8bd7179a2c4c1d683b117a22f5427485150a8a14a42d04d3f9a520a8469f831b1aaa05840b481651a3634bc3fd830b18be053c48a8919020e044c2b982ef118208e46a94c47867a311c2c4443f887e0f326aacd3f06360a8469482bb115e08e46aa4d5999fa0eca6abc39b076535564578d1b11da3534185816711de23a43f6857305ea353c6a9c53504c6183c31281cb1a7135461828d1b11da044c0b3814f01461fb26a6c30d1a3623b42328cf91a99353e083810b10460c2c0a780a311da35360b387ec9a230bd468885869a9718742f24d498d5a185c1f04d478a160cbc10d8059043d34fe6948d3e9a8b06945da4d43839e0cac0fc8097003e063c06382189a83177c3364d1b9a36208c0b488329a7f34fc15a88da9a7f05a415a88ce9a7b1d7c0b4878c9a73028c69c4d3b850a05641084d39829e07fc0fc81111a6f12940c24d3585fe2c8a699c11304e534c60518c5e9a5f20cc05187fa9a5b0e6c1f04d2b80b2007a694c2bd068d349e02780d09a4b13b46344b6f82422dba691c6b70cba11ba690c03f0309347e27780a703fd3476061815c9a37058c0b088ec995315d42a582391951346626083768cbf030c2ba850107c2195c32f85c30c5217ac361815d0832167a68bc39b0cb5345626c81fe9a2714042ce4c4182420dcc620815c9a233174131465b8b3a196c1f04d0f85720d1a686c5410b1d342e334840a995332a42cf4d0986e6152c1ff841c9a0f152c2cd4d0587fe33441d94d0385e211540468d0182160522303c6070cbd33fe33b86c499fb18c435b4cfb8952060267cc0a302a933de01f817e99eb0acc1a34cf3864605742cd811b0a8e0a62678c49f030133be0c0817f08ee00140cd41f1864a07c2676c49f19d700d40c1419f80b2067a674c2150c061832673c05b117d0d9e204836699cb181c2154ce387c2170c33d42b180b20ac2670c6250be207a266fc03b0305335e2558cd699bb00fc663452d85ca092e296824a8ce70ffc3394cdb8ce2107266cc03d06d5335e0218cce8d0312743404cd580820dd2340c03d0d01334e1dc8cd18c9e19ea663c49f04d60612660c4b904f10e7e1cf84d6997f090414c4c3980ba30e265ec4c5033519163228066995b103c64ac6690cf9320e254818498f311dc1bf4c4f860a314a625c03500a630e2621c49f030530e625d849f186733140cd81850cce060a5d1c4ab03092e8616981fe973f12ac0c14b9d806a05fa5cdc113060e118c0a943d18c360a221e5c3cb08620f420cfc217097e067a158c2170d0d07c6158833e81b707c426a80da959707ac4fbc5f70c191af6120826e8cab130c0cd41d983ae123a06dc07903b100b624a8071005a0784048865506c900be01780db00e20eb4047452b865a0b9224bc02d0a550d9e24b83668d6300dc24e836c8d570c040a9468d8d1a2e4c5b981ad16f51aa623181508d4f01541bc46a58742020234ec9f513ee112234ac2cb02a51a4e61c83408a570eb4295468f812a007a346c68d170606a45bb468d8362070c5b84687897e066a081cc4f02051a16027837e8d0715fc619468186a62b2a14ec34d05390ef62b983bc81730fac05c458b8ae6162a1b1c34b06c518ee1518c42831b05b40c6459f8aea167a2cdc5750b35161e2b985868b1315cc2c4459d8aea)) (q (ReplayFast.packedGroup 6 0x1ac0a182df05aa16a4065821e84bb102412e88568e37111c09f8435132225b40f0803700660f3c53589d1076221e2375c6eb008600dc4a546eb92b200d44f945a98dd616a438d894b160607140cd84bb13f11c6e2d486eb160606dc0dc819b097625922d4c6eb0b5225f40dc81a1131a1c3c4bf40c9828603222d4c435088e0ebc01b83cf059a0b7c0ff86eb0e36236c01b8b5313e60ec442782090b5227b25a9c037037206845a983b114ca1c3c5044b53909e08b403587d68e3727f40dc81a10e35230606889b68dd70ebc16682df03fe111c0a0813f086a050c63d803f079e1bac535899113a20ec40f08879828a203a38dca1b152e1c3e25d819a8dd710d42238143028231ec1e783af006a0b3416f81ff0dd624fc0d5897f033612ec0e2898c8dd7050c0f086eb0762213c2d480d1122d16a6427843d05aa066c26185a90a0221e2375c959035628240cd84bb038a29921d7c2cd05be07fc38c871b059a0b7c0ff814105aa050c1d788c111b61c3c10d8171003e04fc37581630e412d1e0db89688e1f236c0a081430e1e2d1c54f8209143205c400f848303352d1e387814301a205040a1891702e2007c1a98b5291b72d1c46d898e91830ebc38d82cd05be07fc223814105aa10d40a183cf06a6007c0b8821b1222245c3878b471182263a5a3c1dd03c227ea48bc9170416081c50d4917888e10f421a8443133208244db4911828603421d7c71b059a0b7c0ff844702820b5421a8143146e260451c89ef075e078c1e78353003e05c410d8a010e1e083c068899c8e370b3416f81ff088e050421a81430e3628dc4c0891113de0ebc1e683cf06a6007c0b88a01034e145c51943af93de078c0a08143075e0ec45138353003e11f41b64911859a0b7c0ff8718918325fc4bc897d040e077c38747198282050c38c471b91820b3416f81ff0282050c38d81df03c21c644be471b91820b3416f81ff1222111c0a084350286245c1e78b47075e0eac48a8b030e33060c0b7847b003d0ebe0a081430e321c6c00f43ab96b20ebc1d5898496b3262c1d88a60968f0b7c0a082d5028608643878b53003e2d1c38c4b538e362d1e06189a5076225e2581cb03034206dc4a64b0393da06ac4a54acf959e06e40d689ec959f27e40d08a14922f0b3416f81ff027e050c0a08353003e1ba40b1871c922b03c463048c1859a0b7c0ff89110282050c50c88c1003e05bc48a48c1859a0b7c0ff89111432230448ac1a113f5032607880c89223111c0a08435028605c400f835308f60f3c488898f122a060c4fd491586a629a40ee871b075a2a340dc85171529244621a844706a60f3c48881df0e36245448b81b91319245e21a844706a60f3c0ef871b122a26141d58517131524561a983b1075e29840dc851714c9244623d83531222078438d83b1030627ca488c18312f91c3e0a081430e1e1c3400f48db83be25f2460c47b0305139e136818089c31384273848e8cc70c3c232866318d214ec329486f98be00e41de47fb83aa087a33ac44f1abd194e27284df091d0dc662f8465061e054c01c836d06e213942ca45fb87be170c33a45298642140461e422189d60f3a0f6c1630f9d052e6118b03070a30b2015cd290a52346c110816902ca21bc3fd82eb0056052c46085fb0106029404e89110ca608bc154817916f614cc15a88db0472098430a86130bee1acc0f68d6909b2359c48c45fb922a317c48c84570a660bac2fd82a902f2244423183fb02a2041c088837504ce0f2c30984d90d66162a1dec4651b45052e29982eb060e044c6c38153014a24542258465122224642b98d690d5a0e6c31683ff122d00ae110802b1a3504ae0898274805705a443782eb02ca1fec0158083014a24441de87ed123215cc22d84db1ad21ab435a864f0256053448a8db3168e0cec5a9412b82d205943fd87ed12320294488812b02d205943fd8083014a24441de87ed1232136c1758d690d6a193c356845b0ae6052c48a8db3159d2c3e17582271b692b3e1178b468257054c0958914877b05a41de89190fdb1194331c30f0b1d0ef60b481650ff60294488891509b6116c2b98169062a14d4460830702260aec139815304ea08dc168842d02ee245c1ff86631b5e0ef2331c57305d60cec2d68d83123607342c8850b113900ae437802b122217ee62f891909b62454175822f0256053c18388c10a6a0aa40bc8d690d661ad430985f71ae504ae17581070226230429a82a902f235a462e82668057245462f89190ff621bc1d2846307f60544088811302fe230415481790a6a2e5c587819d025604d41fc8b59159e00ac33180490b9e019a110cd1b10be23b40b387ed0bf608844738463014a054462f8111022623bc4578dbd1b760fec0bf8179033a11b45d54dbb91de11441ba8dbb0b161ab4477857311d20fec1e483991b8618b26ddc4d91b4f0fec1e542219a36217c2fd822109b2136c4778d6788ca359a329c4a9030d17ee17c82f111de22bc132c4651b4d0886476844f10be346c11088ef08ca0c3c62f8da31b4e020c08388af07d60e6c1dc864d0ca6184c2fd8dbb02f207ac16182649b7714cc2c7422191da217c68d839b1b760fac6e0421d84420b4c10e4dc19b8215cc22786ad0c5a23a46e1c3ff11d537062b9844f077a35a42d58dbd11e2142c1978c810b22233c216831b02a6) (q (ReplayFast.packedGroup 6 0x190416a80eb043e06ac65e8a148d2f039410b8965004205040a186970d3331ec2ca469794ea25945328685870a00aa341c1c114a100a60118029130919864338163101919160db81c113e1190e15782728c8314540004027804e008c4be40e58002190428a802b004205040a1864318f603942d446438c860e441c98a608c8725841c689588c8300840e286410b520082320c02b00420b7c0a082d5028631ec072895907062574075821f035a32f44a640eb85be0b540a180d118ea09e206fc0eb01be262a2d4c1b9129503960e28020805b06fc4f74021805a28cc4c080e50b5228ac0108951006a27bc0de813b1449008601081c7071606cc0268a2514020a4c51f813313b20374305c645053916a60168a330b52182c4a845a981ca00b4519803513de069c2d4460b836616a66368a00892b05ec0fc40e581ca00b451980010b52289c0a18141092a007c1aa8a2b0b9f0e0c0154495805a125451945a98946153e1e1836c81cb00b451981410286039400f849582de05c41fcc9ef034e2802072ca2f005a28cc4c08447027e10d41a98a2707920eb437b84970c7e19841d6838d01ca058c1fc402d9302111c0a08435028600b424a801f06a60d545138a2b042e28bc1e484b1875a0e043c444958002146416f8171005a000424c8981088e10f416a8435145e333c51383c9075a144c51c821b0b221cbc280879e875f05843b940d78282050c666402d81ae25440168a2700021464517838f13020eb4646843d05aa144c2b28a391482164451f85991225035e0008519005a289c01a89ef00660b3416f81f9130228bc64683ad01ae05e41d78a2b07630e0401543af859a0b5416d854f199615bc4ec8299147e2894137828111550eae23f84f6842f1464000402d808600dc4f789510376023a000c3af005a00045138043006e27bc4a881bf037628cc047c56f144900060168981146e0ebc16682df03fe111c21a835b092a0ec41e783ab03c627bc01f89c1006a2544010813f011e085c1b2863f0c86174c2e78181095228f420488370112000210bc391070a085c519408f806a254401f82cd05b6023c1c88a330ade15ac139408f807e270401a895100420d9431f86430ba6173c06e800180ce000404743ab886a111c1ad83cf005a260451b83b1075e0b3416f81ff075600d401f8951096216a451281c70ad628ca2d4c4b10952139a258c9c10b5228f21d5c435088e0d6c1e7802d130228dc1d883af059a0b7c0ff80d7008a04e44a889ef0376289210bcc771455035e09f880f006605144e0402d875e0b3416f81ff088e10d4016898f042e0f3c53483ab12d200d446d84b114f2035c4da8915151a0eb41c0886c81af00cc4e7813f01ae182a258c8bf005a0ebc1d58969006a27ec16f82d5034206e450c8a950976066c342821e875700b416682df03fe0eac0e28a94875706dc4fd849f035607040c08a1914aa12ec12ec2af1989085e0218037168e27ea038c07101ae0242016c02d059a0b7c0ff83af04ba07842238435042e0d6c1d883cf027e203c16682d502c20d144304217859a0b7c0ff83af096200b41d5825d03c204fc37589590082251407181450f9605dc07a8911042e2c0a1d5c25d03c204fc01b80330756270c071860b828a01ac3e543ab886a111c01b83cf006600d40f083b10a4a0ec421a8447079e0b3416d88bf10da271c1c189cd0ad609dc1d54525827e21e212ec93f006e00d401988db12fa06e44c6856b12f625f44c282cd05b6264c13b825c805b00b425881c5131a12d44c682cd05be07fc0d581b7038225fc4be8983198a127c157818089bb244410b81ab12fd00b625883af09ba149401681c51362244410b85b983562852016c1c5005a29940218595836e27e2016c0df070a00b2292c8bf038a29d226ec1b709b90eae21a8447079e0b3409f859507562154407887710e214d408589d289bb13740318b0303c20ebc16682df03fe111c0a08435028631ec01f849f079e070429284e7035628244df8a1f076216a620488708757145c1d545258356281226ec1c1096212d41d782cd05be07fc0cd85250a0a1372016c3b10059149625a8cc5056a27c226ec00d059a0b6c01f849f19e2327426e853d04e5137616d8443052627b2258c3af0016003416682df03fe111c21e82d5086a0b6c22186830b52086c38d81b7038a070429284b113fa2a5c26e8a568a4b0b6c221897d131a260c26ec49f09760a4c5a944b1886a111c1d7843d08861a0c16f82d50b52086c38d81b7038a070442783cf043e0084005800d059a07fc0f080df0962149426e83b11982296a26ec1e10fae13746368a5a89bb078409f880f09ba1a6c30588568a4b04fc4fc8a65007e0ec443c89cc896312c4532849509ba0ec41c286990c820d92258c4b1069a078426784bb10e627c4522849f092a13741d8848f0d2e1c5c29285b890e712ec16d844305220a4c439849f16a7123c4f6c4e70a6121ce4f989d513fe0ec420d8872909f002c00682db0886010c4fc89ed13e11c6e16f82d50b52086c21a843d088e110c34183af0016003416d884f0e360d6c37581b9036a25944aa89ed89761274149848f0ada14c238dc84f127e078416682df03fe0ebc16a85a9043e1c6c223813f086a050c1e7895909ba0ec434d880f0c16032c42bc20501a6058411a484f875e) (ReplayFast.packedGroup 6 0x106c141888a804f02ec49f8951004e008400282df027e0b5407a802900ba253410c82070f9a2c0c0d681a9028a25944aa8cc7128900a60ac8946804f0084013898101ba03544a8804f1339009e07480e301b224fc02789788043000401380290042128c01b854e804300bc0108049004e01d401a8033005e00840158acf18da01c203ac0330042050c0a0801f08f60d5401781ad0386035c0158071030a01d41c18a0904ba291203aca0d04ba2922038c1b900ea0e0c4fa4033804e02140388032810b00bc010804982de05c456740338052000428a802f004e00840008033010a0b7c16a821f009102160148915004d01260178a970052009c0648cbd13620f6c53a4033952e299416f814105aa050c50a821b04122b3c0d484a5006a0614528801f069209ac54d89cd08121cd2017c21700530004024802f0052144c5444029804e00a40178049097e00840008cc50066129401a818503860abc5264033805e0214010402f805e00a402484f9004e05c403881890066296c1ea80908067050c0a0802902e200cc00f802100920ac406f80e7088e10d4013807107920eb407c86da806700bc01080e50052009c02482b1006a06e44cb83d513e900be01080e5000200a4013817100e2012428982b101be05040a18355003e00d401980eb092e18fc2e981b9132e00bc4de40eb806a01d2072c0010052111c21a802702e201c41e480490a260ac401080df05be0504166814314ca0eb40728355003e00d401981f913f227340ee852481cb26c41ea8a7481bf012400080df0a26263206fc021005201241588979004e05c40a0814301be00d400f835507aa262206fc1b912f902160dc819c80930124290407594ca06e44f94073806a1c62024c0290976009c0248cc4809b1ddc0b186f480930b5416d85650ade04c414c4029804200a40248acf088e10f421a844318ee0132038c14102860d4c01b801e809b28340d0869c805300a403a804d05be01d42238073059a01240fc8029004e0084000843501be02141e48071075a1904072408585aa0b7c10c80df0282050c01b801f010a1cb2072c3d5132d037e1c08071006e1e2a039c07300eb0b7c024800100420b544888075043501ce16f80490002111c21a8353079200a401082d5043201340398085922e01d62898ace80e71cc41d6807187aa2692026c3d512f101260148143028231ec2238435079205bc0138035003e0124010804d07622612026c143028205bc01a801f18f612c4504804d035a15bc532404d83522912024c355004e0b3409f82d51312296c1d686f7028a05844e38763026a0cfa014ca111316009c0108141027e050c0d681a103522a240ce8a4d02de31ec01a8cdd0692007c53089c9152210240a286fc804f0b7c16a814301d601d40148a7102f62a3c013821b01a20f6c4d7402781d600a44b0807514e2009c01080df01ca02140268141028606dc0e0819d149a31ec148829314c2278c54983850c1500a611a8049004203940758075010a00040398071075a262407f802880e708d401080eb01ca01d40428001088e050421e84350886050c63d851300e60f4c0db89fc8053051c4c440278282050c0138c7b00510126024823580ea25740bd83d312d905ee010800101ca03ac03a8513010901260108075088e050421e84350886050c0248389071e296c63d8073836e1a72024c02101d6039403a8085009201cc4c4414787a6264207fc3d509ba25e2039c00107a61a5a038ca5b0a26051a024c021036e008407580e500ea02140008447087a10d422180490d3a0f4c07f40498092008407580df01ca01d404280710286050463d8a5b1276008c0d581c1141a292425d819b198a0a4466e820504f6277c03989c6812329ac04889a480e303ac024802101be039403a808500020704038409185622822038c07101220f4c1ea8513088e0b7c21e82d5086a110c0a1821b118102460a1814118f6008c25d819b198a0a44102827b0a26051c1e9809113d224f4039414787a629aa038c04d004606ac50281470ba201c44d082b107a6295a024c023004203ac00080e500ea021424c81db03ba01242e585c918ce323c0bd82350a26050c0a08c7b0e3200fc11f83d31492296c4e384e706ce2a0211fca6b0122295c1b384e7154908d6223843d086a110c34e89f1009a2c0c148829313aa0a744ff417b8382008207fc51313f9012601080eb01ca01d404280ff009a012c0248a0d13be0a44084c1c1149103fe010802301d6037c033409193fa295c66e89d0810b111c0a0813f086a050c4c68965151229d401180df07120d34026809101fe07744fc816f18f60f2453288310f0e1e24042801f007e273408481478b96019a084cc670b7604241b140ff931a25945448a7501be024402683890046111c0a0813f086a050c0db89f902de31ec1e48a65106221b43c4801f007e05ec4e688bd0216019c31e8362812305040a183ad0d32299203acc6d0b7101ce02480ff00ce172c2e485cd18ce1744304836506c60244049823508e211cc2038403021601d40398147062a08fc2f6469b8a7614c22dcc69b129a16e401081a90e2f15bc4aa46eb89320b6c22184d1091e15b42b385308d3716e401081ab038215bc50246978a262642320c1dd10d916e607280210b722592075c02101ca085c4b2869705be)))) (q (q (ReplayFast.packedGroup 6 0x9da1b2c17d03f90d8e02981968693156c247434381160fb46af428d89b60a3216dc30b015a07fa15fc50b0a350a7624782910527064414b420185b20802148c5530ab2123a146c08b03d10a2e0f483b90c6217e2136c30702a509ae2828509091d09a618d8c4084bb0394650424b86060d0a11fc3eb0ce908862308220846b0c1c6994217863a341a067c309019d07de22b8d3c82f70be46b44147861633e2024c269009104260218b9e8203010c5c040ff82aa21bc05940eb8646166a074c5530ab21382072c0a31b0d038e2ab829881c30b4c16381fa81af0e6c22a842a819f15042c640778436087c03b8d2a816b0b4c16384ef03fd02c62318154812713d42c94091865e142c2d1408f8aaa3322039c28d057e0a2a038c3ff0bf6107a024c1010495008e0a08143004500be02b80d0805b058447b4029870e00aa013c4ef0161008e0b7803b003d00060008029004600bc0138031004201840148023004e00c4010802f00b200b40e289b114ea0f6c1ea8a970a2a2a22016c029004600bc013803100420164515899d07b60f5451c8515145d009e013802d1465009e0e28594804700a4011802712a2259401885a8806700cc0e381c5144900ce3418a328053144c02480310046009c01980291472070452b402980460124018802700660084014806100e601641ed807080e704245154071934207044ce40338ace01c401180490062009c010805d00be015c0148033012201cc1ed8a2b03562832039c99d03562662038c071009200c40118027097615bc0144071809200c40108005188612640c2801302de0b6c221807304da01c2039c499009200c40108005030a004c011802702de0b7c16a82db08860a6401480590332087c268848f0a7a14c2014c07300522802039c1ab035e2892038c5311aa100c601d80308093008c02489511296008c0da8716809301244f7856f0c8901260dd81b7011d008e09d81310046013c02489db02b22682024c0230262014c02780b502b226640d4899c806312940fb81828047008401880730282050c06b801f02e2008c03680670126144c63b80cf009201c41ed8a8e81af0b5409d82cd067e0d5401580cf06e604fc06b404d809a037e0b081690e09035e37f81610edd033e09d8a49088e10f421a8443145600840da80730d3902d64eb81a913b1024e076802080e707dc0394023959e0fe45194001800200140498a690056008c50c80cf136a016c02780b4819f008c50c802b012629a4000800502b2279c028805f016b25a453c838b152a033c05a8b57093a037a011c02b012629a4000800500462a34030805314f225a41c58a950d020b7c1668a3703fe06dc62189fa812700ac0498969070a29e40008013000a03a407240938002013c02889b502b2279a000c00101262a540118a8d05be0504166813f0286035c079896900560e445348c7b007a0f1407040d781262a540118a8d01ae29a4071803112d2039e1c8802a81c7024c54a80e714f20d540a0814301d2007c0718a1881cf024c54a80e70055035e01e80d681cf008c546838b070625a4534803101af0f1465240938002008c546809312d231dc3408a690d0a29e205ac1a513f5024e000806781e6012e018806c8047024c4da80e7016a008c4c7803d0096015406b404b8126012c011898f07ce0b7c16681fb01f6019a074c141028605c4030801e816b024c4da80e700960f9c21a8447078e024c011898f016a03ec16f82cd027e050c01880e183f602da05ac3e7086a111c1e3804b13f6008c4c78ca5006225a40d281bf143203a454a4093946e012c4fd8023131e0f9c16f82cd03f6019c0768b4680cf111c09f8435028602d4057803d078d012e011898f07ce111c0a08435028600ec0258a1900ce31ec1e38ca5146e024c07681ab12d1024e011898f028600ec0a0806702de007c1aa809280cf038453c8067146e013c4b4804b03562862070c05512d2012c07240df859a0b6c2b782730309012e025805900c2024e07389b48097008c4c7803b02de05040a1801f06aa29e4025806787aa26d2025c023131e050c01d814102de007c1aa8a7905620f4c54f4023810603ac4da804b004605ea025c14701fe25a41f38447086a020c1e6838f167229a2011c0ff12d2012c0c4802301c203ac4da81af01be2954049805b00ae29e44f380670b92323c14e85671545024e0a38cdd139e127c07f8969004603840a0814318f629a41d6814500ce172c63385d106ce024c55081db09cd051e07589b50106051c0bdca1900b200820a3c9fb01fe06944b440ff81d626d4041804f000103ae075896907ae0f5454f8a79097a14e2071c16f01c503ae04180e50042018407340e9897601841bf40e787aa29e2072ca19035628da06bc0d706fd038e0d389fa81bf28640d98a9481b3001406840d580b20342064c45f05f61622048ca390356286a042c061197901d62fb863680e30f5c1ea8a7c8093111c21e8435088626bc4db83d3135500be0178a01038a2852017c1ab036628ca014c1c11409009e010800512a2009c4a08059005e0b3416f802903fe310c5814029805e0084013894100b6016402b894d12a20b7c16a81a912aa00cc4b6821b0412159c01440338022004c25a86ea805f0084013894100b225344a881ad12c900a64a3894d12ba0b5416d8973053e) (ReplayFast.packedGroup 6 0x110e228844285bf0c8468942cd85be000426c82cd03fd01de4378076863b0c74654465f8646197a4fcc30b1a7119ce226867286fb017c1be49f7863a22224facd5d1019274e0b489d2801f003c00280b693e72b940d28bb28d2f1a5c5de81ab15d91a5e0e0869693e32b845d881af179927be19882e4898b131424749ed95da0e0c57749e997c20e145f349e797fe0e14604404180820daa4f1cae715c20e0c571427185a20b1c13849df802a002405949db834206dc56c49cd82de276a34cc6991399276e0b981fa93b3113c22688f293af335c1e546559b1e195465f45bd96720da42de84a704e9126e24d849f04e1045e08b836a906f114422689008087114c227844d106d01060218040822f0c1c08b803d029d1a6634c89d7035a070c56a49d78d322b6c0d48af08143028400f49d5894a33aa1d5c477075520ee2288453089e20ea4e9c1630de121062288453089a21024e8c16902c620924e7c4a306d11c6602a803500d914ae2bd82410a55080610089d1139e069c0df871893a308040e381b10e31273e56381b316e5080610089cf034606ec38c49cf97820694578420197262ddc0d78acc80830c1401e8041040127364e68baf176a071c56949cd939a2b9c0d88ade939b06cc0d78bd29393090c08781049387015c02c864083db059c0b481ec8fa71f4c4e149c788a2113c47c443d98aa10f417249c39386213411887dc8fa708cc3e940b1814a02c2143c311050d2486228844f089a24823e9c22b045e1f4a4e1c22d044a1f524e0c12102b926f611289bc937f07fc01f8d36937b073410949b7821235f44daccb3079526c662c8588935f08e44b649ab824a063c14d49a5996633dc0a749a186022c8a4ceccd5079126660b287768f7f1efc4654997839a33a2054c0a90222053a065c007000a032a279c4f30a7e16324c9c5570e5e0a6408d815c832b065414d499185e61164680498f832e0d8c02e813c931b152c5b7497d88c604444be415f82ca057c41546918d22085a4c5c1f707fe18aa128c1211295093e1278251029102b618580ac931306cc5dd4855863a21524c2ccfb1afa16324c1c08318bd2606174826292ff0b240aa497d815605424bdc887054622324bcc2ef0b1114be260852e92e70c6c19188e492db073417885b685b713bc16d425585ea162a0f3c5f30b6e09540f3472f8bc6179c2db8603046e1cbc1084093861a024a4b4c4ed122a16324b2c249052d098611c826092c314540fe47bf8546238a3dcc7bf0f712576123829892b30bfc1a2495589d610024a8c54b0c75189e188831711c908866c58626815f0d4c1ab80af044113c623084f1129b14fc20046938972123a12bc2c90531094612b825113ee0792127c2f1049d094e12981e485870c942ab8692818317fc060424f8baa176c31285f70586093c0f2494b863a152c6538216927b07e4252893c928f063c10c4945839e314c4a0c1fb007624fe24f8184927b00d40c2493b80862e8a48bc917115a0aa446b4917854a0a9c45b491583fe07ec01d8c82807300ec01c826e92270c246c04911843e086c02c8ca291b7003c00280b2815f006400680ae91830c1c45e48bf8f3e00d413748bd82261f346c348ab83622b7243cc9710b0625aa43bc1d501361a92439c5ad11011bde26586f690e3017410e47c38eee16b43e147bf8ee616b43df486f82e605c410d486d97aa2dec0f18b1290af352c142479f84de1e7c0c148558a96167a427c2410a8614f414e48318afe326a407c3091a191f5e108811b03120a523cbc7970f36007a3e6c79f19be09ba3e5c32d1af51e7e13784a904e51e2e3258427076a10a42054789820e0ef2162c5e905891e1e13884a508e11cd611a82d1186d1cc659581e3163d1cbe0c482968e5b13e464040c1864203046ce428d85f205ec658828c8e3706f45da471995aa2b0c0de8ada8e2f141c2d146ff824e04f237ec427081d1bde26185708d3b1a745c18d4515cd1a7634e81b3037e2dc2375c1251aa91b6e5758bbb034a2e2a34ecac5034e2b4a34cc1c1038a06ac5e0469783522b5a341cb0503722b42019c03312ca25440e189548ceb0e0c57e464595ba2bac0d68b048c83090414a4027804e07e231fc305022e02a40a744498d5a1aec10b435986b2112231ecab50b062aca31bcbc315ba06ec5bc460b8482155c14b460980a61952201c32f08051436120855b0cce15f428645fb84220b0c14245ed85620a5a2d4c5a911c5174e17785868ba302ec0c4821c8b9b0c242a080cf09ca11c22e5c3091ad9172617682eb102114361208667065615fc14e44038a1e143420145bb89da033a2dcc4ef03f916a60c588a48b2b05d421e4593839e0cbc285809107aa130c62d45678176087a2aec11b0531156e182817d0a8609c21fcc04f00d902b605683f88a9f05f42a182748a4b0dcc1ef45058282090c62444f584220b0c14744e7964a363c5d744dd82ee09ba268c6230d7112c602e819a8687116c26d834283b30b6416582df03b1125e16c82cb04e111ce22b858a88e309c4139803f0305111e122853d190d110e22d845f107110f6121801e880f0a9c3ac4403860a312462a8245091d0fe62318156869315741a443d584360f5410f436782a60d9c0aa41d998aa07641724277862609da1eac05919890d9e01c80b284ef0c4444642018402)) (q (ReplayFast.packedGroup 6 0x309a203cd2900990cde3d5878d0f6a0cfc6948777020e11ec2458759080e1d240858705077a1ef42a2833706ba1e6c21dc4631b350cde29a835506a60cdc60f81330ad22dac20d8c2a880f1e34694877706aa0d4c15d843b0262101c1a08445031a3012222c7ab0f1a1ed41aa840906e6302c2b58c08880f34a420387768883193c1db443b85761d643d5878d067e34a43bb8107090e120c23d801306a6101c662843b0e0a0ef45cd80e50f7a1e6c27b872106ba136c600443b820e04f43c687b5067e0d541a98145087628343d5878d0f6a0d54204837318162efc2b18283181910ee1aa835316c62d94584838101e62d9a1b7c30904e5038e120832d01c50d064f6838b07222ff219fc6e31a52266219bc47b09160d4c12682a30a6a151460142fd85ea31440fb42d78f7a136c390429f8d16192c6ab4279865a182a111cc8508dd082e0b386d684130d5c1a98db0840f0e6c1f6865e83630cd45f2418d86720cec5e641858ec60d743b4418385fa36220bec373146505b669486d6820b0e4433a40d787363562033c5df01ad018634b89f080bf27044f1404f8372013a028c3f513a1013e02381bd17a1011e60881b517d90056015801500a22ce4023804f00c2132c02f406180c20e241c28a6280c3258c1c0895a80bf00540288b39008e013c24f89770ade15ac0b7857d0afe123c16782d70af214641a0805f12a6255c43c83370efd011e00a80511672011c027849f0aca289c2bf857d0af215ec0b7895f14be0e3c539851714fe2a1c2cc80610976123c2b585190f922a0c2c18a7a80c300540288b39008e257c51281ab1459014666b805107f60b5c167834508661f4461a8c451349017e1c28a290382291a028c44508660f2401883c6809f013c00a804719ae287a027c015008e335c515895f0706256a00ac047006a0054027893f00a2018453b4051809e24ec01a893f002a014c02f805114cd017e1c18a350276019a028ca0b035a28a2027c2d7002a013c02880530026011c2bf82e10afa0b740b7806900be26b450789e1020a29dc24f848f043228b425b8207053e2a1414180bf0fb5041600a804700c3014c50781b10276292a02fc01500a6017c1c18105054206c416782dd141604dc0304105859e0b7409d8137148e018665c827280bf005416b804f00a2014c170821900be018425b84b50576041451d83db133d041616b82dd053e04144f583db13290416082899b0352268a082c105140e288450e841b0502082c445410587b606a452c4067942e06a4529405f85ae0b8400a804f00a6086403480130afe15f40b7848f093e05f451a8c370fa5005601a8047002a11ec0c2806d06a6017c07882cf05ba04c409d82790ad6018403383831496070c516406786a626a40ac89dc80c327940ac89b280bf0b3c16e888904f215ac53b8a6707022a2a00ac2cf05ba00540c6893a802b00d4036805f002a0b3c16e816f026e04ec0308d2f0f9a05fa030c035008e1114170806d00be019c09d813702620b5c04080c500c21954320810502da0e045078a4b035228b20b6c2cf05ae0cfc2198153130e282c51489c5148e27740a2833504fa207a082ca31149e06a4509406780ce03c4040405f806a0b74220816f00be007a030c2e1059e05fc0c284a503fd017e09881370209011e023806100be060c0b6813b1976291c0d88a0a82db018402f871905c20b3c0b6418d997209e20c1c7190d260b841678a6702db042468f8b3880c3011c349806114ce1a4c0b784ab098a28e2030c047038a06cc0308cbb141501860b784ab098a280a02fc16f008e256c25584c5129e1a4c1b78966808f0d542bf82e1088a15f4171843b05ae10cc2bd82dd02de0d2c104849307220184262852f091e12b425e8183008e017c02d805512920a7c1118943129e25d44b78283041e05b4445888f031a13ec2a486a2830708241c8816f00c213141c68183129e0dbe0d68952830705bc1aa84c505c2111416e8441006a1c640c18131026e041400f8d2f010203c451881ad142509e609b813b04e5018610483910952129423b849306960b5c16e827918f2011c02f806100aa25244a7896b12e2250c2578a2f12de133c107836f12ea15a414a84c086df05b4293828308ea0dbc0c642098d26157c4b3805518f21a4c2af896706aa15fc222857d05c610ec16b843305ba05bc262852f091e2a7425e81310276279414c8a5305020822349c16f093e1a4a2afc55f16ea28dc6328a39942e06ac51a4a378ad20b5c16e8cbb053d157e5298cbb035e285a260c57d0af613042af44c58afe15f41aa84c4946724242808896945f15fc17082d70af612f467382190a211a4e2bf857d06aa1a4a515c38b0722297a4bbca6f070a25da513c975150a0e145364a25929e283c1c28a0a8fa307b40af87f502c21f42444c889070e0e3452f488994e60e0c5314209946a285c17082d704362a641048a3514a60b3c16b833f066a222250fca7714ce0e144b34a1b871600aa50cc301029d100e2bd84028c6f18dc0d781a315a128560d48adc9423068c5dd4a0d86e62ff2504c0530335281619785a2940326dc4ffc179033927f625c837693f707dc29a8d5a80b3016438749e9864605724e0c9e907220e2c5ee473582fe060400284771989182e157860a856f0adc39a44f3861a13ca437c31b1381) (q (ReplayFast.packedGroup 6 0xa8c11c89808daf13b44e644d782e205cc26b460b8c161cf4153873a8a2b145410e46a38d4605a40b386d28d471dcc0b286de89af0cbc26b46978b56085a14bc2b5052d1a4e0b081690e010536228814c8d1f11844aa433f8b6216bc3e2427f88ca0cfa13ec68f04fa09fc5af427d850609f45d7468f97b209f45b0468d82e205bc33acb8b14222f6a339c17102de08940c5817916e1199e28080c31875198e312860f1ad517762ee8d0285af05c40b782d6895f05c40b784ae83bb2e545ea81dd16291986260865395be06945d743af8ca634a41d746539a52274a2d1c6530cc215ac2d146538cc6194c37681630e89194e3298661857a19564e983af0e01194e23e800b0cce1c0466783af090a00441bf813d02e2006c0ba8127064a092c14b856502de19543308653070a0e445a846678b4619cc09e46638cc604f4333810b0e02168c339c9d30aca05c4008801b02ea049c19282968ccf1bb43a2816b068e1cf2331c2bd0cc61bb43a2816b0e79198e15e810b13a61c0232ac17102de1e3c29a8655158119860b8816f166e2cf40d28aba8cab2cec0d28b3e804f0bfc005817302de005c01389cc8ca72af455d8ab707062afc2b7856b15720964560464386e600aa305c2a505521d4a2e9c455040d171e1cd8cd28b4705c40b7820089af142c10d443189be10c42c8842d087231a416584d688630b1c1698c690862135a2cac2410c85163e2b984570c5115fe1da842908190fc61f8837307c5143e2aa850f140915a61138c908a5f11541ae83ba88ff06140fb41e783ce0952140c429083d09f6140827d177109fe5b0827f16b910d62c7842d086a169462a808e853b11fc1578241090211dc14e450d80b60de2270c3cb02020672269c3ff083d0e8e0918125005901ee269807b074500360068594887b003421e44a1801a213a201c00d0805076600681d8891f00342864349801a0d2203bc00d00ed023e006808e81d300340744487801a354a14ec00d053909ae006826a852300341484475801a198a222c00d0ca5101e00684e086af0034697425d801a09721aac00d09410d4e006848e803f003400f4337855e31f2105c05506fe11dc649419b806e0daa0c2c52f0d59050e0298477033502861c6802a809f003419581cf0482199c2828143059a00e400f89c3128d004e0098661009b0584408402d801a02640504023801a02743474021801a008c010401993a200b441c401382c605a4406400d802605a4694875f001a082c009876f0ed20ffc226840706ae1d8c0c283f519161114345877f084e35841de400d802634a43af85690dea0d54006835300320134243804f0ec6061423a85bb0e2a02dc0468337162d11d6694875f0ad2013402784748ad334a4105876900260134243844d06ae359c232830f077a317c2c78763030a136408380830a660fd41db84150abf19a432645498a661fb2105cd290416004a027cd29009e121a297c6bb05bd149e26c8d6689f70bec0a444f7814607e2267c5ab1ab912ee34684bb036a06e40d08bc0897712ec0d1871a870f0e1c1c98af4898b06744ed89f289832dcc5bd81ab158d12ee5d781a717a512d625a8339066a2fba25acc1306762f420c2c1850ebd12be5c58ba7035a2de223ac4af08ea0d541a984b50b5e1e8c38587b10ea21edc1ae810b06e62d3225ac35506a61bd43b187690e820cdc1ae810b169912be3af85af0f2111ee57d847b160112b64d88d8c890f121c3e485b10f09121e2d785ab0efd11ee1c18b04841705a41054337866e1dba222c44f02d211bc6dc87690d161c5435780e503ee1d0219bc3730ebd08261c58af6809b05a4026416d86e60f720a6c5b10ba502be1978444809f082404980ae809b34a43af816d029a01341fd804f06aa0d4c19b87630ed21dbc1cd835d07fe0dcc52e86730c52151c32b85a309f20f72027c329065a0cbc3b1875f0ede1d54395839b018609a2026cd290099011e0278046809b05b40a6835506a61dbc3b4875f06e630641ae876306ae013219bc451089e1dfc104876282db059c0b642d797562fec0d08bca85570cb4159855704af095c0f8414d9a520fbc3af40df8556060a009c0131a521dda00ec0151865004e06f874906660cdc243847b003a004c00680191332013425686e3060e02c43cb8d87188a044c07282bb05ae13dc5a58335029912b606f874906660994026414d801a007400c80130f2e0cdc243847b029a028c27b82d71689037e06f84ad0f7a1eac29a8457095e0ba419b801d0026003400c87b507fe27ec20783390cda19a42e386b306ae099c12a879702ee136416b80a303f912be3718333133112b606f8c5f077a0934199847b003a004c006835300321eac4cc86e31a62029439081870f2e04e43c6835d055205e45c644ab89da359a254c4eb1acd127e64a840c81ff11941878d671ada03fa249c30d09da1632245c30d1a49120e0bc822f16f508261fd8461041103fe27680fe86830d044f38af086af0d5c1a9846307f602941e443cf89b20f3a23ac01d001a0462222c50b043d0cfe1878156866f0cfc6948777020e11ec24583530f6a1e343d583ff066e0ad420383bd08761ef43cd845706ba11143a485450a6a300c20583390cd21acc2e944458f561e3421d879b06ba0ef43de848708f60d4c13680e5085a0b5c27b87cb0f86) (ReplayFast.packedGroup 6 0x121c2ba89a10f8d0dc6288855f06960d4462f83bd06e2041c14b840d098a19922e6c48f0a22157c23e834b069e1eb43c98c5f077a0dc40418297098a19242d1c527077513161a8834d069e19bc31684c5083d130624785110982157e226844f0f251306247851108fa157c33284c106960d441de8107081a15860b487668abf144423e8351069a0d3c337862d083e15842af81690ec1158662f84c08abf157c1de84c08abf020c0838297098a0dc41f584110f5913161a5834d0989144623e834b06a20d341a787bb0f521e6462f83bd06e2115414b8107081a1994337862d083e131652e815900b6269a23ec34b06a20d3c2b984c5188a361c072844b010618b43248d0f09ae05a438f847d0f31135e1a5834f0e2611f43b044c586aa34a424f448f88c6123c63180a5188a317c26287bb06ab1ea41aa8746898b127c260c1690ef9127e0b4849e891f12a424784c102ce1b92260cb9b02ce1b741aa86d0893f1d9c1aa873e891f1eec3d4835517361d1a244c1650ee90ebe22b83ae86ab15cc1a58351069e115c29a8354890f0d2c1a8834f089a127a242c6e50b561b9a23ec4db07750d26157834888230d2c1a8834f082111d65d08958888b073430342e186a20d3417044258aea0e42208c455076a157c206439186a20d341c844079912107a1e3c51f0a7605ba1d7c34b06a207dc29a8c9885c30b8466d43a38c2e19921bcc5ad05bd0dae1bc836a87230b84338841e87171994205438582b20f921b7c34d069e0fb41ef435799a20ed21aacd0b0cf907be2088425082902ce0f780b2835f305c58281af1791091e0e782c9048e07ec629803b002d0d4e1a98c25070a30ba1a9c391071630821a4c24106dd0cfe0e7891485c30d3c1a88628853b1f9c0b388d684e309c43204297821a008a028c05100550a461e189ce85072bac0d78bba84fb00fc49f426b84723442119c2d118ad08b61978c5a8017002c38241ad80160e8a0d3c00b0539013e005804e8047002c011402d801600b20d0c00b091d05d600582e082e7002c1a4408f8016023a074c00b01d105c6005848682df002c135413580160a42097c00b08e90466005844481db002c203402780160d5a00fc00b06a9006e0058352802f002c00f401182f20fbc0ce400b803634a40058011077a0ebc3784011826e0462005c119026e04bc00d86d702ea1734013868d026a002c00b82a90e8a16bc3a6400b8022002c08c806d00361224242847d02e205cc2758d6d07f6333c28f82c7079614440768218826b0044005811902e205bc09784bb00da006c36b81750b9a009c69485790912121423e84d7052e182c00b846109d635b41fd868f199e147c1638561078e10e465b4017968205bc5bd800b002e0ef437480b7028a2c4a097c01b023204d41de8700804f08bc013411980361b5c69481750c6e04640b78171025e1a7436d801b1a521fb46b3856d0a321304262846d06721dca097c01b0dae009c117801b0dae34a40ba816f0c6e1cf40bc812f035206ac0d685a30ade2b32097c17102de2b0c0e081c50b4615bc5bb40279a521c44013871d045616bc38684d70e45006e69481a7003608bc115802704fa1be439b401b82de04bc0d381a1003609f4394822d0da6089438881730dc5006e3a9817102de12ec01382250e52135c3c08565003626343b541a1825e069c0b881750342009c1128729195605c40b781310349068614b833e825f069c119865504fa04bc15a8752825f0684013856502e205bc38d8179175a2de414181ab16b604bc5684655834e08bc19d802684fb135c19f4233834e05cc0b7827d046608bc115870d0d9e13dc349427d834e05cc394822d0da605bc11286e30e21069e39381a7067e0a5c00dc0110036049a0d3c16f04fa1c9c0b9833f09ae0a5c399872b0caa1a8c27b81a70e521d4c3398710834f05a438c81a70ce61d5a399c17102de12ec126873284fb1c9c0b8856f0aca0a6c13e87530eb616c43ab473385761cae39e874b0b621d12393c1a10ade1a32390c32118791be62d88738852f0cb414b416b82f2099a08cc1190eca1be40b587a68e370aec39e46ed860e02c2374c6ed02f21ba231bc2bb0b990a5e2ab8296834b18dc5e18b99034a2bca38cc1690e6d0cfe19f87b88ca7114469181f6867f0cfc3c085ab0ef513060b8816f0982168c32947158b5e202a14cc55304920a62385c4590216103a215c45b073610aa1bcc00506f11c160a0835705991bd649d83ca808f011c0ce44f58a0e3202247c2af091d0e3607289f8820b0e3408244af802a30e2071c2af01c5076616981d8877f0054625407b877e01ea127c2f7049d128618c84f4891f0cac2504041939e0102170c2af091d0b0e1908c3e82bf059c0af42b385660b0a0ecc2e103b11236124853085b7073c16d429782ea05c414b42d7848e048c6554027895e1b5c37a84af004e0bfc1858654804f1c04382817302de07e405180271a1e1ccc39c847d091a1c9c2a2853505ad1c160b9816f03f21c0405186a28e0334a432a46d7861a1b5a2dcc0a70b711bd62578d290dea08ac11686d28deb34a40b9816f0dc713dc32a4027864e009a27bc30b09ed12be6948711034f05a438e41198016006c08c41a182e212bc0d08bbb034e2fda0d0c1a103722f222d1c17102de13040d081b715a9046608c85a28dbf))))) (q (q (q (ReplayFast.packedGroup 6 0xabc120878687e70fcc067460b89b209522fdc36f120d124e4ac82d312d110d612b848b092610b427984350a761684283801a8bbb142c6408592856727d441642ab8566155c64082ab097e024425844958af60cbc28281cf060a02bc6a380c50016009c24a843c8b9b0b641658272869315041a442e38a2a359a027c17505c6013a2d5c5ab10d616c444145ab8b5e16ac43443438c9e0d0a2dfc56d0b62212a27bc32b193d064e0c9821c83f304fc18581cf014605d427b81f91a42053a2d1c0c5018e005a2bec35d1aad008600a80208adb20b42d5882e809f0abc027434f89b60d3a2b4c319031626f22b0c0c30e410c0663582d31a1e0c0405184f7137e28622afc3210aea26ba1b2c4e906c9152625f84b08a8b0c0c2a080cf0b7630dc15c83f385a21e1a01fc3f3007d0c961538324885715cc215453187d634b219fc5bb067d069e19581a6809f0c14027449f87d60fbc473439191e216ac477435f920616ac48042f786c20d7c1c842e591b2357442d428385d615a213fc2f704721772111c22305bd061e111859c807f0fac3f7403b830e00fc01d827e8043073c01041ab85062f6c5e181ab15e50a0e14181c1142906fe0df8b8a8493127c2b84247838a06ac5e441b7838a06dc5d34021831e091c01082e4848f09240c88246841325040ff41af835e082457981b3178507e60ff84a503f114466ba825489af23e42d588fa898b22ec2d588b88983234c468835d119d129e290851f099605c2020c369094e0102229c39b07d60f7a226c453089a209a1d7ccd703f908261d781ae8297052c0828209183111ee18b832113ed0d4e1a9847a893f11dc2a2448f9a521f42244c3f519150d2e18f80c30695121e1f5839b1a911216190834a88eb11d42d8871488eb1fe42d587f688631fb4097856d0a1214820b9c17301210cfe18684ed067e124a08cc50b086236a421680910aaa15442088119129910d6279808e884b041c36f4411811e2812129c5f305d20c4c0e6825312d90fde2278924876b0d741da43bb9a520e961d28165069902a618580a8874b0d340b3890487230e441d243af838e22aa05cc57d18fd000e05c8002874b02e433f4391817216fa0f8c2ff03e10dc622b853504a90dbe2d585b112110d56602833517c50d4626d8d5d069f33f411f424782e2091a1a6c8051a5205a43f9434b8a020fac68b432983160a9c1158bae864b18642fe83110456062c2fd424b861a024c1b489cf094e163205cc0b902c6092a173c571099a123400d42e18aae1f2c21b82e1196a320428385030232253400d42e184921a6a15ec579101e033c1848541085e10b427284df086a023c16885310b42141c08c42578a0610c2125cd290eea058405c40ab8a921b7a04dc09b0156005a0abc08306ad0536281808e8173092c0a681570172095c22885ab0b0215d41a8834f02d2059c31686d50d12144423786ab08c60fac36c425784ae10ec22885ab0aea0d441a781690c5a1ab415e82e706160c042c4871309b61d8215ec5ab08a20d3c1a885750c5a1a24237864902d210ec0a780830146135c1f58793075e343c3a142578aea041c69482570ac102e615e814d02ae092c17081070aea0d2c1a8834f02ce121c36e87ad0ece318c62f855f0f26020c05c42e18aea0d2c1a8834f077a1df43558a190896118c041879d017318b432480b8857b05a40abc1570f650ade08d89e884af0d441a78457192a0d2c1a88457081905361258157029a095c4d0876c84af05a43d9414d82ae092c12b87c7029a1e8415b86e702ce1f0215bc7c108a215cc1a58351069e0adc3c1867b0cfa193c33482bd1432041c20687ae857b1f04228834b069e020c05183bb09b61c9215bc1690f8105360ab824b04ae1f1c3d7814d0a6a2e6c3a7414d8f5e1f04228834b06a2102c33486b3029a34a43c1425784ae12a43ca4257874a0d2c1a8834f1ace1fb426c83710a661e94205866b0c9e0ecc1f587b284970d3469486f282af055c1aa86f3056e092c3848575084a0b8415e811b0242151c377832504ad092e0ab83550de60ca415b8cf50dde04841c8857304961c1a1aac157069b05a438142b782ae1c0c22686fa82af123c1a682b706aa1b841b8879902ae185c05f836e82af11941a5834f0c9219941fb81570b450fde1a58351020e10343d44355891e0d340b382b70db20fac1de81070dba260c20842b7898a13041aa82b707ee059c36a86d90b620fac1a5834f08de36e434586cd0c960c2c6ca83b487ef0adc24486e082af020c045815706161c7a15bc355098a13041a5834f1432020c1fb86e10f320adc1f683b4856f1ea41a583510c9a19a420585330a6a0adc3a343f786aa286404184c509820d2c1a781670db20fac1da864b13421a2c242846e86ab1314260857306960d441a7810706aa144423a8083093e17343c983f706ad173624f8573090d127e3d4879907da10421aac11306aa044c24f4475820e13142b9851108ea1e6424387928a23044c37086dd0da20ebc4d0848488eb0c04089810709820d2c1a881670f521d1c20685350cd21acc0bd82550e3e136423a44c58dca059c3dd44c188a2116c3cc447d8246049401143718abe1ea422a8798869b123c1a58351069a11f428884c10b9a0dc43ce84c51432020c305841f0ce2192c05c460b824235dc3ae44c5820e) (ReplayFast.packedGroup 6 0x4060b5846109d6100429984a9050e0fec12b857505e234a408088ff1056226448286ab08b20c8c0e68179044a0ffc0f2824f01060f341cc8ce504fd079613382b90c1d040615a83fb02020726154848282d7095c2cb82f11a520c0c0b588ff11ee235c11c81c91056245c10841c99a52235c0c9837d03c905ae1818d290092237400c8d29032605ac0e443039a52065418188ff11ee20ac3498d030bb6193c1da88ec8607065469480490031095e694830309520cc4047c46109d6100429d8d6d058e13c412b808f0e2e006a198c21312190c0e694830302320b8419888ff11ee226446b80c306fa20ac68185d50bc221bc482437d9ace0ef462f84d9020e020c6c943319a52012444f80191a5205aa181cd29121a01244944101820226d2171c0c50ff50ae62fe827e83cb22640f2889e852f20e41f48832850f118427583fb09e20f1c200428386e62f3a13fc3211b3d097e6598b9d01e9036e15c8303122615041f940ab914e062c472403b861e11946b8803a80eb01240b0848b089610d46988817106621241f4839b0cbe2112024c04900ea02ac0b081930232036c424881d0aea203c2258845107e20cc1ff839b06f63422055c1610092064c055881083271194187815318be04bc14b8509018e064a055c161049a01d4024891704be02ac0bc822f10420934422854b024218ec310861d0bd21b044378855017613e410e8cbb0e6a09de1ed8b7e84bf046444088e5054602ac109c161109102ae232830f02a6317c09780ab08620a5c28480ef0325007e12b80911b5210b400f40ab849a0c3c4d2848280eb012403a82b506120584408883f103a05e411782a916f633dc0848cfb16822f342048bd680eb1194187815318be0a5c03480c7031e0b8c07d404980ea012445388510aea02ac44681c9102e117404681e5110e033c26c88a31142052444e42119a06042c2ec861302f2097a0f2c88d10a2072440b88a70aea228c03388a083932144232830f02a6317c1328d67020e020c44384d91b4102ae0ca85c8809308440248161015505261ff852e815709dc06d80750156089c0a4881d057620fc41985bd06ba0a9c5e6414998be020c6b384d9161e14042f885fd0ad1036e4108265115902ae44088cd04ca212404680cf09b224bc48d8b0f0bf218c41da404d873636b2024c21100ea02ac0268579027e1194187815318be359c3f680db009227ba055c2e904220c4c03a8227039a02ac22e808d039215d40a4824f0c6a0a0c0f282390316084a0f2c08d02f207942fc85c51a06237a0e4c08d039a089c17483130b02239415182870b661b2c35081c904fe24ba0e4c08d039a15dc0c5817903ca17d42fc85ef0c2617140e482611a06124429b4287839a089c17482830c6a098e2f984b28427073411383130bfe186c1098599050d05ae174824d08ca0c3c0a98c5f0fda041c0418533122e098c0b542ed84c61b7a055c0ab049a15e419882c1027e1194187815318be359c3f6810d01b614b2160c575039a089c174882104720a8c69d40ab85d221244728465061e054c62f8107010602ac131c1cd044e18542fb852703d108460b0821084a70e6c2ba845d02160ffc6d686290baa199432b899107c20eb42064149844e0bb42eb82530291084603a821104c509de408826510b1098e0ca8309103908461088811032b1194187815318be11f414b8d6709be139409782b50329084610888490cfe0ce4126822702f20ad45bd82b519ee04245ce898519e204f416482c706fa0d04419421188ca0c3c0a98c5f052e11f4041810705d2359c3f684d90a662c3c2fa861302d6139426f82a1025e065609a819480eb0b8403a885105d61724446846504ca0c3c0a987ed18be22844bd8887020e14cc041823904c6185432783b5113901d6170807510ba01342328265061e054c3f68859020e14cc367407580ea0b8413b82c10da2058410844b382f20792108c821054608e40e6822705d6165c2c085b30d920e6c0618cc30316084430686010c0a15dc30e85e90ca20a1c437854d09fe12cc1f242c188ca09941878d6702a61fb462f84d9020e14cc0418917161e17c42fa85e10c2619cc45680c310de231a03ac2e100ea0b042e4c161102d0b06428846504ca0c3c6b381530fda05544bd888709b2041c2998083045e0b0203ac2e100ea1724368c2bd0d9b058440e45c985c209dc03a85c902c2004c4108227039a0a8c11c8c910c66290c312407598be0ef41328d670fda020c08384d90a66245c366807510b11b36366885d0d9f1b7c061860f0bc221bc43e46cd844e0b02359c1cf07191aae083810b069222da348c3170d21094611c82a304a10c9619282a7045618cc64846a3824218ea34dc069002d04560878115002d1a4e433808d10551a3e4c88d410e151a3605f8c3a8cf7136c2564417882e0f92297c39b0cf6193c2974529839a089c29444458a02030c222467f839a089c2b043b588aa0e6c1f483b480eb2c3c03a82828413132c0b8820887ab142c048855507a905b61cd83e902d919f6061886e80cf340c1ff80668ce70bac0b545618a02158232ac11b053119362f5842a8843163c2104367859607541b346378c6e0dda292c0c30a4919061f4865e8c6f143425ec4bd197608722a4c4cd003509e664082790a92038a210c67108410c261848541019e)) (q (ReplayFast.packedGroup 6 0xc221d0c53503ee325c20a4017814a25f421d810d07f6118c1e483a1002e01a407e430980a202940408308879f20dc1b0831f039a08942b088bb079e0d3c23743cf844a1a242fe83e1195e1cb445442c180a2093e05882cb087604344be80a50b461a9400b806901e903de352869b01ed01460b181ed02d20b04412880d00a236fc4164051849e05a440680811036014408c82e11026207c0e682f11b1e08940c58a2306a1093e0b4882f02d20c8c160882500a202ec1f5839b0cb613e40b482c1104a0fac406808110360144040824f02f22e2c0ce80f101de06dc588851903c22ea21a8c239054a34ea160c169075a05a404082e5103509de1fd850b012215441f9405180a207b20a0c6170cde0d441ef405182d201440b18813104e0b044e8844d028234fa028c2c102d211340b18051104d095e28582570756126420841418d120e6c06189bb1b5a126a028c16313a202040d2801300a200ac0a0846f105a1a2434582110d76192c4178d8d09f208741ae817904be32ec1da8d5709b2078413b8730842302bc165821086a3056420f42c181020b041a7c3ef00550c260bc81e685cb20341fd825313fd0b061fd82b3834a280400941a582d2058c40d41a1856a26ac1958149002d036e430896d112502de1898317103102060b480810896311442080db0899003e004800f18e602da087cb9b1b0e236c4ef8113057611c404cc04b0dfd020615d81a50132361c622842d0226043c183808102d2059c15981a11b0e020c1e783510fdd0ace15d80991b0e31142168113021e0c1c040816902ce1f540d0c1e5013a02546d4898f034222f20d2c0991b0e31142168113021e0c1c040830902d2059c3fb81e5013a025415d8da90f3e263c0d0c00d00d2069204cc10f01020c240b4816303da004c4168829013201e413c881f031604840a083fb075a2f1c6bf8b6c813307b4197850b088e02640a0c9d100a236e2087cd970103020469483cf061205a408781a103ca050443188f31202234c16088fc828302041848d29021e06840f28d8701060f3c0b482b3069e0504172830308de0fac4684141828223d21a7c85b06062192159c8d90606241a0d0cd8701060f3c0b481670fee1fbc3ea8141869e133a087c3cf02d2243c4358dbf11f50206694816902c620bc040845900f102060b481631a5207b441382bb105e0c2415983fb005a050408788290606207c19581490342048c16b80e904ea04f41df8522805b020423e80c7005a353c00b42b382d2058c4e882b30d6e1974244802a86130af4132854502d2058c417882709360c0c184881e86070484181449b82d2058c4144493920e048446c447182260c1c09f8241065611c42ca41e5855a0792108c50b042228121d5c50b0a3d0e7e1978d6307a90d7e1d5851a80af015c43841279b0e2e6c4ef88db024d06ce5db8ae903662fd20eac1d9073d069e1af85b1034d02661fd83f28103075406283a1013202021c8c3910b6216bc48e443f8b7e16bc2b641a78b5e24c20d0c1a70a8614f40d081d901da05bc1cf442f885e10fa238c831034106fe2b58274836f06fc0db8682837f2fdc0df8aea848f1914123898917ed06be24d8470834b06bc62181a489230484241c64d04cd11f607d80f900d200b223dc229195d11ce035869a82ef343c0bb445980560fbc11143f38a3e14840f5c4cb01d905de1b083f302d20e9447a831f0576058c414830704ca044c0728d87120e21940418573039a0be426d81eb02f614cc095823502ee08dc56541eb8d5a1ad431285f7046e13740f5443182ce11d2204c1670fdd0fce0b48163079e20a21f0c1cd044a35e2198c3fb06610f460e880f91a4e03f21e7c6ed078f2e6c0f6436180f205a46948884804b0d84012840c80f334a403c857308a205a40b1816710261f746c380e517362254041884d1126225c1ff84db1b7e11b42e341e584820c1c0898d87016711f40f2407982d2058c44d8265102500e601c807901650eb61f7882285cb1a2434586bb0d5e085c17288d086fb14cc37b4331814e13bc4eb85b88607152c10b8cff18990b062678c590d2d0ae61fd80a709de1bd42dc40d992fa10ec058810d05921bac06c428784720c644b683d084ff0fec05280f884cf0c7c68e42578a16148210dc1d90435094e1fd89b6849f35f4678851a83cf06746be84e082d7048442b886e8293048c4ae40cf85ea14d422b80cf07fe356a092c2f50ae61abc0f3410187320d6c1e740d9802e031443b40cf8a6a11ca004c009000a049a03ac87310fd001e00380d8809301240498049061a01d4687849280eb01242dd8049067e34c40678075113222dc41588f711fe2414061816a80eb012419f8d3100ea0062013c1250246009a067c049086a033c694890c819f0124049833300920cfc21a80751251012608085cb019e21d40808d0f0092219a067c1011a1e099400c810104ca093c68782530aea203c22580cf09b20234024890511fe052447642539056012441c424f82020af44948d0f00922432108c01f098608720f2c8bf02790406694810103ca12a400941e59a520404433804910e904066948101116e079425486cc83cb34a445b8049118505ae280825282030bc469482570aea05ac23084a909d60a1c2008533020211ec48b81e511ae226411c81cd0cc507960b082c1102d) (q (ReplayFast.packedGroup 6 0x5a406d833104ee000c236810d04ee0fec13c82b2821b058c4098071103d03de11c831f0ae604844b685e304cd036e0b48003107611b44e88163105a209c4118573010e160c127401f83ae0f52001c003003e268403d401f8006007c03d402585d2317c1de8083020e0bb200fc0030952359c232848b09b21fb4299801f04ca317c04182e102d2127c07b80db004a22ba07bc9d911262244043889481b7127c07b80db004a217a06dc2f101b503de24f88d100e3030c03840db81b617e46db40db8c6208fa058c53509b6144203cc5730a6a32b2001c1691a52000c03c83fb173630d412984c50b5605e40ce83ef072101e66948003072201e4126815680f3000c6948391138e135c00f81a707fe0d7403c825d01460c2c07a814f0176041c20683a302f901e669480030722069c26283e10b55000e00183fb08c602944d0801f12fa2e6c0a380b108760b2416382cb021a03dc05d80db02d201e208ec5550e2d036e15a8c810aae17b203cc07907de2244467830d115d01e60f3807110b605e44544071824221bc2f2802b0b820dcc1408268800705a44d0801f08da000c6c381e500f2020c015802586e6030c1a580250c92088c090886f1912134a001c02b08da26844e3801f000609740a380a3061610b407a814f0f9602ec083834b07fe0094332840f081a0d7447c85351161000e23689c70b2e000c03882b5065a32043e5855709ea13e4281843705ce14cc06d88f310c605b4638817a81b715cc1b9808710c2224c0e682f9063e030c1f186570cb216dc2e082370aba134a043c3ff02820d741c5407180e22254061834a80e315cc1b980250cca01c4458815b10a501c61ff85730a6a102c260835d063608e409080db0ce2134a012c3730cde0504269812111a1000e1b9846d113623e43bc85b5120221a4061839b02820d7436483ff00e2191c3248665072e047408f83b5004a021c001401f8326056418780910a16084400f84b70a4203bc62f415982d20562127c39b1b5a19242be4159832636a42168c450d660c9c13b89c7093e056445c88b110a622bc459857302b70e6c1ae84db1a09056624f802b06e6358c04885470a160cbc127834b1202234c05d815b02b215cc17a8239043e108c0e5862f0cf1093e1b989c71ac636a421680910a8e0ffc20e86710cf2109c311824f0a6a103c0838695073d093e46c849304720c6c1528288832705a40c9824f064e0e442628b9b02af069c26b839b138e0fbc1ff835d06b2243c45d857302ae361a127c24f07e9101621d810d00590fd60c9832707221acc2d581a707c3135c1cd89c707fe0d64487857309b618ac1b8435987fe0e6c2ba86290cae19c41ff816d06e60d5e2cc841c8683103c015866b06ba1102180c2df032a1b1a05bc163016d088e46983b511a105f6229817d0a6102de0b48017016e0c2c05880a304ba03f407a80bb07ce051c225842d1a621acc072802b0602088c3e583410696194c64588b107c222d21a5c8f311a623f41cd8268868323e446c839b04d2241a111c3410696194c1b0822311750d2e4818895090a23ca1a0c90f1136121447c41958c720652186c18b053d0656174822b1a8502de00b80b7086a17746948331005627440b4882d032a209a14fc239054a05aa0cac3f50ca6122440d8689028205da02fc341066a017a05bc0b71a52005c1988169105e204c1a58824816f00ac69480b7002e092c0ca89d1061a0fd43298169104d091e65d8246832b005c1258d2913a2069405b8017049620ec0ca8d29053e05a4411429f8aea0a7c26c8c4f010605a4413839b07ea322c1ae83590d161e2c2028356853f05a441383f519160d7414f430d82d220b2125c4ef0b72094c0538c4e832b34a40c3c169105d02de694801709da0c342c6853b049613cc04980430b760cfc0ca81d30036132c291851b07ce13e420880b7082a0c840c34415905e210c41a835d04562f8a05bc813103202dc0c3441180862054111883c82d70c6c0b5402588aa00921fbc32b1b5509ae22b826a84a70ae412941e581ca07921d0c361110d05de1268176832b0c344b4405190160c0c3f540179a5206540b4805110d2005c430808110a600ac1fa865310c501460ca8169002e218402883bd18be218c083808307410fae0b387f08793059c3fb4195879236fc0ca8169120e24041e4802b07ea322c1f0c68902830fd41ff839b06e605020cac05118be065404183bd020e0f240b4816707421fc20cac051077a317c0418107079205a41f081950742234a1f0c051077a317c041810701020f240b48d670326136401583591166364c44a43cf847e366413343c982d2005c1e4840884c30bc40bc8260879305a400b83c911f2020445888f3093e194a1e4c051077a041c00b8169032a234400b816911e6276447a83ff02d2005c0288121060623ec08c88930fda099c29986fd0bc50e860158359889e0fd41ae83590d1611ba1acc64b084e15fa1a7c45107ed01ee1de810d18be11942bc813f1ace04bc234807b09020d62184c789081d0b060b481670fa9005e00b816902ce0b0404087f102ce1f8418487f684c30a941304309869e194a160c4a900a1005e0288da502d220dc21d810701020b04429886910c6005c1ad83a0858301446d2816901620b2c21d810d12fa029404082c107f603dc05d83cf069e) (ReplayFast.packedGroup 6 0x202047c2f50ae608e4162886e81030ad427a8377165901ee00180c307fe0e6c241858f0242195c3f48339056a155c6408b2f09f2106c1f2407183ee065435c40259a52009201fc003007d009600180170fea226405e831f00e2243401288670452073403d88d7056a023c47f83ff0a6a0a3447b84630d52055408382c9058e020422b8535084e04942c781010825023e00b8003010622643fa8071121a00944338229039a0bd413180c08103178c2ff87d702b900960018071121a226461a88ff004a23da03cc45707fe01e41d480ce80f70c7c17a8573024208e42a5886f1876178c2f385e50b6e180c30e820d094101c60018899063e02f417a857300e2219c11481cd00f616dc11b823911ae0ad4196899280f7000c18f85e30bfe21bc10a872d11ad01c600188ff00060c2c44c83ff08ae30d447b849111ae155c65a81530736041c03c402588ae081a00bc02502ca005a012c0030fbe000c00b802500df05944034025802e05940018017049a00944048575095600ec3ec806f0fd204842a582a3050d01be00187d9056a0722012c00309561f643f6853305c200943f440179a52005a028c2311ac900fe0bc885c802f000c00b84a91215005e00b80510fee00fc44d405180060ef40838c5f010611942ba877111ee1fd444c88ff064602f41ff84550fda359c07f848b0a661364037886705e208a40e68ce103d208f411d85f10bea17842fe862d0cd2057423d839d0826047c27e82f6807f23e42e98900802f000c00b803f134235bc49c403f8006242c25480179a52000c4858d6709b212ac62f8083000623dc3fa889911fe219c1f6839b08aa0bc411481cd0515000e0b481631a52000c05b8051002e057c3e7401782ce000c00b80b707d630d41dd80710ff20c0c3f3803f000602dc00b83bb0fe20ffc61a87ef061611442b9810f08de1f84344868b0226361c31686af0b2a020c299878b074e1612028c1671a52014400180b70f9d014603d8081011e01c40018801077635dc028408180f6000c05b87f680f7000c03d401b81da006c266851c80f712ac00b4071800601c408d808100f612540718d870fa101ee08d807100f6000c0bb80b70fa2044c136842d0f9609940408c3506c2059c0b487ef07920fac14e813387fe124208dc003016e01ec038816902ce1f82087c0030ca501ee03d8071000602dc3e8407b82d2023c03883a50006005c61a89d9007e0fac1ff865308de0f2403d868a81c7073c197850b1221023e00180b680e3000c69a80168007059c0478d29000611d4038826503d901c6694807100061f842d787e4811f059c0018d29021e0e9404782bd0bba04cc1ff80e300e20d840b4811b0792120c3f7410f811e0af46948071000605a40f682c10236361c1e487ef021e020c26d836102ee038c1e741339a52000c40085b10fe1046e6948003078d038e694811b0242038c0ac408f9a5201c400181690fc101ee3f684270a660c22038c167011e04cc0388d2900f6317c04183bd1ace13643f684a9020e14cc236846b000605a43f783a507fe0d02099cd2900e2000c218408f800634a40f64087856a04d4149407b80061fc42d7880280e334a40b4808700060464170808f074a00fc03d816700e21f9a058c3771a3212041244087849a000c04380b11ac632043e58557056a13d42818437085a07b41738c3512fa055c015837506ee15ac16087d302f22dfc5c1838316f902c6043816900060eec12681ed053a0f242318c3502ae0a941608179005602c40488d1902420dcc5aa8133171d02c600182c105ea050403d40878006021c05881ec810f000c1dd8c810f96155c15a84f51242140c21b82e70a6600ac0b48409010e0faa0acc0030fd616c43f340b180060eec0588169053902c600180b10bba0cbc6d4842d06ce0f520abccb319ee0542058c00300f6062c061829e80f705a40b387dc800734a4001401f85e202c2001c01f0006055c03d849a82af0dbc2fd85af126d007e0ab832f003e0f9c08c82771b5210b42ee81690006241c47a886509b6000c47588f5120e0d3c24d8c4511fa056c1ae80d706e1055e0ab800302ee05620adc8b50b6223220acc00302d222d20abc0030936000c0ab8d671a620b8462f83bd09b2020c083816910ca23546c9889682af000c0ab84f519021f2c2ab82b509f2140c21b842d08720b9c0a3853302b605a444b890710ca23d4061815882b702941fd899d08750566243817a82af000c0ac833102d2055a0acc16902b1055e0ab88d482b311b4235800311aa08e40ab80a30616053c083802b112e23d447e8907063e0d742b982f50a6a07bc332866b0c4a193c0e58d151aad055e44b890710ca0bd40a0c22502f207342b9831904720a946c185830441043611b855d04cd036e107828e800734a4001404381da010a049c18b02d5007e6b1801f04ad001e0bf800704bd010e28f85230023140c2a4400382c6043400880030b96010c04985af104a050441340938006036c0c3401182d204340ab846109d6100404983fb000613c40c08159089a00441ff853308da0694085870b0cca19b42ef899101060f2c1e68cd50732272c31640119166218c00888e882b3206c1d682e482af058c001844d01b62094413882f02830d64411410d81b6000c0b1843e81b7036c08c82e1000611b40b4810c81b7)))) (q (q (ReplayFast.packedGroup 6 0x237a0c3c00311410616001892c8303000c497417d800621f20bbc003108905b6001892282d7000c4824169800624ca0b3c0031269058e00188f682b7000c42c41598006230a0abc0031189055600188c682a7000c45b41418006232a099c003119904be00187d8824f000c42e4125800621fa08fc00310e9046e00188668233000c43d410f80062042085c00310550406001884881ff000c41c40ed80062072071c003107d036e0018806819f000c44f40cd8006205a065c003114503060018898817f000c48c40bd8006243205cc003125102de00189388163000c45340ad80062202047c0031215022e0b781d9043d019e1638ba0804b07740ef81e11619001e00180990092242c45b882b120a226418f8007011e219c0e68067004a235a033c00310ce0124485857311fe019c04588f6811f000c48280030092242c45b82b911fe01e447b4007800602644158905000e000c024890b08be023a03cc3ff0a6a042c03c868e811f000c4868899057223dc1cd864111d9001e0018099121a226418f8049121622dc41582f3120a219c0e6800711ae08e4090854b0abe023c18e861b01b5001e04c8003121a0ad400188990a02030c43381cd063e01440038225163e2e1c65782c3056218142a385e9056e0a6a04dc00310ba152c43e40998006012404d80030d9a000c0438161108a20fc00183ff0a6a115c2b9809910720e6c6d6858f0d5a195c0bd88110bba0a5c4198525102d0266001831505de15cc13b83fb0572205c40880c3044e07340478821056a155c19684f50e5e010c32a826681170fec13b82b50aae0cb427a8043053212c44b240878006012404d80030426022c04c8161000616b44228839107e09440fb88210d5a0ad435d82df102e092c12980868117000c024808b01370584423408b8006084c2d6809902c2000c22d8573108a022c41f409980061b32045c39b1315017e02f802a810f000c0e4881080f70524016407788b615cc1cd82df0d7e1b0c36286290b8617a413385010186105a03ac00310b221fc0fb887a80e3000c03a406f8006216443f82fd10f50146001886702f222da01dc017077500e600187be802f005c01d8d85007200ec6c38b9b13be236c15d801708e2044c04c403980720594001803b007204fc00b82bb0226153c6c3863f188a10cc03780ad00a211c404088f7053a24341ff8121017e10ac2f589e880df073c19784030a0a01da01cc0030076044c056801700a20aec23887f50ffa1fa4177845b024201bc40485ad007214cc11a8237054e252a037c5dd002d01962d6821680a3014401d824d00f50146132803a8097154c246403b8006005c01d8327116e01c401dc017064e00ec0b2804a8077000c025803b00a216b403280170fd220242ee80910fb2151c090863b0c36184413085350ffd0196025803b002e01442d681650006358c404405180960594001801700a20b6c025831500761f64154822f05fa1ffa028c04b0076059400187fd0006116c2b9839b13161ffa025c00300760144001806511ae1fd40258867017e21bc2f1861104c1019600180170fea358c486808700ca1ab430b866f017e000c47f83ff11da0dcc1ab83f080cb000c3fa80bf0096219c01d806f11ee05e415a858111fe0dc426c808b11da01941b9897d013602a61bb84b90161026e56483f91641022e00187f5017e05fc5ce8cfb019623b4032863c810f000c00b803b0fea012c433806f11ee118c6b1890d06460ad419580870d5a178435d859b0a8e26ac0a4809b017e25fc6794087800600ec0fb88fe80df000c26d83430d6a0dc447f404b80061fd401d80170616177416d890d11ee116c02588d7010e014400181210a9608e4191806f128a245c26c828909a20952043c4f90d1901be09082390a36136412a86ad0bc2186443785d1051d012e001803b0096014629a88fe8097000c185813f002e073c19580b90076082416d88f70736116c2b980a911fe36b402586ad0c1607ea025cd3707fa148a01dc003007601bc01d804b00a2059400187e90242152c3f6863b0a66186c1de86110849014600b832b0fda359c097853f09be14240c884cb0ab2021c119850d098d00ee001890b0fea00ec46b80b710ce359c25484d911ee022c1de810700a102de001890b067e005a01dc0031216005c15a833f007604bc0c884cb0ab20a6c09882008097000c00b804b00de000c00b811902ca2022025c0031216046448640178006005c3ef800302ca34a444c40179a52005a01cc4490b0d005e00b8039016e012c5cd80bd02ca000c14e88f7026623fa025c003002e00e405b80bd0576044c3f480c11b0e2e6c09388db009604f2060c003024230d43fe87ff07fe120a05ec26500f500e66bb8017016e0c1c0898595069214cc03d8039017a05940018017016e0c1c08985950a660d2403d8039017a31142258b9b121a081c47b40bd80061fd440487ff05de16b422b81850b0d00e61838113056a090435e813f0a56361c5cd803880f7000c037807a816f000c03888b68103000c47f407b8006242c13288b680e3000c0b287e2804b030c0474017804a05940018071004a005c3ff87df101216b423f40718006009418a801705ea15cc3ff87df00e20334061807b0ffa30d43ec81cd044e023c3f482b5065a155c397815d0672155c15a8b2f0836) (q (ReplayFast.packedGroup 6 0xa46788cfb173a33bc0d985350101042e0d385ad032904066148c310d0a2c1a073c0e717bd03fe01480ff04b22b7c3428bce81ff2fa43428ae881db2ab459386851651039e572868517c9038e2908ce7020903362b781be816b030c294824e814f2cc455886851665023613680c1044a046a03bc1a503d901ce6b18279000e1f42007c049002d000e03980e7001e043c03b849504f2000a03bc073000634a4073804903ce003c08781010296013c066833101fe01dc0bb40739a52042c04c80e6800707740bb80a7020234a408580e7011a003c08782170a96048433386c10d861b14066861d0b8617a443780bb054e01cc0c4821d049613e400140a79a52042c073804903ce0bbc046800f021e05dc04c8121092a03340618324811b039c02481e7001e043c694814b0bba03340bb8121005a03fc24183ff01c500b610580a70169000e07f839b0c86000c1ee400f9a521f4400781dd03b603b41568d2904aa07dc0a5810b02be08bc102808d005a0b5c0bb8cbb02a1023669481db01da07dc12a814b03ce03fc6ae86b50c9e000c04642059a52076c07681f704aa052c0f383e707f603fc6ae86b50c9e02320afc1db01da34a412a81f7029604040af810a83ef003c0ee81f71ac603320fbc205001e07740ed827901d9076e694810b02ca093469480990215057e33f80cc81cf34a40b2810a801f09ec01c815f002e34a408580990566076c15d822101c609bc15981770242057c00b827b03b634a408580e70ce219e435785eb10de02ec15c833b06722d7c09881f701ea0fec00742b99a52042c1758d5d0b1203fc26c83fb0086132c29140e787fe039a159c17702421604694814b0202152c10b86c10b823134071415f9a52057a046c45b0736023426d8d570426038a08bc1630092023c08d84db022e042c2b9845d02d60acc1f385c707fe0202159c0910a161594290425b97c62fac3428aea8433030c1584215963a2c6c3428aaa841708542dc811d07f6098c49d41518c862faa073c643083d03763218c06811326e41638c6e80db14540e7821880ab02f42a581a6805303745c180e716fa01540ce8029050e2dfc1058ac480ab039c5be82b307860f140fe8b0b078203745c1805516fe286c562813b026e32e45bd8b3502a22e2413a808904b603b202accbb01ba1a740738b7d056600dc02a83fb00d9039e06e8b8301ce0af456242b381ba2e0c1598ac505722df415ec5cf0d4e2dfa15cc2b303362b12159c0dd1706286c0738b7f06d62df206ec0dd158a0acc3588b7d0ade2dec5c5834706720ade0b1821301010ace15989fd16fe0fec32183ba8567037456289fd16fe06741d8869f16f902265bd8b35171209d412d815b01120fec00b40dd856606744fe8b7f0d0a2df43408b0b01ba005c1fd85a6856727f41448b7e835f15ac0d742b187fe0484321840710dd024e11c8092854b2a9c0de8aa8853f012419981e5046d0a760b080e2852f06042d68080811b023426d83b885270b4c49e8066851f2d3c0a28b1880570e5c015428d872a00aa145c3e900550a261c4802a850f0e4c015424599b2091211fc2cf047d0a16190844485070cbc1ea4021865600820b2c165002d0a063e5803884df115c22f80e2834b06941d0426d845e08ac0fd42658b9a10f212ac04904a906de0158353167206da045c5430a7a022a11dc23b199d09562c0803904ca36443e84233979a084e1ae802a802f123c00b834c84130ffc671420187fe0e6c2104105820a00aa0fbc0fb0fa105ee2b9839b0c5605ea0d2c1650402061c0fb86ad034a093418a83330ae6094c17e822f019607ec1ff83310c5a0e6c06741a588ae061a08bc21302c5036e17782f9023500e601c80bf9a52095201fc03f03b100e61338d29011e036c0d28039022e0a9c15d823701ca04940b48637017e08bc1414117811e08dc5cd81e9034a08241538b9b02260aec119898f022e2ef201cc267007205a210cc067043109a60e6822706a100e613381a5028208e4694808f00720c44090826d04d207b433e85e50c3a082414242698122151c134863a84db048405b854b12a209a63108677189a0612133cd29009200ee01d87d084c7111c021426185de15cc113899684bf12f429c417f82b635740ac403582fe32cc01a80fc804b009443641b98372097c5c281c31749097e0de81b517e106e65ea8c1503722e5212ac0d30076057a129c3a105520302128c25101820c8405e4251862e0c4c05842238aea15cc05b407180e2046a0a5c22303cd0416128814b020a0e1a128c14b04a20e3c1c08afe84a32be41c48c1a849f05840874249885a051a122c9cf075d04be0928049025d08fe16e801504dd01e60b580790101007e22b801e847b030c1d040b38482361c08980e5060e02ca11dc49d0946148a11bc08f02c2079a11ac2ef188d08ce0248231817e0d740c24229854e075a111c10b0b5a0402110c5510a7a111c1228571058e06ba10ac0a709de369a001c003052d02ae00180aa8093000c024421380061a4a108c003122d083e0018972841b000c3134209800616a2103c00311c1080600187de83f7000c42841ed800622920f4c003124d079e001884683c3000c49541df800622320eec0031041076600188ac83af000c46e41a78006235a0d2c00311c5065600188e48327000c48f418b8006) (ReplayFast.packedGroup 6 0x34a41fd85dd02560074016851707f62ce40178d29197603bc04f809703e631bc01082d5095e015a029c015005e073c0fe80e101de02bc637851700650056020802f039e34a41fd80f101e602bc00a801d989e01e200ac0f3059a00b401780f100b60fec00a81cf00d604ec0298041000634a41f384d909d207d469b801d09ee00e422182fb00ba0df42c5405d803200e422180030d6a193c6ab8161056d016e4b0808880831acc017c02f04ba34a4001805b009208dc016802f141211dc1fd806b06da014c38786870c1203cc030800305f6110c09d807307ce146c2b884d90a6604dc2c586ad0d6a1aec3278041028a01741478b4903862d0a02ec2b706f200fa020cd5f003100be1fd802d1a52018465d804907ce00bc387805900ba03d404180a3000601cc15a813d020e08dc00c805b088613ec08085db0bb20a5c3278669042604341db402f805e34a41fd802d00ce0104003402f809234a41fd802d00c2019c0398223000632ec1f382370032117c1cd82b500be00bc04080d302d602ec1044067814603d406a807d0719018665d81970332363c1b1800508ee03d41b680a30006016c001816106c6363c6bf81a701860854090816a805f017c06080c301da029c0e281c3155d00b60178d0f005e0bfc01680f305260d12017c02f00ce001c01680f3027601841b2830500da07fc271813502620a6a036c1d3026a080a030c02f07f60064033802d01e604ec1b2806b06da0692017c25d005b0fec033802f005a000c694805b82c20302016cd29018201240f680a3061603940a783a104a6041c0048245005a061c05880610b5a0ad413581de805f00240248d29005e023c1fd81630736116c1f380bd0cbe05aa017c11d0456019c1fd80a306160e34072814f01ea0b6416981d1005e0914068805b02721a641948061052a09f42b580ff03b1019e03380f101e601b2033c11700ce00ca08bc50b0459019e28c851718b608740778066806734a409586b307f600cc34c82bb00f100ce6948049011e058c3598117054200cc03c817502d602040d380550242080208bccbb1a521acc03c8d290576010408b412d848e06da095c6b3023b058400140878d66013c0434101836e146428b810116721a040fe410184b6040411580d280870aec02081ab0086018203cc0030092021c0b1808f00f2054a08bc2b7029504362c181ee81bf0adc021c03f0b5a010a069c0bd0a020302065c2df0265024609985ad02a5010e11881e8807f060410980b88077084c0c284db023100c6079814e805b033c1098186803f049411381ec801334a401d80d30b0200b400883fb0196007c08685bd0306010c004803f00ae00c400f810d0306010c00883fb0b7a034c2c0802d0196002402b803f01e6361c0c4822880af05ac0d382b70c8604845b4403f81a61604016801107f6032c00f810d0b7a060c01f816b056e190c5fe403f8012034c2c0802d00220fec065801f021a16f401f80570a160cbc1718da9012210dc2b289c908e6017a065c377172227f41af4009803e04340c1804300220fec2de802d026204b45ba8009006200fc02b80910aca017a02bc64302fa0784065816d044e08ca004c009003e04340c1801107f615ec040816b034e067c08b82b10a160cbc171850f00ae04fc18380bb01160992018c3350672096a008c01f005a00c408682210a3e148c2838010806300c400f80df008707940394031821a007c0168d97044203dc01882d11182010c4e781468087010c28383f28063007c6cb810d01ee047413189cf028e361c6228031085a04ac2c885a50a8605320a3c02d022e09b400c829d04260a2c5ef4117805a045c0cf410d8576007a07bc28309aa095a00fc147134200b4069801f010205ac0a9811b08ae0ffc29a817b02c609dc02840a9815200fe607833b02bd007e07b8147005a034c4d080db0b02007c19682b50aae358c64080a909f200fc1368176807f0c542b9817d0196073411380c30e5e0434130401f9342036c2b9801f007e05f4103815504d2032a01fc03f07fe115c0ab82b103b2049c0eb853502f5055e22b823d018614d40fd817b019d00fe1fd89b704fe09b401480bb056200fa00fc4570ae609dc0488547003e055c0be401f82ca081c0aa82a3003d059622b857302ad007e103815502da08e40bc801e82af0ffc321841d0ce219e431486230736056435181d681ef051c01680d31342036c2b981e10232055c18a8165031608e409080f7030e142c19782770122064c2a3839b0516190c31d861b0c3e16dc2e181cb0ace0f7a07bc1e101ee034a0b2c1e101a6160415a8d630152061c321822702bd051e04c802d1a52001c13b8116805b051c69481650bba00b400382bb003209140d2c189033f069c040816b043203020c4c29d042606341aa414782ca0c2c051814704ba053c21680fd01ea04e40c485910b42019c2a8855502e1062628b819f0d3105963e581f1085a051c03940d381a605940d28039066601cc124828082cb034c01c816509563644039416582ca0622069c03901a6059413381b399ea023a069c0d3034b01240c4c0390556023a069c04902d2034c0978039045e358c13c82b5015205de321815f979e0ce45f54151845e049a0a5caed17fa286c5ff406f855205e4037410f815a05e4099405182360304112815300a2))) (q (ReplayFast.packedGroup 6 0x6c2b5804b053206b42174003817e005c00980010756003401582b5005a005427c8637003200740118643004a0a2c05c811f0b5a363411781610d7e2f3c00186af055207940bf4025817e005c00981b1180d008e177816702da05f42d6867a803b013c0fc8098803302fc00b801302d600943218a7117ca008c60381a91789005605f80170026147c000c001017e005c00980f71a520032000c015017e005c67a816b056a00740c7819106561364000801306fe190c011828b0032058a011cbe5180e06d40e081c3033a2bf41df8c2c802b0ad400e80bf002e33d46b1802b001e00542d68cbb02ce021c0388643045e057a00ac0bf002e0ad400a832b00260066074807a802b047405f801719ea358c01582ef09b20ad401786ad002a1aec18a802d003a063c0078223002607940188d7d139e00640c0804d02cd006619580bf002e16746a684f90a8e0b8c0a481a108e6008c0888044802b1aec05f801719ea358c01582b5005a00740c7832b09b2004c05c84ad01d613e400c854705c607940188149034235f4239802302220054022402d817e005c22d845f005900be05f801712f2032422d802d88ae000c06c8192803b0ad400e85590a120fda00ec32b005e0074266851304350076195802f005a0072017c55312c900b60b784a50975007605f801700261482006c02b003a00b42d68033017e005c00981610006003409d84b50516101405c400d817e005c019801d02c2000c359802d001e004c07d80fd018e031404e800d19660082006c2bb001a2302016c033017e005c009801d005a0cd40b08003017e005c35982a1042223045cd8d87048608a42de8637012a0a2c23980e6805b00cc015801d041e00b41038195017e005c00980370c6600bc35d80bb1b1a03ec12f83d707b604ec603403785de02fc00b8161067a000c3598150805f065405f80170c6618e42f086bb02ba03ac0b08419000610ac20281d6805b02fc00b801305de058400186b3005e02ec01b833d080a00b201bc037045e05f201bc86f0bd21b14032822f015900be05f801705de004c0b080030d6603ec07c825f04fe04ec016833d045e00bc0be828b01b900b631986350d761abc01680eb00ca026c6ae816c806700740158033021616b405880c3015608ac15384e7057602440498166806702fc00b8013003a00cc018811c806700cc05f8017002600dc09d8363007212ec01dcceb13aa11e201cc13b19da19d201bc033017e005c0098bef15d60a1c1448bf713fa2faa019c08d017e005c00980310006058400e402f817e005c35980a5023d00760d3816b02420154015802f0006117c05e80bf001e088c04083ff0c860ac4211801d07b20dea00dc4cd099607ac0b781d5003500c6359838d01460f42017c1a7005605ac02a808102d6048405f80170562080405d827f02c500b60568d5d017100ae01580bf001e023c01c80bf053e005a015c0bf001e023c01c802b06720ad40b48643015100ae01c80bf001e005c04781410056000c05b8013060201dc359812f056a00d40e4402b817e003c0b0808e804b0a2c0b1401f826e033200ac03700290076191859f0d821b0c2e085c3083a108c2148384802b00f407e40139a5200742b983fb002a0f9c009811b005a058a009c009003a004c2d68d290ae601241fd801507ce01c405c845b09b6059c05c839b007e34140c0401d809200e40d980150092049401c801d03da073418f80c307f607a41cd83e7003e0a14303872d016d004e694800900920fec00a8013003a0944019802f004a09b401580ad03f60c0405a81e502b500ae22d84db1aba08d435682a902c21aec00181e501960e82012c45b01b602f408d80d30cf5004e1fd801507ce00e400980250235004e1f3801507f600e4009803b024d004e004820d07f6005401c80db054e004c117833d0c6a1abc6ae80b90d2205b2009c3e707f6005401c80090092088c08f8119008201d415d8013060e044c0158b75006204f2020c39b08b61ab46d6817c804b058c15b845b004900ee0c581d708ae084c0124033816e0494047867f03d900be05c80cf023e19fc0b140259aba136c06b401d99ea002402483fb003a037c00e83e707f6012400a800919ea0ad431b802b004a14642d3802f045e023c0b580330c863072017cbdd031a190c0b54025803a0f9c1fd8049002a002467a82b50c6e00ac111802f045e06341488053004900761f383fb009200540048cf5056a18dc0158223003a00ec017822f0081014e0cd8b3919b206e401481bb03c60a92020cbe3033604b201dc5190b4e309c0208be2803b014c1f383fb009200540048cf5056a18dc015832b06b60adc11782a900ae14645fc825b007600740ac405787ce0fec0248015001233d415a863700560adc1178beb0b9e2fda029c3e707f6012400a800919ea0ad431b802b004a014c15b822f17b500961488b3919b20092029c2b5180900ae111811f02320494038817d08b6084c1cd86431b5a191c356802b051a01d403184c9038e16f40a54041845e023c019c22f09b6058a017c3e70236058c047802d856e020422d84db07360ecc3248dad02d50086038822f005205e40488140803b132c28b801501e233b410f808b092d00560178015003a146427484e3006605cc2c9401d802a00bc00e82bf006500760298041005e) (q (ReplayFast.packedGroup 4 0x90415d800f0662156c1b480050026038c286805900860062002c0031a52000405f801700260014003400b800634a400080bf002e004c003c031000d001669480bf002e004c00280110019001600180bf002e0abc00082790026003c059806908d20cc4233800b000a28243438481094d002e034800b04820c140138129024608fc139847301f201fc081400580060abc120855b00da02fc00b8069060a0a6c2ac855302e207fc04b81150ac609ca001c0031a5200040048033055e02fc00b8013002a001400d803b0d31006e1578241035e15941638336800b0424042801b020a310c002870e8037050c6754015800634a4000800900660abc04680bf002e004c0148015037a06ec00e808500362b9c0238be7141212fc1e98bf28037000400e80bf002e004c00d805901f500766948001011a00a400a81a30376000c0048033055e12ec569801b9a520004001800900660abc2658a090ad609d40948270802b000c6948001001200cc15780bf002e004c0468bd1002a198456f808505122f3a00ac0031a5200040048033055e02fc00b8013011a2f44035823b179a028400f8bd2800700246948001011a02fc00b8013001e00ac1288051006a00840148077021e01bc33f815a800334a400180bf002e004c00083ab001a148c15a832b0026) (ReplayFast.packedGroup 0 0xa02fc00b801301f602fc00b8003001634a400080090066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21628 : (runProg 6 (evenMask 217) (s21628,get4 s21628 0) p21628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h76 h79 h80 h88 h103 h108 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s21628 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4887 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R Z6402 u88 88),Z1146,Z1146⟩,⟨(R (R Z2133 u106 106) u107 107),Z7692,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3539⟩,⟨⟨Z244,(R Z5502 u112 112),Z244,Z244⟩,⟨Z1370,Z6590,Z1370,Z1370⟩,(R u113 Z2512 113),Z3738⟩,⟨⟨(R u65 Z440 65),(R Z5736 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1529 93),(R Z6855 u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u39 Z2807 39),(R Z4170 u112 112)⟩,⟨⟨(R Z931 u84 84),(R Z6054 u88 88),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,(R Z7504 u88 88),Z1819,Z1819⟩,Z3158,Z4550⟩⟩,⟨⟨⟨Z35,(R Z5133 u112 112),Z35,Z35⟩,⟨(R Z1199 u88 88),Z6444,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7740 u128 128),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3578⟩,⟨⟨Z286,(R (R Z5567 u106 106) u112 112),Z286,Z286⟩,⟨Z1413,Z6678,Z1413,Z1413⟩,(R u113 Z2553 113),Z3843⟩,⟨⟨(R u15 Z531 15),(R Z5800 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1568 29),Z7086,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z4352 u112 112)⟩,⟨⟨(R u20 Z990 20),Z6126,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 Z1906 109),Z7543,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3258 u128 128),Z4619⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5176 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R (R Z6490 u88 88) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2323 109),Z3639⟩,⟨⟨(R u39 Z310 39),(R (R Z5612 u100 100) u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1474 29),Z6761,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2615 113),Z3883⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5958,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z7227 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u124 Z2985 124),Z4428⟩,⟨⟨(R u20 Z1006 20),(R Z6186 u88 88),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1961,Z7582,Z1961,Z1961⟩,Z3333,(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5455,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,Z6538,Z1329,Z1329⟩,(R u109 Z2363 109),Z3691⟩,⟨⟨Z366,(R (R Z5693 u107 107) u112 112),Z366,Z366⟩,⟨(R u93 Z1497 93),(R Z6819 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2763 120),(R Z4031 u112 112)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5998,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1730,(R Z7341 u88 88),Z1730,Z1730⟩,(R u124 Z3080 124),Z4519⟩,⟨⟨Z1111,Z6260,Z1111,Z1111⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z7646 u88 88),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,Z3460,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4897 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,Z6410,Z1155,Z1155⟩,⟨Z2156,Z7699,Z2156,Z2156⟩,Z3547⟩,⟨⟨Z261,Z5521,Z261,Z261⟩,⟨Z1383,Z6606,Z1383,Z1383⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨Z466,(R Z5742 u107 107),Z466,Z466⟩,⟨(R u93 Z1533 93),Z6921,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u120 Z2820 120),Z4187⟩,⟨⟨Z936,Z6066,Z936,Z936⟩,⟨Z1825,(R Z7509 u88 88),Z1825,Z1825⟩,Z3182,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5142 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1204,(R Z6456 u88 88),Z1204,Z1204⟩,⟨(R u45 Z2306 45),(R Z7765 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3593⟩,⟨⟨Z290,Z5587,Z290,Z290⟩,⟨(R u20 Z1424 20),Z6725,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2557 113),Z3866⟩,⟨⟨(R u76 Z593 76),(R Z5810 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1583 93),(R Z7109 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2921 113),Z4378⟩,⟨⟨(R u20 Z994 20),Z6132,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1934,(R Z7560 u128 128),Z1934,Z1934⟩,Z3263,(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5186 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z6498,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2328 109),Z3671⟩,⟨⟨(R Z347 u79 79),(R Z5641 u107 107),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1485 93),Z6797,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2628,Z3887⟩,⟨⟨(R Z696 u13 13),Z5968,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z7238,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z3011,(R Z4452 u112 112)⟩,⟨⟨(R u20 Z1011 20),Z6202,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1972,(R Z7622 u128 128),Z1972,Z1972⟩,Z3351,Z4732⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5462,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1343,Z6550,Z1343,Z1343⟩,(R (R (R (R Z2433 u79 79) u103 103) u107 107) u112 112),Z3710⟩,⟨⟨(R u16 Z370 16),(R (R Z5710 u100 100) u106 106),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1501 29),(R Z6826 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u120 Z2773 120),Z4130⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z6010,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1759 u100 100) u106 106),Z7353,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u124 (R u108 Z3088 108) 124),(R Z4528 u106 106)⟩,⟨⟨Z1119,Z6278,Z1119,Z1119⟩,⟨(R u39 Z2031 39),(R Z7657 u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3465,(R Z4844 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5097 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,Z6418,Z1169,Z1169⟩,⟨(R Z2160 u44 44),Z7706,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3564⟩,⟨⟨Z270,(R Z5532 u100 100),Z270,Z270⟩,⟨Z1394,Z6618,Z1394,Z1394⟩,(R u49 Z2524 49),Z3765⟩,⟨⟨(R u76 Z496 76),(R (R Z5756 u100 100) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1554 29),(R Z6958 u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2839 u103 103),Z4326⟩,⟨⟨Z980,Z6086,Z980,Z980⟩,⟨Z1834,Z7514,Z1834,Z1834⟩,(R Z3207 u128 128),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5148 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1213 20),(R Z6464 u88 88),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2315 109),(R Z7793 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩,⟨⟨Z295,Z5599,Z295,Z295⟩,⟨(R u76 Z1445 76),Z6742,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u49 Z2587 49),Z3875⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5852 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1604 u79 79),Z7131,(R Z1604 u79 79),(R Z1604 u79 79)⟩,Z2942,Z4388⟩,⟨⟨(R u20 Z998 20),Z6146,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1943,(R Z7568 u88 88),Z1943,Z1943⟩,Z3280,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5426 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1310,Z6510,Z1310,Z1310⟩,(R u45 Z2332 45),Z3677⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5654,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1489 93),(R Z6805 u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2708 113),Z3999⟩,⟨⟨(R Z719 u80 80),(R Z5982 u88 88),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7259,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 Z3026 124),Z4468⟩,⟨⟨(R u93 Z1076 93),Z6218,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,(R Z7635 u88 88),Z1976,Z1976⟩,Z3373,(R Z4763 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5474 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,Z6570,Z1355,Z1355⟩,(R u49 Z2492 49),Z3718⟩,⟨⟨Z386,(R Z5716 u100 100),Z386,Z386⟩,⟨(R u29 Z1505 29),Z6833,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2777,Z4146⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6020,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u106 106),(R Z7489 u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R u124 Z3100 124) u128 128),(R Z4533 u112 112)⟩,⟨⟨Z1131,Z6358,Z1131,Z1131⟩,⟨(R u39 Z2037 39),(R Z7673 u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3527,(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z6430,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2205,Z7733,Z2205,Z2205⟩,Z3572⟩,⟨⟨Z277,(R Z5537 u112 112),Z277,Z277⟩,⟨Z1409,Z6660,Z1409,Z1409⟩,(R u113 Z2549 113),Z3816⟩,⟨⟨(R Z510 u106 106),(R (R Z5781 u100 100) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1564 29),Z6995,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u120 Z2878 120),Z4334⟩,⟨⟨(R Z984 u84 84),Z6118,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1871,(R Z7521 u128 128),Z1871,Z1871⟩,Z3216,(R Z4603 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5160 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R Z6478 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2319 109),Z3619⟩,⟨⟨Z299,Z5606,Z299,Z299⟩,⟨(R u124 Z1452 124),Z6753,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2604 113),Z3879⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5868 u112 112),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u16 Z1625 16),Z7207,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R Z2970 u60 60),Z4414⟩,⟨⟨(R u20 Z1002 20),Z6156,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1948,(R Z7576 u88 88),Z1948,Z1948⟩,Z3318,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5438 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,Z6520,Z1322,Z1322⟩,(R u45 Z2336 45),Z3683⟩,⟨⟨(R u16 Z361 16),Z5661,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1493 93),Z6810,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2734,Z4015⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5990,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7317,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z3034 124),(R Z4496 u112 112)⟩,⟨⟨Z1091,(R Z6246 u88 88),Z1091,Z1091⟩,⟨(R u39 Z1993 39),(R Z7641 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3454,(R Z4808 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5480,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,Z6582,Z1359,Z1359⟩,(R u113 Z2507 113),Z3724⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5723,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1509 29),Z6842,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2787,(R Z4162 u106 106)⟩,⟨⟨(R u20 Z894 20),Z6030,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z7500 u128 128),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u109 (R u93 Z3141 93) 109),Z4545⟩,⟨⟨(R Z1142 u88 88),Z6378,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2056 u56 56),(R (R Z7681 u88 88) u128 128),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3533,Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4888 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R Z6404 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2145,Z7694,Z2145,Z2145⟩,Z3540⟩,⟨⟨Z247,Z5508,Z247,Z247⟩,⟨Z1380,Z6592,Z1380,Z1380⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨(R u65 Z447 65),(R Z5737 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1530 93),Z6857,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u120 Z2815 120),(R Z4171 u112 112)⟩,⟨⟨(R Z932 u84 84),Z6058,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,(R Z7506 u88 88),Z1821,Z1821⟩,Z3169,Z4551⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5138 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,(R Z6447 u128 128),Z1200,Z1200⟩,⟨(R (R Z2214 u44 44) u47 47),Z7742,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3579⟩,⟨⟨Z287,(R (R Z5572 u107 107) u112 112),Z287,Z287⟩,⟨Z1414,Z6682,Z1414,Z1414⟩,(R u113 Z2554 113),Z3850⟩,⟨⟨(R u76 Z541 76),(R (R Z5802 u107 107) u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z7087,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128),Z4366⟩,⟨⟨(R u20 Z991 20),Z6128,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1920 u103 103),Z7544,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3259 u128 128),Z4620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5177 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R (R Z6491 u88 88) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2324 109),Z3641⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z5620 u112 112),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 Z1477 29),Z6793,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2616 113),Z3884⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5960,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7228 u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u124 Z2987 124),Z4435⟩,⟨⟨(R u20 Z1007 20),Z6194,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1962,(R Z7587 u128 128),Z1962,Z1962⟩,Z3335,(R Z4708 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5457 u106 106),Z141,Z141⟩,⟨Z1330,Z6540,Z1330,Z1330⟩,(R u109 Z2364 109),Z3696⟩,⟨⟨(R u16 Z367 16),(R Z5700 u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1498 93),(R Z6820 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u120 Z2764 120),(R Z4032 u112 112)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z6000,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨Z1734,Z7343,Z1734,Z1734⟩,(R u124 (R u108 Z3081 108) 124),Z4520⟩,⟨⟨Z1114,Z6262,Z1114,Z1114⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z7651 u88 88) u128 128),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,Z3462,(R Z4833 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4903,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,Z6412,Z1158,Z1158⟩,⟨(R Z2157 u44 44),Z7702,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3551⟩,⟨⟨Z263,(R Z5526 u107 107),Z263,Z263⟩,⟨Z1384,Z6608,Z1384,Z1384⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨Z478,(R Z5745 u112 112),Z478,Z478⟩,⟨(R u93 Z1534 93),(R Z6947 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u120 Z2822 120),Z4188⟩,⟨⟨(R u20 Z941 20),Z6070,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1828,(R (R Z7511 u88 88) u128 128),Z1828,Z1828⟩,Z3183,(R (R Z4570 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5143 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1206 20),(R Z6458 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z7766,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3594⟩,⟨⟨Z291,Z5589,Z291,Z291⟩,⟨Z1440,Z6732,Z1440,Z1440⟩,(R u113 Z2558 113),Z3868⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1590 93),(R Z7113 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2927 113),Z4380⟩,⟨⟨(R u20 Z995 20),Z6134,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1936,(R Z7565 u128 128),Z1936,Z1936⟩,Z3267,(R (R Z4656 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5192,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,Z6500,Z1304,Z1304⟩,Z2329,Z3672⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z5645 u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1486 93),Z6798,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u124 (R u120 Z2659 120) 124),Z3888⟩,⟨⟨Z714,Z5974,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7243,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3018,Z4462⟩,⟨⟨Z1042,Z6203,Z1042,Z1042⟩,⟨Z1973,(R Z7631 u128 128),Z1973,Z1973⟩,Z3352,Z4753⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5463,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1347,Z6554,Z1347,Z1347⟩,(R u16 Z2451 16),Z3712⟩,⟨⟨Z372,(R (R Z5711 u100 100) u107 107),Z372,Z372⟩,⟨(R u29 Z1502 29),(R (R Z6828 u88 88) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u120 Z2774 120),Z4132⟩,⟨⟨(R u16 Z793 16),Z6012,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7359,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u124 (R u108 Z3092 108) 124),(R Z4530 u107 107)⟩,⟨⟨Z1120,Z6280,Z1120,Z1120⟩,⟨(R u39 Z2032 39),(R (R Z7659 u88 88) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3467,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1170,Z6420,Z1170,Z1170⟩,⟨Z2161,(R Z7711 u128 128),Z2161,Z2161⟩,Z3566⟩,⟨⟨Z273,Z5533,Z273,Z273⟩,⟨Z1395,Z6622,Z1395,Z1395⟩,(R u49 Z2525 49),Z3773⟩,⟨⟨(R u76 Z497 76),(R Z5760 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1555 29),(R Z6971 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2867 120),Z4327⟩,⟨⟨Z981,Z6090,Z981,Z981⟩,⟨Z1837,Z7516,Z1837,Z1837⟩,(R Z3208 u128 128),(R Z4595 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5152 u100 100) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1218 20),(R Z6470 u88 88),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 Z2316 109),Z3614⟩,⟨⟨Z296,(R Z5601 u106 106),Z296,Z296⟩,⟨(R u124 Z1446 124),Z6743,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2589 49),Z3876⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5855 u107 107) u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1606,Z7139,Z1606,Z1606⟩,Z2946,(R Z4394 u106 106)⟩,⟨⟨(R u20 Z999 20),Z6148,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1945,(R Z7570 u88 88),Z1945,Z1945⟩,(R (R Z3285 u56 56) u60 60),(R (R Z4675 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,Z6512,Z1315,Z1315⟩,(R u45 Z2333 45),Z3679⟩,⟨⟨Z353,(R Z5656 u106 106),Z353,Z353⟩,⟨(R u93 Z1490 93),(R Z6806 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2713 113),Z4006⟩,⟨⟨(R Z720 u80 80),(R Z5984 u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7291 u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z3029 124),Z4470⟩,⟨⟨(R u93 Z1077 93),Z6222,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1983 39),(R Z7637 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3375,Z4799⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5475 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1356,Z6572,Z1356,Z1356⟩,(R u49 Z2494 49),Z3719⟩,⟨⟨Z392,(R Z5718 u106 106),Z392,Z392⟩,⟨(R u29 Z1506 29),(R Z6838 u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2778,Z4147⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6022,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1770 39),Z7490,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4534 u112 112)⟩,⟨⟨Z1138,Z6362,Z1138,Z1138⟩,⟨(R u39 Z2039 39),(R Z7674 u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3528,(R Z4853 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),Z6434,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,Z7735,Z2209,Z2209⟩,Z3574⟩,⟨⟨Z282,Z5540,Z282,Z282⟩,⟨Z1410,Z6662,Z1410,Z1410⟩,(R u113 Z2550 113),Z3817⟩,⟨⟨Z512,(R (R Z5782 u100 100) u112 112),Z512,Z512⟩,⟨(R u29 (R u15 Z1565 15) 29),Z7058,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128),Z4336⟩,⟨⟨(R Z985 u84 84),Z6120,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7523,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z3234 u47 47),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5163,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1260 29),(R Z6480 u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2320 109),Z3620⟩,⟨⟨Z300,Z5607,Z300,Z300⟩,⟨(R u124 (R u76 Z1455 76) 124),Z6754,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u113 Z2605 113),Z3880⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5919,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u16 Z1626 16),Z7212,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u124 Z2973 124),Z4422⟩,⟨⟨(R u20 Z1003 20),(R Z6167 u128 128),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1949,(R (R Z7577 u88 88) u128 128),Z1949,Z1949⟩,Z3319,(R Z4703 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5443,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,Z6534,Z1323,Z1323⟩,(R u45 Z2337 45),Z3684⟩,⟨⟨(R u16 Z362 16),(R (R Z5667 u100 100) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1494 93),Z6812,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2754,Z4016⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z5992,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨Z1712,(R Z7319 u128 128),Z1712,Z1712⟩,Z3038,Z4506⟩,⟨⟨Z1095,Z6250,Z1095,Z1095⟩,⟨(R u39 Z1996 39),(R (R Z7642 u88 88) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3455,Z4814⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5489 u106 106) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z6584,Z1360,Z1360⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5724,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1510 29),(R Z6847 u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u39 Z2801 39),(R Z4163 u106 106)⟩,⟨⟨Z926,Z6034,Z926,Z926⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7501 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u109 (R u93 Z3147 93) 109),Z4546⟩,⟨⟨(R Z1143 u88 88),Z6382,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2072 120),(R (R Z7686 u88 88) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3534,(R (R Z4863 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4889 u107 107) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z6406,Z1148,Z1148⟩,⟨Z2146,(R Z7696 u128 128),Z2146,Z2146⟩,Z3542⟩,⟨⟨Z255,Z5510,Z255,Z255⟩,⟨Z1381,Z6596,Z1381,Z1381⟩,(R u113 Z2514 113),Z3741⟩,⟨⟨Z455,(R (R Z5738 u107 107) u112 112),Z455,Z455⟩,⟨(R u93 Z1531 93),(R Z6873 u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u120 Z2817 120),(R Z4172 u112 112)⟩,⟨⟨(R Z933 u84 84),Z6062,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,(R Z7507 u88 88),Z1822,Z1822⟩,Z3179,Z4552⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5139,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1202 20),(R Z6450 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2298 45),(R Z7758 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3589⟩,⟨⟨Z288,(R Z5579 u112 112),Z288,Z288⟩,⟨(R u20 Z1415 20),Z6690,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2555 113),Z3854⟩,⟨⟨(R u76 Z546 76),(R Z5805 u107 107),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1580 93),(R Z7107 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2893,Z4367⟩,⟨⟨(R u20 Z992 20),Z6130,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1924,Z7552,Z1924,Z1924⟩,(R Z3260 u128 128),(R (R Z4651 u106 106) u107 107)⟩⟩,⟨⟨⟨Z87,(R (R Z5178 u107 107) u112 112),Z87,Z87⟩,⟨(R u93 Z1287 93),Z6494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2325 109),Z3642⟩,⟨⟨Z329,(R (R Z5633 u106 106) u112 112),Z329,Z329⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6794 u88 88),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2617 113),Z3885⟩,⟨⟨(R u16 Z682 16),Z5962,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z7233 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R Z2997 u106 106),(R Z4450 u112 112)⟩,⟨⟨(R u20 Z1008 20),Z6196,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1963,Z7597,Z1963,Z1963⟩,Z3337,Z4730⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5458 u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1332,Z6546,Z1332,Z1332⟩,(R u109 Z2365 109),Z3707⟩,⟨⟨(R u16 Z368 16),(R Z5701 u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1499 93),(R Z6821 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u120 Z2771 120),Z4043⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z6006,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1735,Z7344,Z1735,Z1735⟩,(R u124 (R u108 Z3086 108) 124),(R Z4526 u106 106)⟩,⟨⟨Z1116,Z6272,Z1116,Z1116⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z7652 u88 88),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,Z3463,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5091,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1161,Z6414,Z1161,Z1161⟩,⟨(R Z2158 u44 44),Z7703,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3553⟩,⟨⟨Z267,(R Z5527 u112 112),Z267,Z267⟩,⟨Z1385,Z6610,Z1385,Z1385⟩,(R u113 Z2519 113),Z3762⟩,⟨⟨(R u76 Z486 76),(R Z5746 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1535 93),Z6948,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2828,Z4314⟩,⟨⟨Z962,Z6078,Z962,Z962⟩,⟨Z1830,Z7512,Z1830,Z1830⟩,(R Z3205 u128 128),(R (R Z4572 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1207 20),(R Z6460 u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2313 109),Z7770,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3595⟩,⟨⟨Z293,(R Z5593 u112 112),Z293,Z293⟩,⟨(R u76 Z1442 76),(R Z6736 u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,Z2575,Z3873⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5845 u106 106) u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1592 93),Z7119,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2928 113),(R Z4382 u100 100)⟩,⟨⟨(R u20 Z996 20),Z6136,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1937,(R Z7566 u128 128),Z1937,Z1937⟩,Z3268,(R Z4667 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5420,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z6502,Z1307,Z1307⟩,(R u45 Z2330 45),Z3674⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z5646 u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1487 93),Z6800,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u124 (R u120 Z2665 120) 124),Z3991⟩,⟨⟨Z715,Z5978,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7248,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3020 u60 60),Z4466⟩,⟨⟨(R u29 Z1044 29),Z6210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R Z7633 u88 88),Z1974,Z1974⟩,Z3353,Z4754⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5464 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1348,Z6564,Z1348,Z1348⟩,(R u16 Z2455 16),Z3715⟩,⟨⟨Z380,(R (R Z5712 u100 100) u112 112),Z380,Z380⟩,⟨(R u29 Z1503 29),Z6829,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u120 Z2775 120),Z4138⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u100 100),(R Z7376 u128 128),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u124 Z3093 124),(R Z4531 u107 107)⟩,⟨⟨Z1121,Z6350,Z1121,Z1121⟩,⟨(R u39 Z2034 39),(R Z7661 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3506,(R Z4849 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5106,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z6426,Z1172,Z1172⟩,⟨(R Z2162 u44 44),Z7718,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3568⟩,⟨⟨Z275,(R Z5535 u106 106),Z275,Z275⟩,⟨Z1407,Z6654,Z1407,Z1407⟩,(R u49 Z2528 49),Z3774⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6987,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u120 Z2869 120),Z4328⟩,⟨⟨Z982,Z6108,Z982,Z982⟩,⟨(R Z1839 u44 44),Z7517,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3209,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5156 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1225 u56 56),(R Z6472 u88 88),(R Z1225 u56 56),(R Z1225 u56 56)⟩,(R u109 Z2317 109),Z3615⟩,⟨⟨Z297,(R Z5602 u107 107),Z297,Z297⟩,⟨(R u124 (R u76 Z1449 76) 124),Z6745,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u113 Z2602 113),Z3877⟩,⟨⟨(R u76 Z605 76),(R (R Z5856 u107 107) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u16 Z1623 16),(R Z7203 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2965,(R Z4396 u106 106)⟩,⟨⟨(R u20 Z1000 20),Z6150,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1946,(R Z7572 u88 88),Z1946,Z1946⟩,(R (R Z3286 u56 56) u60 60),(R (R Z4676 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5434,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,Z6514,Z1316,Z1316⟩,(R u45 Z2334 45),Z3680⟩,⟨⟨(R u16 Z355 16),(R Z5657 u107 107),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1491 93),Z6807,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2714 113),Z4007⟩,⟨⟨(R Z721 u80 80),Z5986,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7311,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z3030 124),Z4472⟩,⟨⟨(R u93 Z1082 93),Z6238,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1984 39),(R Z7638 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3451,Z4802⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5476 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1357,Z6578,Z1357,Z1357⟩,(R u49 Z2505 49),Z3721⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5719 u107 107),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1507 29),Z6839,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2780,Z4148⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6024,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z7493,Z1789,Z1789⟩,(R u45 (R u29 Z3121 29) 45),(R Z4535 u112 112)⟩,⟨⟨Z1139,Z6366,Z1139,Z1139⟩,⟨Z2041,(R Z7675 u88 88),Z2041,Z2041⟩,Z3530,(R Z4854 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5122 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),Z6436,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2210 u44 44) u47 47),Z7736,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3575⟩,⟨⟨Z284,(R (R Z5546 u100 100) u112 112),Z284,Z284⟩,⟨Z1411,Z6668,Z1411,Z1411⟩,(R u113 Z2551 113),Z3830⟩,⟨⟨(R u15 Z525 15),(R Z5788 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1566 29),Z7059,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u120 (R Z2889 u88 88) 120),(R Z4350 u112 112)⟩,⟨⟨(R Z986 u84 84),(R Z6122 u88 88),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1879 45),Z7531,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z3235 u47 47),Z4615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5164,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1261 29),(R Z6482 u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨(R u15 Z308 15),(R Z5608 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6755,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u113 Z2613 113),Z3881⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5939,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1628,Z7217,Z1628,Z1628⟩,(R u124 Z2976 124),Z4426⟩,⟨⟨(R u20 Z1004 20),Z6178,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1950,Z7578,Z1950,Z1950⟩,Z3320,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5449 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z6535,Z1327,Z1327⟩,(R u45 Z2338 45),Z3686⟩,⟨⟨(R u16 Z364 16),(R Z5675 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1495 93),(R Z6817 u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2757 u56 56),(R Z4023 u106 106)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5994,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1723,(R Z7320 u88 88),Z1723,Z1723⟩,Z3043,Z4507⟩,⟨⟨Z1107,Z6256,Z1107,Z1107⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z7643 u88 88),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,Z3456,Z4815⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5494 u107 107) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,Z6586,Z1368,Z1368⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5732 u106 106) u107 107),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1527 93),Z6848,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2805,(R Z4164 u106 106)⟩,⟨⟨Z927,Z6046,Z927,Z927⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7502 u88 88),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u109 (R u93 Z3150 93) 109),Z4547⟩,⟨⟨(R Z1144 u88 88),Z6386,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z7688,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,Z3536,(R Z4871 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4896 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,Z6408,Z1154,Z1154⟩,⟨Z2154,Z7697,Z2154,Z2154⟩,Z3543⟩,⟨⟨Z257,(R Z5516 u112 112),Z257,Z257⟩,⟨Z1382,(R Z6600 u128 128),Z1382,Z1382⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨Z459,(R Z5741 u107 107),Z459,Z459⟩,⟨(R u93 Z1532 93),(R Z6880 u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u120 Z2818 120),Z4183⟩,⟨⟨Z934,Z6064,Z934,Z934⟩,⟨Z1824,(R Z7508 u88 88),Z1824,Z1824⟩,Z3181,(R Z4553 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5141 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R Z6454 u88 88),Z1203,Z1203⟩,⟨(R u45 Z2299 45),(R Z7762 u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3591⟩,⟨⟨Z289,(R Z5580 u112 112),Z289,Z289⟩,⟨(R u20 Z1418 20),Z6720,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z5809 u112 112),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u93 Z1581 93),(R Z7108 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2895 49),Z4370⟩,⟨⟨(R u20 Z993 20),Z6131,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1930,(R Z7556 u128 128),Z1930,Z1930⟩,(R Z3261 u128 128),(R (R Z4654 u106 106) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5185 u112 112),Z88,Z88⟩,⟨(R u93 Z1292 93),Z6496,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2326 109),Z3652⟩,⟨⟨Z332,(R (R Z5638 u107 107) u112 112),Z332,Z332⟩,⟨(R u93 Z1484 93),Z6795,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2626,Z3886⟩,⟨⟨Z688,Z5966,Z688,Z688⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z7235 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2999,(R Z4451 u112 112)⟩,⟨⟨(R u20 Z1009 20),Z6198,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1971,(R Z7611 u128 128),Z1971,Z1971⟩,Z3339,Z4731⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5459 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1333,Z6548,Z1333,Z1333⟩,(R (R Z2381 u106 106) u112 112),Z3708⟩,⟨⟨Z369,(R Z5708 u100 100),Z369,Z369⟩,⟨Z1500,(R Z6823 u88 88),Z1500,Z1500⟩,(R u120 Z2772 120),Z4047⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z6008,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1736,Z7345,Z1736,Z1736⟩,(R u124 Z3087 124),(R Z4527 u106 106)⟩,⟨⟨Z1117,Z6274,Z1117,Z1117⟩,⟨Z2030,(R Z7654 u88 88),Z2030,Z2030⟩,Z3464,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5093,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z6416,Z1167,Z1167⟩,⟨(R Z2159 u44 44),(R Z7704 u128 128),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3563⟩,⟨⟨Z269,Z5531,Z269,Z269⟩,⟨Z1386,Z6614,Z1386,Z1386⟩,(R u113 Z2521 113),Z3763⟩,⟨⟨(R u76 Z488 76),Z5752,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1536 93),Z6956,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2831,Z4316⟩,⟨⟨Z979,Z6082,Z979,Z979⟩,⟨Z1831,Z7513,Z1831,Z1831⟩,(R Z3206 u128 128),(R Z4582 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5147,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1212 20),(R Z6462 u88 88),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2314 109),(R Z7786 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3596⟩,⟨⟨Z294,(R Z5598 u100 100),Z294,Z294⟩,⟨(R u124 Z1443 124),Z6737,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2579 49),Z3874⟩,⟨⟨(R u76 Z599 76),(R (R Z5846 u106 106) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1594 93),Z7126,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2933 113),Z4386⟩,⟨⟨(R u20 Z997 20),Z6138,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1940,(R Z7567 u88 88),Z1940,Z1940⟩,Z3274,(R Z4671 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1309,Z6504,Z1309,Z1309⟩,(R u45 Z2331 45),Z3675⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z5653 u100 100),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1488 93),Z6803,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2682 49),Z3994⟩,⟨⟨(R Z718 u80 80),Z5980,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7251,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3023 u60 60),Z4467⟩,⟨⟨(R u93 Z1070 93),Z6214,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,(R Z7634 u88 88),Z1975,Z1975⟩,Z3359,Z4757⟩⟩,⟨⟨⟨Z194,(R (R Z5468 u100 100) u112 112),Z194,Z194⟩,⟨Z1354,(R Z6568 u128 128),Z1354,Z1354⟩,(R (R Z2456 u44 44) u47 47),Z3716⟩,⟨⟨Z383,(R Z5715 u100 100),Z383,Z383⟩,⟨(R u29 Z1504 29),Z6830,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u120 Z2776 120),Z4143⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6016,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7397 u128 128),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u124 (R u108 Z3098 108) 124),(R Z4532 u107 107)⟩,⟨⟨Z1127,(R Z6354 u88 88),Z1127,Z1127⟩,⟨(R u39 Z2035 39),(R (R Z7666 u88 88) u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3510,Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5110 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z6428,Z1193,Z1193⟩,⟨Z2204,(R Z7722 u128 128),Z2204,Z2204⟩,Z3570⟩,⟨⟨Z276,(R Z5536 u107 107),Z276,Z276⟩,⟨Z1408,Z6658,Z1408,Z1408⟩,(R u49 Z2530 49),Z3810⟩,⟨⟨Z502,(R (R (R Z5774 u100 100) u107 107) u112 112),Z502,Z502⟩,⟨(R u29 Z1557 29),Z6992,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 Z2872 120),Z4333⟩,⟨⟨(R Z983 u84 84),Z6114,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1840 u44 44),Z7519,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z3211,(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5158 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,(R Z6474 u88 88),Z1254,Z1254⟩,(R u109 Z2318 109),Z3617⟩,⟨⟨Z298,(R Z5603 u112 112),Z298,Z298⟩,⟨(R u76 Z1451 76),Z6750,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2603 113),Z3878⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5862 u107 107),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1624,Z7205,Z1624,Z1624⟩,(R Z2967 u60 60),(R Z4402 u112 112)⟩,⟨⟨(R u20 Z1001 20),Z6154,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1947,(R Z7575 u88 88),Z1947,Z1947⟩,Z3317,(R Z4692 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5436 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z6518,Z1321,Z1321⟩,(R u45 Z2335 45),Z3682⟩,⟨⟨Z356,(R Z5658 u112 112),Z356,Z356⟩,⟨(R u93 Z1492 93),Z6808,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2731,Z4008⟩,⟨⟨Z722,Z5988,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7312,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z3032 124),(R Z4494 u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6242,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1987 39),(R Z7640 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3452,Z4804⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5479,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,Z6580,Z1358,Z1358⟩,(R u113 Z2506 113),Z3722⟩,⟨⟨(R Z401 u80 80),(R Z5720 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1508 29),Z6840,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2785,Z4156⟩,⟨⟨Z883,(R Z6028 u128 128),Z883,Z883⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z7495,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,(R u45 (R u29 Z3124 29) 45),(R Z4536 u112 112)⟩,⟨⟨Z1140,Z6368,Z1140,Z1140⟩,⟨Z2045,(R (R Z7677 u88 88) u128 128),Z2045,Z2045⟩,Z3531,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5127,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),Z6438,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2211 u44 44) u47 47),Z7738,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3577⟩,⟨⟨Z285,(R Z5554 u112 112),Z285,Z285⟩,⟨Z1412,Z6674,Z1412,Z1412⟩,(R u113 Z2552 113),Z3842⟩,⟨⟨(R u15 Z530 15),(R (R Z5797 u106 106) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z7083 u88 88),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z4351 u112 112)⟩,⟨⟨Z988,(R Z6124 u88 88),Z988,Z988⟩,⟨(R u109 Z1905 109),Z7540,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3237 u47 47),Z4618⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5173 u106 106) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1278,(R Z6486 u88 88),Z1278,Z1278⟩,(R u109 Z2322 109),Z3635⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z5611 u100 100) u107 107),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u29 Z1473 29),Z6758,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2614 113),Z3882⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5954,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7224,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u124 Z2983 124),Z4427⟩,⟨⟨(R u20 Z1005 20),Z6182,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1960,Z7579,Z1960,Z1960⟩,Z3325,(R Z4706 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5454 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,Z6536,Z1328,Z1328⟩,(R u45 Z2339 45),Z3688⟩,⟨⟨Z365,(R (R Z5688 u106 106) u112 112),Z365,Z365⟩,⟨(R u93 Z1496 93),(R Z6818 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u120 Z2762 120),(R Z4030 u112 112)⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z5996,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1729,(R Z7332 u88 88),Z1729,Z1729⟩,(R Z3051 u107 107),(R Z4516 u100 100)⟩,⟨⟨Z1108,Z6258,Z1108,Z1108⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z7644 u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,Z3458,(R Z4821 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5501 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z6588,Z1369,Z1369⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨(R u1 Z408 1),(R (R Z5733 u106 106) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1528 93),Z6850,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u39 Z2806 39),(R Z4168 u107 107)⟩,⟨⟨(R Z930 u84 84),Z6050,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7503 u88 88),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u109 (R u93 Z3151 93) 109),Z4548⟩,⟨⟨(R Z1145 u88 88),Z6394,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),Z7691,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3538,(R (R Z4884 u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21628 ok21628)
