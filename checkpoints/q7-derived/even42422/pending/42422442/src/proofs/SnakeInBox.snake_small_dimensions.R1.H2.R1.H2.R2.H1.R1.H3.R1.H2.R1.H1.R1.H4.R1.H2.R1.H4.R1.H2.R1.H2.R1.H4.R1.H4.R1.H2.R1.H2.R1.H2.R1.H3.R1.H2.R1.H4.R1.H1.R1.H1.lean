import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s36821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880247) (lf 1062950674377408520) (lf 57349)) (node (lf 999903581552459926) (lf 900805692213452828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056383) (lf 7896125283639350624284) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1153059502712422412) (lf 1827019) (lf 1827019))) (node (node (lf 7453250302387237781643) (lf 3227907) (lf 9076861011850404134926) (lf 7453250302387237781643)) (node (lf 127555698213028) (lf 783709907710230552) (lf 127555698213028) (lf 127555698213028)) (node (lf 13758963845) (lf 8855301941074556616748) (lf 13758963845) (lf 13758963845)) (node (lf 106994141370981130044981282) (lf 1130533258909286422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1204243) (lf 3506487) (lf 8707755005684329529380) (lf 1204243)) (node (lf 1450033) (lf 918844284810657864) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 7896107283534492270646) (lf 15906611405) (lf 15906611405)) (node (lf 16175145161) (lf 1130537658700693552) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615985488019) (lf 3244397) (lf 1071965570348023878) (lf 100615985488019)) (node (lf 65424767508519) (lf 7896071238244798824472) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 138005219033115) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1099005862830047336) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1335435) (lf 16577798329) (lf 130849266401288) (lf 1335435)) (node (lf 319523) (lf 11544059948) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 94568603549726) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1044920335231418382) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743109) (lf 3244301) (lf 1044916484390453268) (lf 95117487743109)) (node (lf 59926672416781) (lf 900805697045331996) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504384708614) (lf 98967723868206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852630117) (lf 90170356072484) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801187861) (lf 3522881) (lf 6789194543922755797030) (lf 46732801187861)) (node (lf 106114751783057) (lf 5829873772398985314328) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966907023) (lf 109964048269376) (lf 14966907023) (lf 14966907023)) (node (lf 110016382146554406048989228) (lf 1130534360702631992) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677910025) (lf 3219847) (lf 1153035862406791248) (lf 1677910025)) (node (lf 135801968320663) (lf 117657945423896) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 138001057775624) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 1153059509154873452) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1105927) (lf 2089087) (lf 9445399575458545303564) (lf 1105927)) (node (lf 12148056197) (lf 12215148598) (lf 12148056197) (lf 12148056197)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 1130504671472320532) (lf 17114603743) (lf 17114603743))) (node (node (lf 25840603750411) (lf 3490079) (lf 9002803823975835500566) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 783720902826508332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 112161863598126) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 1130504672680280102) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136316053) (lf 3391829) (lf 8707691961886615994416) (lf 117110136316053)) (node (lf 3691405331) (lf 6715326495137909162008) (lf 3691405331) (lf 3691405331)) (node (lf 1513271052884082760) (lf 131954281152576) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574823) (lf 1130537660177088582) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101165338640532) (lf 95667175841838) (lf 1153055653616320600) (lf 101165338640532)) (node (lf 12416639157) (lf 8264916049926136627228) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 138005219033096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445818464106941382832) (lf 1152998479010824200) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 13356032135) (lf 70927023611969) (lf 8707908114877520871436) (lf 13356032135)) (node (lf 15503515783) (lf 13690830915) (lf 15503515783) (lf 15503515783)) (node (lf 70922862534705) (lf 6641611587432091074604) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345474257) (lf 1153006726691160084) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10671480971) (lf 3457325) (lf 7674593222366639472676) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 900818891184865332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 105565196386356) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1153012774474874918) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836371475) (lf 3375457) (lf 8707755016679445807160) (lf 47830836371475)) (node (lf 93089501971846011145191444) (lf 95667712540696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556881) (lf 131955086458956) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943791) (lf 1153035864219058256) (lf 16040943791) (lf 16040943791))) (node (node (lf 33537050976269) (lf 783715955561054232) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581241) (lf 7822239228152575868956) (lf 1581241) (lf 1581241)) (node (lf 12691792317210304249880) (lf 891797947766325260) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443662549) (lf 1153003976569045000) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 155655) (lf 16577781975) (lf 1044943972181000200) (lf 155655)) (node (lf 4362330141) (lf 1144000075715338268) (lf 4362330141) (lf 4362330141)) (node (lf 1400987) (lf 7896161312436369653788) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1130493675953225742) (lf 2056403) (lf 2056403))) (node (node (lf 42334217674757) (lf 3482023) (lf 6493992585651732906004) (lf 42334217674757)) (node (lf 3154485291) (lf 918817896531591192) (lf 3154485291) (lf 3154485291)) (node (lf 14295867525) (lf 109962706092076) (lf 14295867525) (lf 14295867525)) (node (lf 1876131) (lf 1153006726825377814) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3309881) (lf 8707800041680603316260) (lf 10134659219)) (node (lf 62126769446957) (lf 13422952520) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027415751) (lf 112162400469046) (lf 14027415751) (lf 14027415751)) (node (lf 1925227) (lf 1153059505128341552) (lf 1925227) (lf 1925227))) (node (node (lf 118209782210711) (lf 3375473) (lf 8707908146763358076998) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 9371810764144247308312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416787) (lf 137998238859272) (lf 16443416787) (lf 16443416787)) (node (lf 70926084153393) (lf 1153059508886437992) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 872488965) (lf 17248886969) (lf 1062977062656868360) (lf 872488965)) (node (lf 1368227) (lf 900815593925050414) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 7527082316872943042590) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130534357884059662) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3195157) (lf 9076861015148939018260) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 1144000076923781148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118210990497927) (lf 7896026214343152943150) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1062939682415673380) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980840616371656237060) (lf 3260743) (lf 9445624769733565399078) (lf 83418980840616371656237060)) (node (lf 11879686289) (lf 6715317487938654404632) (lf 11879686289) (lf 11879686289)) (node (lf 999913480043151502) (lf 112163071557696) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 130307900154029) (lf 1153059505665212472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846103) (lf 3408255) (lf 9445795929609149972560) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 139648178307096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 138002668584968) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419363505) (lf 1130538762373087342) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4764803079) (lf 115457138711704186097745982) (lf 6493992581253686394892) (lf 4764803079)) (node (lf 125906229502117) (lf 1008911880586788928) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 112160789856286) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1130517865612050452) (lf 14967038111) (lf 14967038111))) (node (node (lf 1215997189164187654) (lf 3227941) (lf 828744800714293270) (lf 1215997189164187654)) (node (lf 8707709976289488437388) (lf 900814493138354220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399367) (lf 117659421818926) (lf 14027399367) (lf 14027399367)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 3424599) (lf 8560181059691454447664) (lf 117110136283269)) (node (lf 16308936883) (lf 8264852997332330070040) (lf 16308936883) (lf 16308936883)) (node (lf 15101206733) (lf 116561655005256) (lf 15101206733) (lf 15101206733)) (node (lf 13503584177088541573222) (lf 1153059506604736582) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12349284502) (lf 105562780491840) (lf 9076870070726705397868) (lf 12349284502)) (node (lf 106115288719513) (lf 6715398554930970476572) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603545) (lf 140754333728776) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896691) (lf 828743699054886920) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1188989884648439812) (lf 17249067201) (lf 6493992582353198022670) (lf 1188989884648439812)) (node (lf 12416508069) (lf 14362001475) (lf 12416508069) (lf 12416508069)) (node (lf 141300197695665) (lf 95669054717996) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 747682760361295894) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745353871) (lf 3408175) (lf 792723700276658212) (lf 11745353871)) (node (lf 131403519221927) (lf 864791193677463606) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 112162266251316) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 1130512369932877872) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84023517546408279848181778) (lf 3514795) (lf 1153022668267257912) (lf 84023517546408279848181778)) (node (lf 134702591025301) (lf 7822230218754297856024) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178546321) (lf 123159530176596) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017710) (lf 129752774836312) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 846763051944411276) (lf 864774695835664408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 7379562406379015110684) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 85221547114508) (lf 1007711) (lf 1007711)) (node (lf 16443416757) (lf 90165859352584) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1106053) (lf 140204310421687) (lf 1107994367903711240) (lf 1106053)) (node (lf 6510092319) (lf 900806791725080606) (lf 6510092319) (lf 6510092319)) (node (lf 1548349) (lf 117658213859356) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 828747553117241358) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9887797121270128132100) (lf 3211529) (lf 8707691946493453205524) (lf 9887797121270128132100)) (node (lf 11611234443) (lf 10201727000) (lf 11611234443) (lf 11611234443)) (node (lf 125358017413252) (lf 8855392013067104190508) (lf 125358017413252) (lf 125358017413252)) (node (lf 1990891) (lf 792723704772952100) (lf 1990891) (lf 1990891))) (node (node (lf 14161207443) (lf 3473723) (lf 9445669804630327558180) (lf 14161207443)) (node (lf 1369155863667154988) (lf 1080980468466057300) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16040730823) (lf 117659958689846) (lf 16040730823) (lf 16040730823)) (node (lf 15906726059) (lf 1130517868027969592) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026202252887867526) (lf 3195253) (lf 9445795924111591833670) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 109961363914776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416725) (lf 137998775795720) (lf 16443416725) (lf 16443416725)) (node (lf 111225898279995991999184944) (lf 1099008059705819244) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 2483134469) (lf 135256306679992) (lf 1108015258624950280) (lf 2483134469)) (node (lf 55528894341157) (lf 819754099167117364) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 7527091324072197799966) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1130538755930636302) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552966797) (lf 3326231) (lf 9445471638550141501462) (lf 112711552966797)) (node (lf 103915728511141) (lf 900806796556959774) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575462789254) (lf 9371765740242601426990) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941733) (lf 1130534359360454692) (lf 1941733) (lf 1941733))) (node (node (lf 99516339626131) (lf 3391821) (lf 1153012772662607910) (lf 99516339626131)) (node (lf 132503030833297) (lf 7822122132363240767512) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071978770662473870) (lf 8855392024062220468288) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 138001997561926) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 3539327) (lf 1071984262045827160) (lf 31337759285257)) (node (lf 35737953558581) (lf 8264852999531353325596) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 138004279394312) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419347153) (lf 1153059509691744372) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 2617434119) (lf 9445881521099734106334) (lf 9445561705045130936332) (lf 2617434119)) (node (lf 56628540203047) (lf 1144019866924638272) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297))) (node (node (lf 9731956875) (lf 3211559) (lf 936831191771381782) (lf 9731956875)) (node (lf 61026184060967) (lf 11543904300) (lf 61026184060967) (lf 61026184060967)) (node (lf 127557309112518) (lf 7379517383576880857140) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230218758660702340) (lf 3277145) (lf 1062946276331159600) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 7084324427007554584600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948553) (lf 123158724870216) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 1130531063778312272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253979) (lf 123156242235488) (lf 253979) (lf 253979)) (node (lf 12416639129) (lf 8855220867485170778140) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 698140415009931276) (lf 53332287332425) (lf 53332287332425)) (node (lf 16309182643) (lf 1062930883167813640) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1138699) (lf 17248952513) (lf 9445561706144642564110) (lf 1138699)) (node (lf 15637880999) (lf 15033172035) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231151792) (lf 98967589650476) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 891797948437413910) (lf 876645) (lf 876645))) (node (node (lf 114910844559503) (lf 3244337) (lf 9002803831672416895012) (lf 114910844559503)) (node (lf 131404458746023) (lf 12214992950) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432139) (lf 139650057355316) (lf 14027432139) (lf 14027432139)) (node (lf 1621357445551800392) (lf 138000521166896) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 100615582834835) (lf 3260771) (lf 9445804923614265196600) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 98966247473176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 9371954913417183887446) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 138005084799064) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8117414155484147122316) (lf 1080953530968047640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 8265006121918684200988) (lf 1564861) (lf 1564861)) (node (lf 1007691) (lf 1130533258238197772) (lf 1007691) (lf 1007691)) (node (lf 69826975260727) (lf 1062940778772611080) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 1138823) (lf 16577896681) (lf 1062963868517138440) (lf 1138823)) (node (lf 6510092313) (lf 783720904101576748) (lf 6510092313) (lf 6510092313)) (node (lf 4094074925) (lf 9372026939125384740892) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 936833944174329870) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3326217) (lf 8707754996888236507156) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 783712106733486108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504451858498) (lf 123156845821996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3375425) (lf 1153011673150980132) (lf 46731190509587)) (node (lf 132503030849709) (lf 14362476630) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040681671) (lf 139650191573046) (lf 16040681671) (lf 16040681671)) (node (lf 1941613) (lf 1130531062167699512) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3277175) (lf 1062963868517204048) (lf 1677910037)) (node (lf 100617327796375) (lf 8855392002071987912728) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 137999849668616) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 1108015258960576620) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1155205) (lf 1040507) (lf 9445372553860781031436) (lf 1155205)) (node (lf 10773348927598900822020) (lf 864791188510081078) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 7527136360068471586846) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1130493676355878932) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582794) (lf 3473693) (lf 6789194535126662774806) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 1008893187614048286) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 8265006131814288850990) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876133) (lf 1153011674963247140) (lf 1876133) (lf 1876133))) (node (node (lf 99516339658901) (lf 3178833) (lf 9076870032243798425638) (lf 99516339658901)) (node (lf 132504104607889) (lf 85772107743256) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218401956012) (lf 1130533262130511942) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5972893705) (lf 89620802043934) (lf 1071986461069115480) (lf 5972893705)) (node (lf 1405154423445291032) (lf 7084324429206577840156) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1108007568553951430) (lf 138004682096648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419314353) (lf 738667307118723080) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 11208351879) (lf 9408965512754617893054) (lf 8560226075896518934540) (lf 11208351879)) (node (lf 12282355879) (lf 13422362691) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 8657838169) (lf 1071941933398343700) (lf 8657838169) (lf 8657838169))) (node (node (lf 96217938927759) (lf 3326247) (lf 8707908120375079010326) (lf 96217938927759)) (node (lf 34637770711055) (lf 954858788178526254) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 7822284277342989189172) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 3440987) (lf 9445795912016963928112) (lf 30238650343447)) (node (lf 31339638464533) (lf 94568200896536) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948497) (lf 139651399532616) (lf 16174948497) (lf 16174948497)) (node (lf 17114734831) (lf 1130534362313244752) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269907) (lf 139647641436227) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 8264952078723155656732) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 1130494775330652172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1675403390463148084) (lf 828744798566531080) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 11476770955) (lf 3162371) (lf 1044913185855569934) (lf 11476770955)) (node (lf 15637881009) (lf 17046683715) (lf 15637881009) (lf 15637881009)) (node (lf 614467) (lf 100067101294636) (lf 614467) (lf 614467)) (node (lf 876647) (lf 137998776336406) (lf 876647) (lf 876647))) (node (node (lf 936845489248256140) (lf 3359031) (lf 8707691955289546227748) (lf 936845489248256140)) (node (lf 8781442908838841073806) (lf 1008911879311720512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832771277) (lf 8265006136212335362102) (lf 14832771277) (lf 14832771277)) (node (lf 1908967) (lf 1130533260654116912) (lf 1908967) (lf 1908967))) (node (node (lf 118208171548823) (lf 3260777) (lf 8707800060372300988486) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 100065759117336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 139653010145376) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202545) (lf 1062977065811017832) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 105014031999119) (lf 711654507528044572) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056381) (lf 7896107269240841109532) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130537656284774412) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390070) (lf 96762929217544) (lf 13798732086116386390070) (lf 13798732086116386390070)))))) (node (node (node (node (node (lf 90117) (lf 17114783975) (lf 1153022668266995720) (lf 90117)) (node (lf 999903581552459918) (lf 1008895937198424092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 8855355975473992138780) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130484879860072462) (lf 2056415) (lf 2056415))) (node (node (lf 1155085) (lf 3260675) (lf 9445795893325266255886) (lf 1155085)) (node (lf 127555698294950) (lf 810731505474502680) (lf 127555698294950) (lf 127555698294950)) (node (lf 15369674953) (lf 105564659515436) (lf 15369674953) (lf 15369674953)) (node (lf 1892581) (lf 1130534358420930582) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 3178809) (lf 9445624768634053771300) (lf 1543675923)) (node (lf 35737416622125) (lf 963880281084444744) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738445) (lf 8265042165009354391606) (lf 14832738445) (lf 14832738445)) (node (lf 1974505) (lf 1107982275759226928) (lf 1974505) (lf 1974505))) (node (node (lf 118208171532435) (lf 3162479) (lf 1098987168514900038) (lf 118208171532435)) (node (lf 65424767508503) (lf 8265006119719660945432) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610133) (lf 85221546491912) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084186161) (lf 1130537662458789992) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1335443) (lf 17248985321) (lf 134148203937800) (lf 1335443)) (node (lf 352291) (lf 11543273516) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 7895990176750040891422) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1130531059349127182) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787525) (lf 3162383) (lf 1062930883168370708) (lf 112709673787525)) (node (lf 59926403915789) (lf 954848892573876252) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 7084369475098456277038) (lf 14430052551) (lf 14430052551)) (node (lf 7315693605) (lf 137999715860516) (lf 7315693605) (lf 7315693605))) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 9076590809066900946982) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 6346382606463792283672) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040648847) (lf 7822338327135587500096) (lf 16040648847) (lf 16040648847)) (node (lf 13429734148748914294828) (lf 1130537659237564472) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 5972893719) (lf 3416479) (lf 8707908152260916215888) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 123155503644696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 108862053597192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 1099009161364930670) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1006706695) (lf 70927023792239) (lf 6493929530858903093260) (lf 1006706695)) (node (lf 15369412773) (lf 12214362166) (lf 15369412773) (lf 15369412773)) (node (lf 12953575607) (lf 109961766567966) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 891797948303196180) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603750407) (lf 3244321) (lf 9076590800270807924758) (lf 25840603750407)) (node (lf 8707655931444491223180) (lf 810742500590780460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 7896161322331974303790) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626117) (lf 3424597) (lf 9076626843361478115376) (lf 99516339626117)) (node (lf 92487031301390908245950482) (lf 7084261376612771282968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271053890756680) (lf 9372026958916594040896) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826572574767) (lf 1107994370387132486) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268885140) (lf 98966986424372) (lf 8781713156148537688168) (lf 10268885140)) (node (lf 101717107974297) (lf 8855211860285916020764) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 140746078511112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1990771) (lf 78071231266824) (lf 1990771) (lf 1990771)))) (node (node (node (lf 891803995751956615) (lf 70926084087873) (lf 9076861010750892507148) (lf 891803995751956615)) (node (lf 100617059360903) (lf 1144026463994478659) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575993) (lf 6715398563727063498796) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942032) (lf 1153059503249293332) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745222795) (lf 3506477) (lf 9445480653445977653284) (lf 11745222795)) (node (lf 97318524510375) (lf 918833289694380084) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921869) (lf 7896107282434980642868) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 1153059504457252902) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447049751) (lf 3408225) (lf 9445624779629170049080) (lf 47832447049751)) (node (lf 134702322573477) (lf 9371729699350954491928) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579089) (lf 139651667968076) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718439) (lf 1153059507275825232) (lf 17114718439) (lf 17114718439))) (node (node (lf 85837127663780156267462668) (lf 810731500307120152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526425) (lf 8264961085922410414108) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 1130512367516958732) (lf 778333) (lf 778333)) (node (lf 16443662517) (lf 792723697592205320) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 548871) (lf 16577781943) (lf 1062958370958917640) (lf 548871)) (node (lf 6509813789) (lf 810734798842003486) (lf 6509813789) (lf 6509813789)) (node (lf 2056363) (lf 116558702215196) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 747682759824424974) (lf 1728667) (lf 1728667))) (node (node (lf 42334217805837) (lf 3514795) (lf 7674584206371291693076) (lf 42334217805837)) (node (lf 7181033515) (lf 954846693550620696) (lf 7181033515) (lf 7181033515)) (node (lf 15369674885) (lf 9371846803936382615596) (lf 15369674885) (lf 15369674885)) (node (lf 1925351) (lf 1153059503383511062) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3359035) (lf 8781587017975575740452) (lf 12013707411)) (node (lf 1369129474381430828) (lf 1144024266179592264) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040730827) (lf 116560447045686) (lf 16040730827) (lf 16040730827)) (node (lf 7449976939) (lf 891813891691561016) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 3408241) (lf 8781695123058330501190) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 7896107267041817853976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916693) (lf 85222083428360) (lf 14295916693) (lf 14295916693)) (node (lf 62129454063665) (lf 1071986464089030764) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1409359877) (lf 140753999134952) (lf 1071984262045827080) (lf 1409359877)) (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 864795044384964764) (lf 8855247890182446678046) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832738461) (lf 1098963530759962638) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3277077) (lf 9445831925420820168724) (lf 95118293049477)) (node (lf 97318390292621) (lf 774706006990356510) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503909063) (lf 8264961095818015064110) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 1062939680268189732) (lf 1908965) (lf 1908965))) (node (node (lf 86321931657363) (lf 3293511) (lf 9445669805729839185958) (lf 86321931657363)) (node (lf 16174686381) (lf 7084252369413516525592) (lf 16174686381) (lf 16174686381)) (node (lf 1071971074081079438) (lf 9371864829330008408128) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057823949) (lf 936857584546742342) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1677893641) (lf 3441023) (lf 9445804936808404729936) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 6346391615862070296604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 10402594824) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507191877809) (lf 1153059509289091182) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1543626759) (lf 115457101795695841518534718) (lf 7674584201973245181964) (lf 1543626759)) (node (lf 125905692565637) (lf 1080969471201927232) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 7896161313535881281566) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 85222083985428) (lf 2089183) (lf 2089183))) (node (node (lf 1215997190170861574) (lf 3260709) (lf 8707691947592964833302) (lf 1215997190170861574)) (node (lf 1433647) (lf 918828891647868972) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 123156980039726) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 91269867700262) (lf 7986798663) (lf 7986798663))) (node (node (lf 6641530511650192507012) (lf 3490135) (lf 9445624775231123537968) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 8855148807692109463576) (lf 12282388627) (lf 12282388627)) (node (lf 16174948557) (lf 8265105225299742343240) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 114359611883600) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12349284500) (lf 109962102702152) (lf 9445804952201567518828) (lf 12349284500)) (node (lf 12953526455) (lf 7527055294175667142684) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 698136016963354636) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662547) (lf 891794094777597960) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9740205143286557491204) (lf 141304358904001) (lf 7674584203072756809742) (lf 9740205143286557491204)) (node (lf 15637733541) (lf 1080987066810892384) (lf 15637733541) (lf 15637733541)) (node (lf 869299194305118384) (lf 7527082324569524437036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 1130494776001740822) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 6420178585566483398790) (lf 3457327) (lf 8560081973902582349860) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 900819990696493110) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285802504266) (lf 117659824472116) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621357445551800420) (lf 936845489918836784) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 84023517546404981246148614) (lf 3539297) (lf 9076861034940148318264) (lf 84023517546404981246148614)) (node (lf 134702859460773) (lf 7896017195049270280216) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353681) (lf 131955623329876) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 138004547862616) (lf 1974385) (lf 1974385))) (node (node (lf 990878240020267148) (lf 900809545872900120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 7527136358968959959068) (lf 516123) (lf 516123)) (node (lf 778267) (lf 1044920335097200652) (lf 778267) (lf 778267)) (node (lf 1103514964915290292) (lf 1062939679260966920) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1138821) (lf 140204310192311) (lf 1153030364848504840) (lf 1138821)) (node (lf 4362313753) (lf 1008895937332641822) (lf 4362313753) (lf 4362313753)) (node (lf 4362575925) (lf 9371909845535072895004) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1130504671069667342) (lf 1810525) (lf 1810525))) (node (node (lf 86321394720907) (lf 3227913) (lf 9445561709443177447444) (lf 86321394720907)) (node (lf 15772000427) (lf 1143997877900525592) (lf 15772000427) (lf 15772000427)) (node (lf 125358554284164) (lf 116559775957036) (lf 125358554284164) (lf 125358554284164)) (node (lf 1925283) (lf 1130500274499485732) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 3506491) (lf 1044925280483475492) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 14228258900) (lf 11879702701) (lf 11879702701)) (node (lf 14027382927) (lf 123157516910646) (lf 14027382927) (lf 14027382927)) (node (lf 16040943819) (lf 101165472350264) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551489900678) (lf 3277173) (lf 9445804931310846591046) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 7822338305145354944536) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 90170355646472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225344864161882050265136) (lf 1130537662727225452) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 2483200005) (lf 140753999036600) (lf 1153051255569743880) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 900818892459933748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 8264961087021922041886) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1153006726288506894) (lf 8523620447) (lf 8523620447))) (node (node (lf 6346382602072256233604) (lf 3375389) (lf 6494001593950499291158) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 918821195066474526) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 7527136368864564609070) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1098968479434702884) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525670547) (lf 3440973) (lf 8707908129171172032550) (lf 117108525670547)) (node (lf 12953460881) (lf 7895909108658213191704) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 116561118134336) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 1044943975603830854) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 48929945329673) (lf 83572547936280) (lf 1099005860212703320) (lf 48929945329673)) (node (lf 31339772813337) (lf 86871887822876) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976533143) (lf 129752774836232) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347121) (lf 1153059509825962102) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4764917767) (lf 9445881521099734106302) (lf 7674737324360576057356) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 1008916278633300040) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 8855401012569777553438) (lf 17114325167) (lf 17114325167)) (node (lf 6510338129) (lf 1062934734143586324) (lf 6510338129) (lf 6510338129))) (node (node (lf 87420906365063) (lf 3227943) (lf 9445669796933746163734) (lf 87420906365063)) (node (lf 61027123601455) (lf 819750799357165614) (lf 61027123601455) (lf 61027123601455)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1062940781927301158) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957683957892) (lf 3342681) (lf 1071953475720118320) (lf 7822230220957683957892)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 9371954905720602493000) (lf 14027399313) (lf 14027399313)) (node (lf 16175194347) (lf 1062963871671484496) (lf 16175194347) (lf 16175194347))) (node (node (lf 221203) (lf 131951059927107) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 95667980976156) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 738675560435449868) (lf 53332287332377) (lf 53332287332377)) (node (lf 9224480056519836713138) (lf 1153002877057400840) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006739467) (lf 17248821441) (lf 891790797451083790) (lf 1006739467)) (node (lf 12416589989) (lf 16107462768) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231119024) (lf 9371756731943835041836) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942181) (lf 1130512368188047382) (lf 942181) (lf 942181))) (node (node (lf 114910844559501) (lf 3309873) (lf 9076590807967389319204) (lf 114910844559501)) (node (lf 131403384938639) (lf 900825488254632000) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 7527136373262611120182) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551784008) (lf 1044931880975925296) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 118207768879251) (lf 3178857) (lf 9445831945212029468728) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 9371756720948718764056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 131955757547606) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202601) (lf 138005219033176) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1302559) (lf 10939990040) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 8855301932278463594524) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 1071941932861472780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162423) (lf 1153012772662198280) (lf 69826975162423) (lf 69826975162423))))) (node (node (node (node (lf 1204359) (lf 16577896633) (lf 1153035862406725640) (lf 1204359)) (node (lf 1297089471254331416) (lf 810742495423397932) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4094074909) (lf 139648446742556) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1130517865209397262) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3522827) (lf 9445624759837960749076) (lf 112710479093899)) (node (lf 1417261) (lf 810733704497758236) (lf 1417261) (lf 1417261)) (node (lf 12027664485213765386246) (lf 131952938975276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801122323) (lf 3408193) (lf 8707908128071660404772) (lf 46732801122323)) (node (lf 12953460911) (lf 15033565280) (lf 12953460911) (lf 12953460911)) (node (lf 13624729743) (lf 7527172407557188288576) (lf 13624729743) (lf 13624729743)) (node (lf 62129722712109) (lf 1062950677531951160) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13745439023113) (lf 3342711) (lf 1071971067906162768) (lf 13745439023113)) (node (lf 135801968418967) (lf 116558433779736) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 96767425511432) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 1130538762238869612) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11074183301) (lf 2089211) (lf 5534689831825006821388) (lf 11074183301)) (node (lf 12148121765) (lf 900819991971561526) (lf 12148121765) (lf 12148121765)) (node (lf 8523341879) (lf 7896071241543333707806) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 1130494775867523092) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046286980775231620) (lf 3490077) (lf 792716003695263766) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1080950781652107294) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 105564793733166) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1153059504323035172) (lf 1892455) (lf 1892455))) (node (node (lf 117108525703317) (lf 3244369) (lf 9445831935316424818726) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 9371648634557661675544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192777) (lf 117660629778496) (lf 62128917192777) (lf 62128917192777)) (node (lf 1067481769849749676) (lf 1071965573368102982) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5973155865) (lf 86871082819614) (lf 1099008059235991640) (lf 5973155865)) (node (lf 1405158271937331224) (lf 7527046286976412385308) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 999917328870719638) (lf 134150821412872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303419117745) (lf 792710503452475400) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13355835527) (lf 2105473) (lf 1044912086343942156) (lf 13355835527)) (node (lf 11745419399) (lf 1144024264971190339) (lf 11745419399) (lf 11745419399)) (node (lf 35738222010417) (lf 9371954882630858309662) (lf 35738222010417) (lf 35738222010417)) (node (lf 8657838161) (lf 1130534358286712852) (lf 8657838161) (lf 8657838161))) (node (node (lf 10671497359) (lf 3162411) (lf 9076861016248450646038) (lf 10671497359)) (node (lf 61026049777679) (lf 1080959577745129518) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 7896071253637961613364) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 3490139) (lf 9445804919216218685488) (lf 47830836387863)) (node (lf 64325255864357) (lf 6641611576436974796824) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 116561923440716) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 1098992668690514000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 734172511369134104) (lf 1269899) (lf 1269899)) (node (lf 1515701) (lf 98966515908636) (lf 1515701) (lf 1515701)) (node (lf 12691792317210438565912) (lf 792718755963994124) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 13724904574675183108148) (lf 891795194289242120) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13624254603) (lf 3187075) (lf 1062927584633487374) (lf 13624254603)) (node (lf 101166882275492) (lf 702645114417414168) (lf 101166882275492) (lf 101166882275492)) (node (lf 680003) (lf 7822284272944942678060) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1044920335768289302) (lf 942183) (lf 942183))) (node (node (lf 936845489248256140) (lf 3408183) (lf 9445561718239270469668) (lf 936845489248256140)) (node (lf 8781505959783715651726) (lf 1080969473349779520) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906513101) (lf 8855301946572114755638) (lf 15906513101) (lf 15906513101)) (node (lf 16175145189) (lf 1071953478740197424) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615582834823) (lf 3309929) (lf 9445669823322025230406) (lf 100615582834823)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 139654083887216) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 1130533264412213352) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 122606218043535) (lf 783715955829489692) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564851) (lf 109961632350236) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1107970729880502284) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 1044931877552914440) (lf 13798700558169410289718) (lf 13798700558169410289718)))))) (node (node (node (node (node (lf 155653) (lf 17114783959) (lf 936857579513495560) (lf 155653)) (node (lf 8191210140077751713934) (lf 10940022812) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 112160655638556) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 698140415144149006) (lf 1826971) (lf 1826971))) (node (node (lf 42333143932939) (lf 3285391) (lf 675621313871790100) (lf 42333143932939)) (node (lf 127555698294948) (lf 864774701003046936) (lf 127555698294948) (lf 127555698294948)) (node (lf 14295834757) (lf 9371810775139363586092) (lf 14295834757) (lf 14295834757)) (node (lf 1925349) (lf 1130537656955863062) (lf 1925349) (lf 1925349))) (node (node (lf 5570207763) (lf 3211577) (lf 936838888352776228) (lf 5570207763)) (node (lf 62125695688749) (lf 1008916277358231624) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480269) (lf 8855337975369133785142) (lf 15906480269) (lf 15906480269)) (node (lf 16175145161) (lf 1130538758212337712) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615985488007) (lf 3285391) (lf 1107994367903858758) (lf 100615985488007)) (node (lf 65424633258023) (lf 8855301930079440338968) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230546) (lf 137998104625160) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129722499121) (lf 1108013062084804712) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 729663413244969092) (lf 17248985273) (lf 135247849783304) (lf 729663413244969092)) (node (lf 417827) (lf 819750800632234030) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1062934733740933134) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 3244303) (lf 1153002877057957908) (lf 95118293082253)) (node (lf 90671650296583557193433100) (lf 1008892088102420508) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503794375) (lf 7379517380278345973806) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1044925283906158628) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237074) (lf 3162439) (lf 9445561719338782097446) (lf 83418980840616371656237074)) (node (lf 132503030849681) (lf 6420169582758764707864) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040845455) (lf 7896125303430559924288) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873101) (lf 1130538758749208632) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31337759301641) (lf 3359103) (lf 9445777915210640457808) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 131951596797976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 138001997414408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074417) (lf 1130537662861443182) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543577607) (lf 115457138711704186634747966) (lf 675616915825278988) (lf 1543577607)) (node (lf 15369281669) (lf 900825489529700416) (lf 15369281669) (lf 15369281669)) (node (lf 12953575599) (lf 7822338308443889827870) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1130512368053829652) (lf 1827031) (lf 1827031))) (node (node (lf 9961448981879698046982) (lf 3178789) (lf 9445525681745670045718) (lf 9961448981879698046982)) (node (lf 8707709976289488486540) (lf 819749699845537836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 116559910174766) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525670533) (lf 3359063) (lf 9445561724836340236336) (lf 117108525670533)) (node (lf 12282405043) (lf 7379409281792660979736) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 139650862661696) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438324271) (lf 1130538759688732742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101165338640532) (lf 100066498052150) (lf 9003074085033454960744) (lf 101165338640532)) (node (lf 12416639157) (lf 94568469331996) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 140747891277832) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 1152999578522468360) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1188963496369373188) (lf 17249067249) (lf 9445831921022773657612) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575985) (lf 7822203208151649861676) (lf 8657575985) (lf 8657575985)) (node (lf 123709958095056) (lf 738675561106538518) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10671480967) (lf 3522861) (lf 7305703376888051138596) (lf 10671480967)) (node (lf 97318524510351) (lf 954862086713409588) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710733) (lf 109963242962996) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 828759098861748272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84022336846697872777953286) (lf 3473761) (lf 9445669815625443835960) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 6715425574329711493144) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 8265105231896812109908) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 127553751547992) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386137229) (lf 819738699561877528) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515673) (lf 100066027552796) (lf 1515673) (lf 1515673)) (node (lf 761931) (lf 936833944040112140) (lf 761931) (lf 761931)) (node (lf 16443547861) (lf 891802890870751240) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 155659) (lf 16577650871) (lf 1071965570347876360) (lf 155659)) (node (lf 4362330137) (lf 819741998096760862) (lf 4362330137) (lf 4362330137)) (node (lf 2056347) (lf 9371900838335818137628) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 1130494775464869902) (lf 2056395) (lf 2056395))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 9445480644649884631060) (lf 9887652997285959254020)) (node (lf 90068884478223274941366282) (lf 1008889889079164952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125358554317000) (lf 8855355984270085161004) (lf 125358554317000) (lf 125358554317000)) (node (lf 1990887) (lf 747687708499165220) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3391803) (lf 9002947946860493013028) (lf 14161191059)) (node (lf 1369155862660497452) (lf 1080976070419546188) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14027415695) (lf 8265105215404137693238) (lf 14027415695) (lf 14027415695)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 9003074066341757288518) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 8265042148516679974936) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443482325) (lf 137998641561608) (lf 16443482325) (lf 16443482325)) (node (lf 70926083956785) (lf 1130534364192292972) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 2483101701) (lf 1153056760913526968) (lf 1153049056546455560) (lf 2483101701)) (node (lf 1466531) (lf 11678277678) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 1130537656418992142) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112710479093893) (lf 3162391) (lf 6493992586751244533782) (lf 112710479093893)) (node (lf 130304007577771) (lf 783713206245113886) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430036103) (lf 8855256906177794457646) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 1130533259848810532) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 3342663) (lf 1044926379995103270) (lf 99516071190675)) (node (lf 106114751766673) (lf 7379400274593406222360) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065159822) (lf 7896161332227578953792) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823917) (lf 1130517868967493702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825410069) (lf 3473791) (lf 9445831958406169002064) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 7084261378811794538524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 16845045768) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347177) (lf 1130538762775740532) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2617368583) (lf 141304358953199) (lf 9445471633052583362572) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 8855392005370522796062) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 137998642118676) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365067) (lf 3309861) (lf 9445561710542689075222) (lf 87420906365067)) (node (lf 61026184060971) (lf 954857688666898476) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035271) (lf 131953073193006) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 137999850078246) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822122132367603810436) (lf 3178841) (lf 9445669811227397324848) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 86871619387416) (lf 16308953267) (lf 16308953267)) (node (lf 14027432081) (lf 8855401035659521736776) (lf 14027432081) (lf 14027432081)) (node (lf 13503584177088541573166) (lf 138002668650576) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1269787) (lf 109960827043907) (lf 9076897092324469669996) (lf 1269787)) (node (lf 12416639129) (lf 7822203199355556839452) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348761) (lf 698139315498287116) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880275) (lf 81369766199304) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1188989885655097350) (lf 141304358772929) (lf 9445471634152094990350) (lf 1188989885655097350)) (node (lf 12416589991) (lf 15033172003) (lf 12416589991) (lf 12416589991)) (node (lf 9445602264933595545776) (lf 7822230229749414133804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589652176) (lf 792718756635082774) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 97316511015053) (lf 3178801) (lf 8707655926492527198244) (lf 97316511015053)) (node (lf 131403384971431) (lf 918834389206007862) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458444) (lf 123157382692916) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13282160193960349040712) (lf 1130517867491098672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84023517546408279848181766) (lf 3162467) (lf 9445795916415010439224) (lf 84023517546408279848181766)) (node (lf 134702322458773) (lf 8264952076524132401176) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609772716176) (lf 139652204838996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 130852286480472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282651873428) (lf 900803493190197272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 7822284264148849655836) (lf 417835) (lf 417835)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 1153011673150554120) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 9372058511608756486326) (lf 114355115524104) (lf 1204357)) (node (lf 6509797401) (lf 10940039198) (lf 6509797401) (lf 6509797401)) (node (lf 4362575917) (lf 123155772080156) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 891797947900542990) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3260681) (lf 891794095985967124) (lf 95117487743115)) (node (lf 11745452171) (lf 711654512695427100) (lf 11745452171) (lf 11745452171)) (node (lf 125358554316932) (lf 117659287601196) (lf 125358554316932) (lf 125358554316932)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3522875) (lf 1062939679261392932) (lf 1220629)) (node (lf 106114751783085) (lf 1144030863249358932) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966988943) (lf 131953610063926) (lf 14966988943) (lf 14966988943)) (node (lf 16040943787) (lf 138001058037816) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551422750854) (lf 3162487) (lf 9445831952908610863174) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 8855355973274968883224) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 137999715434504) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991998988336) (lf 1108015258624950299) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 10000375941) (lf 140753864818872) (lf 1153052355081388040) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 12080930868) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 100066161770526) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1153059502846640142) (lf 6510338079) (lf 6510338079))) (node (node (lf 7526974222789667537028) (lf 3391773) (lf 7305658333195195957270) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 954849992085504030) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852103) (lf 7822284274044454305838) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007269) (lf 1130537657895387172) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 3490125) (lf 9076861025044543668262) (lf 117110136283283)) (node (lf 16174817457) (lf 8264843990133075312664) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 9371900858127027437632) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 1130531063107223622) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48932092846101) (lf 89620667826204) (lf 1108013059601662040) (lf 48932092846101)) (node (lf 35737953558553) (lf 6641602571436743295004) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068439) (lf 138004547862536) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057660081) (lf 666609712007053320) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4765048839) (lf 9445881521099733975230) (lf 9445624755439914237964) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 1080973872671359048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325151) (lf 117658348077086) (lf 17114325151) (lf 17114325151)) (node (lf 70925010280529) (lf 1062930884175167508) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 96216999387271) (lf 3260711) (lf 1062931982679998486) (lf 96216999387271)) (node (lf 61026184060943) (lf 864786795630952494) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996939) (lf 7379562419573154644020) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957885309060) (lf 3359067) (lf 1153018270220746800) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 8264916047727113371672) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079633) (lf 131954818023496) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 1130533262801600592) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286299) (lf 1335440) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 9371729701549977747484) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 1130493675819008012) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007157) (lf 747680004065902600) (lf 2007157) (lf 2007157)))) (node (node (node (lf 80396297311661228071944203) (lf 141303419248833) (lf 9445624756539425865742) (lf 80396297311661228071944203)) (node (lf 15637815461) (lf 16107044931) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620096901296) (lf 7084369473998944649260) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827459) (lf 936833944711200790) (lf 827459) (lf 827459))) (node (node (lf 96766755192972) (lf 3195187) (lf 9445525689442251440164) (lf 96766755192972)) (node (lf 7010555477762724118670) (lf 918839886764146752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480331) (lf 7822284278442500816950) (lf 15906480331) (lf 15906480331)) (node (lf 16175145191) (lf 1130531061630828592) (lf 16175145191) (lf 16175145191))) (node (node (lf 87421443301511) (lf 3211625) (lf 936857580050448454) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 8264961083723387158552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 139652339056726) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 140747891277912) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563215) (lf 10201096216) (lf 2080563215) (lf 2080563215)) (node (lf 1548459) (lf 105563585773596) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1130534357749841932) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 828759092217905160) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1335431) (lf 17249001705) (lf 127550328864776) (lf 1335431)) (node (lf 1297089473536049176) (lf 918828892922937388) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4094009373) (lf 7895981169550786134046) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 85221681332238) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3178765) (lf 936830092259754004) (lf 112711552835723)) (node (lf 26941055082509) (lf 819740903752515612) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736542807803314182) (lf 9372026947921477763116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 936838892849070116) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3473729) (lf 8781695104366632828964) (lf 46731190542357)) (node (lf 11879702673) (lf 16107307120) (lf 11879702673) (lf 11879702673)) (node (lf 16040681615) (lf 7822320312737077985344) (lf 16040681615) (lf 16040681615)) (node (lf 62129722466349) (lf 1062950675384467512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301653) (lf 3449251) (lf 1098992666073038928) (lf 31337759301653)) (node (lf 105015642742935) (lf 8265105198911463276568) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 138000520839176) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 1153051255569743899) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1220741) (lf 2056435) (lf 666609716570521612) (lf 1220741)) (node (lf 11611185285) (lf 900819985864613942) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 8265006123018195828766) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 792718756500865044) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980976582788) (lf 3359007) (lf 8560081966206000955414) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 10604380190) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 9371810776238875213870) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 792724804284579878) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190661) (lf 3293521) (lf 7305739412282139934768) (lf 99516071190661)) (node (lf 1466419) (lf 6346391613663047041048) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 9371909865326282195008) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080994217999302828) (lf 1130534361642156102) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 48932092846089) (lf 94568939913260) (lf 1108015258624950360) (lf 48932092846089)) (node (lf 1405158271937314840) (lf 7822194192156302082076) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1108007568553951382) (lf 138005084798984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445818464107210014928) (lf 936825693675814920) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 11208417415) (lf 70927023743073) (lf 1062926485121859596) (lf 11208417415)) (node (lf 12282290311) (lf 954875276826345539) (lf 12282290311) (lf 12282290311)) (node (lf 4362575929) (lf 131951999451166) (lf 4362575929) (lf 4362575929)) (node (lf 106390194929471084095537232) (lf 1130537656821645332) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11745239183) (lf 3375405) (lf 9445795897723312766998) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 11678122030) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 8265006135112823734324) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 1107976778201088038) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447000599) (lf 3539291) (lf 9445840948013237714992) (lf 47832447000599)) (node (lf 64325255864341) (lf 6715398552731947221016) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 117661435084876) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 1130537660848177232) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 702645109250031640) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 7084369465202851627036) (lf 12416622745) (lf 12416622745)) (node (lf 12691760790363645214744) (lf 828747552983023628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13724904574675183108148) (lf 82469277843464) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11476787339) (lf 3195139) (lf 1152999578523074574) (lf 11476787339)) (node (lf 1044936280432230564) (lf 711652313672171544) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14295867593) (lf 7896071249239915102252) (lf 14295867593) (lf 14295867593)) (node (lf 843843) (lf 1130531059885998102) (lf 843843) (lf 843843))) (node (node (lf 114361021636750) (lf 3424567) (lf 7674737337554715590692) (lf 114361021636750)) (node (lf 8781505959783715618958) (lf 12886081600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 105565330604086) (lf 14027432077) (lf 14027432077)) (node (lf 15638241481) (lf 1130534360165761072) (lf 15638241481) (lf 15638241481))) (node (node (lf 118207768879239) (lf 3342697) (lf 1044943972181147718) (lf 118207768879239)) (node (lf 31339772796967) (lf 7527136356769936703512) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309182611) (lf 129752774959212) (lf 16309182611) (lf 16309182611)) (node (lf 70926084186217) (lf 1071984265065775208) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 855771350710796430) (lf 864780749122306076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 9371846795140289593372) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130538755796418572) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 1153018270220419080) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 90119) (lf 17114783927) (lf 108857557303304) (lf 90119)) (node (lf 2080612377) (lf 10469531676) (lf 2080612377) (lf 2080612377)) (node (lf 2056371) (lf 9371864809538799108124) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715))) (node (node (lf 42334217674763) (lf 3449251) (lf 8707538824106122330132) (lf 42334217674763)) (node (lf 1400875) (lf 900803498022076440) (lf 1400875) (lf 1400875)) (node (lf 15369674957) (lf 8855337969871575646252) (lf 15369674957) (lf 15369674957)) (node (lf 1990885) (lf 1130538756467507222) (lf 1990885) (lf 1990885))) (node (node (lf 82814444134824463330082835) (lf 3277113) (lf 8560226089090658467876) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 1080973871396290632) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 109963377180726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908937) (lf 1153018272033013808) (lf 1908937) (lf 1908937))) (node (node (lf 118208171532423) (lf 3309935) (lf 1153030364848652358) (lf 118208171532423)) (node (lf 65424633159703) (lf 105563317338136) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429731860) (lf 85221680726024) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 70926084153425) (lf 1130538761970434152) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1089541) (lf 16443580601) (lf 140746079010824) (lf 1089541)) (node (lf 1351843) (lf 864786796906020910) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 95668115193886) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1071941932995690510) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479126669) (lf 3424531) (lf 8707908119275567382548) (lf 112710479126669)) (node (lf 90673421238059478307651620) (lf 10470162460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512007) (lf 7822239238048180518958) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1130531060825522212) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840614172431630340) (lf 3227975) (lf 8707755006783841157158) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 6641530511643681980440) (lf 12953460909) (lf 12953460909)) (node (lf 1071978771065159878) (lf 8855355995265201438784) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057873069) (lf 1153022670079524920) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346057) (lf 3383707) (lf 9076861048134287851600) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 9372026936926361485336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 114359611817992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419363537) (lf 1108016360619688046) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2617319431) (lf 115457138711704186634616894) (lf 9445408582657800060940) (lf 2617319431)) (node (lf 99517413499013) (lf 963875879145463872) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7896125284738862252062) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 936833944576983060) (lf 17114587351) (lf 17114587351))) (node (node (lf 1215988393071165446) (lf 3195173) (lf 7305739397988488773654) (lf 1215988393071165446)) (node (lf 8707709974640019669132) (lf 864785696119324716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 9371900848231422787630) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 936839992360697894) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136348821) (lf 3408215) (lf 891809489148756016) (lf 117110136348821)) (node (lf 12148170899) (lf 7895918115857467949080) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 112163608428616) (lf 14027432137) (lf 14027432137)) (node (lf 69826438291503) (lf 1153030366660919366) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165338640532) (lf 105564056191040) (lf 9076861061328427384936) (lf 101165338640532)) (node (lf 12953526455) (lf 9371720694350722990108) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 140746079297544) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896947) (lf 675621309442588680) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 9740205143286557491204) (lf 17249067233) (lf 9445408583757311688718) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 14362632278) (lf 11879637157) (lf 11879637157)) (node (lf 96718788228421268288241712) (lf 8264925065921484406828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668572) (lf 1130493676490096662) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11745222791) (lf 3359023) (lf 7674638258362913259556) (lf 11745222791)) (node (lf 97318524477583) (lf 12080775220) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 9371846808334429126708) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 891809493645049904) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3490145) (lf 1044936275599753272) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 7379508360984463310872) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085524113) (lf 117661971955796) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718383) (lf 138004279394392) (lf 17114718383) (lf 17114718383))) (node (node (lf 121506572181645) (lf 864780748853870616) (lf 121506572181645) (lf 121506572181645)) (node (lf 499763) (lf 9371765730346996776988) (lf 499763) (lf 499763)) (node (lf 778315) (lf 1130517865075179532) (lf 778315) (lf 778315)) (node (lf 16443547829) (lf 936838887815544840) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310421719) (lf 1098987168514752520) (lf 77978150488493595035746308)) (node (lf 6509813785) (lf 864780749256523806) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150015983770) (lf 8855401011470265925660) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 792718756098211854) (lf 1663131) (lf 1663131))) (node (node (lf 9887797112474035109892) (lf 3178761) (lf 828743701202665492) (lf 9887797112474035109892)) (node (lf 11745468587) (lf 1080947483117223960) (lf 11745468587) (lf 11745468587)) (node (lf 116561924391044) (lf 112161729380396) (lf 116561924391044) (lf 116561924391044)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515))) (node (node (lf 12013723795) (lf 3440955) (lf 9076734923155465437220) (lf 12013723795)) (node (lf 1369155863667154990) (lf 13691387980) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14966988999) (lf 8855401025763917086774) (lf 14966988999) (lf 14966988999)) (node (lf 15906726091) (lf 936849887965347896) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551489900690) (lf 3482023) (lf 9076861042636729712710) (lf 7896026205551489900690)) (node (lf 93696104730989123407757334) (lf 8855337958876459368472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803989) (lf 85222217662472) (lf 14832803989) (lf 14832803989)) (node (lf 111225898279995991999184976) (lf 1099008061853302892) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1409392645) (lf 140753999134904) (lf 1099008059235991560) (lf 1409392645)) (node (lf 1351717) (lf 11677491246) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 7084369466302363254814) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1107970730014720014) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835717) (lf 3277079) (lf 7674584207470803320854) (lf 112711552835717)) (node (lf 95119232770189) (lf 864777999537930270) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503777927) (lf 100067235512366) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 1071946881670430756) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3375437) (lf 1062940778773020710) (lf 117108257235091)) (node (lf 132504104607917) (lf 7526974227183351070744) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978771065127054) (lf 8265096213702441074752) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057627309) (lf 108862053744710) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5972893717) (lf 3506559) (lf 1062977062656868440) (lf 5972893717)) (node (lf 1515577) (lf 7379409283991684235292) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 127553751547912) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057856721) (lf 1153055655428358260) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4764852231) (lf 141304358887615) (lf 9445480640251838119948) (lf 4764852231)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 116558836432926) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1044920335634071572) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387275) (lf 3162407) (lf 8560181045397803286550) (lf 96216999387275)) (node (lf 26941189316623) (lf 1080958478233501740) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638077641) (lf 139649654702126) (lf 15638077641) (lf 15638077641)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309074) (lf 3211609) (lf 1044931877553242160) (lf 7822230220957885309074)) (node (lf 16308920467) (lf 6641602569237720039448) (lf 16308920467) (lf 16308920467)) (node (lf 15101206729) (lf 117661166649416) (lf 15101206729) (lf 15101206729)) (node (lf 13503584177088541540398) (lf 1044949473161969744) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 237595) (lf 116557896908867) (lf 9445840980998586548332) (lf 237595)) (node (lf 1515703) (lf 7895990175650529263644) (lf 1515703) (lf 1515703)) (node (lf 48934106505241) (lf 1130484879725854732) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880243) (lf 1044916484389896200) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1188989885655097348) (lf 17248952545) (lf 9445480641351349747726) (lf 1188989885655097348)) (node (lf 15637815463) (lf 15033720928) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151800) (lf 8855247897879028072492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1130504671606538262) (lf 843877) (lf 843877))) (node (node (lf 114908697059469) (lf 3211569) (lf 8781442902787499622436) (lf 114908697059469)) (node (lf 131403384971407) (lf 954863186225037366) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 131953475846196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 96767425839152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87421443301523) (lf 3195235) (lf 9076870042139403075640) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 8855247886883911794712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 123159664394326) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 138004682096728) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990895282651873420) (lf 1008895936929988632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 94905178124558540946620442) (lf 7896071240443822080028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 679963) (lf 1062934733606715404) (lf 679963) (lf 679963)) (node (lf 69826975260759) (lf 891803990382395400) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1335429) (lf 17249001717) (lf 1044949469739221000) (lf 1335429)) (node (lf 6510092317) (lf 10603749406) (lf 6510092317) (lf 6510092317)) (node (lf 4362575901) (lf 131951865233436) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 1130512367651176462) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3293449) (lf 8560181044298291658772) (lf 112709673787531)) (node (lf 15772016811) (lf 774704907478728732) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 1089999768121016482) (lf 1130504672546062372) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 15944596496403) (lf 3350935) (lf 1071946878650351652) (lf 15944596496403)) (node (lf 97318524526737) (lf 1080981567977685078) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730767) (lf 9372026953419035902006) (lf 16040730767) (lf 16040730767)) (node (lf 9224444023324234301610) (lf 1044936279022436408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1253401) (lf 3252619) (lf 1044949469739286608) (lf 1253401)) (node (lf 135802102669463) (lf 112160387203096) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 91269867290632) (lf 65426915254343) (lf 65426915254343)) (node (lf 111225898279995991730552880) (lf 1108015261108060268) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 11074117765) (lf 2056315) (lf 1153055653616320520) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 12080144436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 7379562407478526738462) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 738675560972320788) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046280383705464964) (lf 3440925) (lf 9445480645749396258838) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 963857191340261406) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 7896071250339426730030) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1130538757407031332) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657349) (lf 3539277) (lf 9445795906519405789222) (lf 86321931657349)) (node (lf 16174686353) (lf 8855139800492854706200) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 8265105220901695832128) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 1062958374113345606) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825410057) (lf 85771571191836) (lf 1153049056546455640) (lf 3825410057)) (node (lf 35737953542169) (lf 6715389547731715719196) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 130852286480392) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419314385) (lf 675616911396012040) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 10134610055) (lf 9445881521099197104318) (lf 936825694213242892) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 13423108168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9371810785588483047582) (lf 9371909846634584522782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510288977) (lf 1130533258775068692) (lf 6510288977) (lf 6510288977))) (node (node (lf 9731956871) (lf 3309863) (lf 1153003976569585686) (lf 9731956871)) (node (lf 25841409253391) (lf 900815592649981998) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 7527136372163099492404) (lf 1679563) (lf 1679563)) (node (lf 15638257831) (lf 1071947981182058534) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 3391835) (lf 9076861030542101807152) (lf 1237015)) (node (lf 64324987412517) (lf 8855211858086892765208) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206673) (lf 9372026963314640552008) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 1071971070926241872) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 1179715) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 7822230220953321111580) (lf 12953526453) (lf 12953526453)) (node (lf 53332287234073) (lf 747682759690207244) (lf 53332287234073) (lf 53332287234073)) (node (lf 1675403390463279188) (lf 792716001010696200) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 9597722763) (lf 1157564758318907584) (lf 9445669792535699652622) (lf 9597722763)) (node (lf 15637880997) (lf 17046986878) (lf 15637880997) (lf 15637880997)) (node (lf 581699) (lf 8855256905078282829868) (lf 581699) (lf 581699)) (node (lf 827427) (lf 1130517865746268182) (lf 827427) (lf 827427))) (node (node (lf 114358941237388) (lf 3391797) (lf 7674674287159932289060) (lf 114358941237388)) (node (lf 8781505959783715651750) (lf 954868683783176256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980237) (lf 7896071254737473241142) (lf 13758980237) (lf 13758980237)) (node (lf 15638257865) (lf 1062946279485440048) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985504407) (lf 3228009) (lf 8560226107782356140102) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 8855256894083166552088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 131956428636256) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 140754333728856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86441664369572064459407374) (lf 734173611149213724) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 9371810766343270563868) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1098963530625744908) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386390102) (lf 891809487940616200) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1204363) (lf 17249001657) (lf 129749620555784) (lf 1204363)) (node (lf 303139) (lf 1080958479508570156) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 137998239465486) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720901) (lf 3195149) (lf 9445669795834234535956) (lf 86321394720901)) (node (lf 59926672416805) (lf 864776900026302492) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 139649520484396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1130517866685792292) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3506497) (lf 9076861023945032040484) (lf 46732801155093)) (node (lf 16174686383) (lf 17046831230) (lf 16174686383) (lf 16174686383)) (node (lf 16040845511) (lf 8855337980866691924032) (lf 16040845511) (lf 16040845511)) (node (lf 13429734148749317144620) (lf 1130533261190987832) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 48929945346069) (lf 3187075) (lf 1107999865461997648) (lf 48929945346069)) (node (lf 135802505322663) (lf 8855401009271242670104) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 101165472088072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107185) (lf 1153051255569866860) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1351813) (lf 2056427) (lf 8707529812508821061644) (lf 1351813)) (node (lf 15369347237) (lf 1080963973643788342) (lf 15369347237) (lf 15369347237)) (node (lf 8523341871) (lf 8855301933377975222302) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1130500273425743892) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3408159) (lf 8707655918795945803798) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1144001176435408926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 109962840309806) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1130500274633703462) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108257235077) (lf 3375445) (lf 828759094365454384) (lf 117108257235077)) (node (lf 3691421747) (lf 6641539518842936737816) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791060552) (lf 123158187999296) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1957999) (lf 1098987171132375110) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462613) (lf 94567664214060) (lf 1153052355081388120) (lf 101715094462613)) (node (lf 106115288719541) (lf 7895981168451274506268) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 135250333057032) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8892402629997261095088) (lf 76971719622664) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13355901063) (lf 70927023743041) (lf 1152998479011446796) (lf 13355901063)) (node (lf 15503646887) (lf 13691543628) (lf 15503646887) (lf 15503646887)) (node (lf 4362543153) (lf 139648580960286) (lf 4362543153) (lf 4362543153)) (node (lf 141302345490641) (lf 1130538756333289492) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96217938911371) (lf 3391789) (lf 6494001601647080685604) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 864790094165835828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 8855301945472603127860) (lf 1663115) (lf 1663115)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650327059) (lf 3318163) (lf 8560181064089500958776) (lf 30238650327059)) (node (lf 64324987297813) (lf 7822203197156533583896) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 123158993305676) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718443) (lf 1130538760359821392) (lf 17114718443) (lf 17114718443))) (node (node (lf 1946329101) (lf 734173610880778264) (lf 1946329101) (lf 1946329101)) (node (lf 12953526425) (lf 7527091322972686172188) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210438467608) (lf 1130504670935449612) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1675403389523623988) (lf 1062931982679457800) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 13624270987) (lf 3219847) (lf 8707908115977032499214) (lf 13624270987)) (node (lf 127555161342116) (lf 774702708455473176) (lf 127555161342116) (lf 127555161342116)) (node (lf 15369609417) (lf 8265006130714777223212) (lf 15369609417) (lf 15369609417)) (node (lf 942187) (lf 1062934734277804054) (lf 942187) (lf 942187))) (node (node (lf 114361021636748) (lf 3473719) (lf 891802892078989348) (lf 114361021636748)) (node (lf 8781505959233624260750) (lf 1144019868133081152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 9371810780636921724982) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908965) (lf 1098975076504469552) (lf 1908965) (lf 1908965))) (node (node (lf 118209782161559) (lf 3195245) (lf 1062958370959065158) (lf 118209782161559)) (node (lf 31339772698647) (lf 7822284261949826400280) (lf 31339772698647) (lf 31339772698647)) (node (lf 1089988771796639890) (lf 138004682096667) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129722695761) (lf 1130534363923857512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999886538786652302) (lf 864776894858919964) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 7822338307344378200092) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1153006726154289164) (lf 1827027) (lf 1827027)) (node (lf 16577880279) (lf 101160975794184) (lf 16577880279) (lf 16577880279)))))))
set_option maxRecDepth 524288 in
private def p36821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c2ce849ea69b4c94024897b269701ac1d5c95f112d0ea61d483fb07554d2602581f502cd4a2e10f928aa67b088499e534784420e0412b92ab0de14d1646988a5932e22929a1c0150022062a9a0c01103194cfe1108255256e01aa99ec6c300a2095a99dc221020606741bf825702d6235499cc985115d0de62ab928c86eb0de41f98374a66f191425185b8a66b1884999c63d0cc94cc60bc86490b794cbe09d86290b254cb631f8668a657192c3ac8850a44f114c913419399c2104c20a8c70831f064c00d818e90a7201c429532989ae14a2993c109029515962b291ff90de19aa4c7c6210cc91cf600f809b23fd1ce639e86850e7123864c788e091cb248c47253258d821bba991c81722214c8614482e0a63f1ae4126531d8b16184298dc70d0ed14c6603b80b2a62f03840124b41889a11441324b3f96862cfc1d88b40a62b112c1d153138d061a143b4531190e619aa987c6b10a0a1cf28cdd19b232e1db48cc51ed85c220e48f652ff922e25f246fd2ff11bd4c363589216a6171b0c02a86ef261321ec4b94237843e00c41518236a60f04240a8530580ee03aa981c6450c214c0603b80b6a5ff268c4d4520783ae481c30852fd84524bee3708264a5ef17d497b52f98c7e199497bc5f90a4d4bd63108623092919b61f084728cd719b42fa866aa5e7189494652f1936224561f7892312294bbe1c592ed935623f64ce88fca5d71ad424a86290b224752974c2c105920a4405a420388a2080a973c58316d14b962cb84770d7e1bbc4b9899f124a12820f7c1d503dd4b8e1f0846aa5c3190c33252df8a0a1cca96ec07701694b6e0ed81d501694b662ba87d2a5af26844c852d584560a4401252d3a58a4a8c03652d180924a9a967c38104ad4b36024802d254d4b2e447887b90f6249496252c9803a1a5a963c6cf258b11dc24e52c3807a164a960c6050a514afe23b8055093d1f763ee88cb132726144c952bd87ee102415f52bb84521b7434b52b984ae4ade8f8888ea56b125c29452b38a4a1842958c069118f231c4d08890a55f25dc478c99711e14ab63768255255747c44b9493d92be24f2954c99f11d924e694b8938a54f11dc24e92a580d24a8e492899f111d4a8626284b71b49397679183591cb9250e4ce8942a53f1a5c41e87cd0c214a7601e8492a53710c4233529988ee126294bc99f12494a560038090975f087c11b4b2d97d22ebc1068b2ca52729f41048a84a5230164947c0610a511f2e41e87caa51b18fc33247cb8f961842945c3590d3e00cc11c528987724a1e467899f12054a16084814c817b193c22a8856817302e400980bca3ef11348fb5283889220ec3fe886910a908060eb8200a4ff190493f52818c2a174432e527f907621b4224885688eb34fc6bb885f1af1055626e883f0c961d7c42b83fd0e2d053e0a7801502a911ce23a83f108e549f601e848e90ff003c43f887c89e701ec27980b6a4f747844b05215862a485293cc45310b149de355848ca4eb01bc2ee9237112949ce3bb92718d7a1bc2937c69f046d214e2278852a4db15cc0a9526b8b12163430847738d7a1dcc37842eb80fa0bac07552698ff619cc377434d869a103a933c6270a0d49963f48830899b1334931c6d5096149861a283a4a4bf00f40a8436b807a16440a842b18d6a00fc158836b0499497691e890492a3267c4b94885910a25442ee524f8012000492783b8a4b70a6c19d52598212064242cc83b10b1495e4c28906a4ab089c01f8024a4a715cc30852518d0612542a38492a49f049c4548904a49b16042ee524b8d62140424652498d62140424a52478c4e18424a7c0090002253a454c9a11151260e4cf8982a48b142428785ad0c21490e7148e270c21490691e8974a47f1ae401f8490929f049c4a785dca47b2684463523b8b2a177291cc1db010148de4c28950a46b08f401252338a26144417d52319076099436e86e110b148be1148264a45b04240c5455b8ab619928ebc62523ad48ae0a28133004948a6097813f004907b631481ec840719340eb80e9040548760ea921ca44f20ec325876710ad489611486e304c9488e21184709143265c450521b83aa486a455c985115526064cb8980929f253c4544945934e2512910c8b512c5252e4d188de929325a44a54887910e252290fc94b12d2240290ec62b2437108c0f7494f9342253a8ecc62b23b148660bc81c890a720ec42952178e1a1cd24d2c31b242526363ca8989934a269c4c448899112263290ac42108d5484e1ef846aa4230f548ee520f88060bfa906c0ad03dd482e115822d081d480e14782c4a3fb480c58348db885e47f245ac9a311690a3643d88db0519482620a8c88a40f044410048f79236268c47b52058ade168a901c30915914806213813923a92a865438213154147fe0f781eb084e05428fec33f071547ee1e681c8a3f305040e551f783ae05dc10051f58d6a124a8f9c8c523e3267c46749219362119c446c88d124125b643d896d0d0147b68f68848a3df05ec0e451ed935a23ae4c788ea91cf269c47351eb821200928f4c1d70405479e2b98592a3cb090414048bd934e22f28f1c9af118325a446051e1934e26928efc3d323bb107c23551db884a0b028ecc1d50162475e21481ee9117222c45d41ed83aa04ec0f651d583aa07b28e9c717081218428e8c4dd0a4d) (ReplayFast.packedGroup 6 0x1b2c85792d322091b2e2cc937485cb43dc020805d00b242bc83590fd220a16647f381bd0d96443c40e911105ca00149a4865911624f842ef42e58b3206f40338899122e254c17253e98e1a1e6439b449b88ee126a9bac47726e91b2e1c186caa6eb1b3c9ba93e786fe4e429c2c055270a4e42350c6a11fcd4eae366938b0f8a1fec9d588d8a7cb20341d453e3a11643dc886837506ba2a0a9e4c05527914e169c288d8a7c3245c4a953dfa11643dc886837506ba2d9a9bad375093d4f7606488a5124d4f6e31481eaa7b3181c30085b8a7af095418792a9a552233a9eac3f505e94f4e22183a307e611aa9e8c99f11594f3e33b866f279b0dfc12b53cb8c0e16e29b4c03926d14f269bf937527154f1e0249387a70e01aa9e2c4d70a594e2e110938aa77f4efc9a9539d87020dfc9ce910ea7871c2c39053c1820605aa9dfc6d51d3e3a74013802b21161aac26584910926140c27b84b10b164c0a9dec6ab0072132c24884930a0600942bb8610a76f1a3c01253a788ee0e1c9a7939126eb4dd4495539b8d4e00e426593698a0a124298dc5ab0c21485e36392c48d43441c3509216a47706e4172c6590bbd0ab617282ad00fa0a62350c6770ce619bc35091092736443c91d90e1008e4edc87b8829220a4da488886d5274e226444b891712be132c4cd88d7096209542ca82cb0fee2104421910b0f324c6a9dbc0470702095c467899f111e01b49cac1bd220948ee9ca939b276e43f488281bd00da226444b891712be254c4cd890911e648ea9ddc17f039148ee887923b04de439a91dc6d704521a64339866f27520dec1328707059612c491d8595221a177c3fb88232222118442e830ea77313d430853b7a736443c88281bd27664eb6951806ca7371a6436988211032441487b910d037a01b444c891712a64e6c9d690fca737441441090f7037a01b433786a122124e6c870804725954e6e882882121ee06f40368899122e24b49cd90fd276b012496252cf8ffa1a5a350c6770ce619bc350910d1032209c4119105221e43dc88881bd00da226444b891712be24b44cd88d711e64ecc87e84cb276a438402392cea76b1b5c25885950ff60dec91282cb04de4e3c87353b380924dfa9d8c37b04c94ebe3258858a4eb19bc96846cb834e1b2c93a53ab922e266a4b7c9a112de1a0293ac04908ee166424f89251252267c4c2888f115e4d6290bd10724ea1a9c90b9105275643dc413910d04e2438402393a71132245c4a981b90daa4eb6265923b89624e9491d53aba20a06f40368899122e254c36a86a70e0e12c42ca85dd0bbe4e9488688230cb244429d2c58127494ea61dd826f08be439a9cdc229037a01b444b895f11e61b54353881d27364bec88882cb04de1c1c87384b108c21ffc18786970ef21c3488553998442011c9c5c6cd259d4e06386873680db01b4000806ea42f441c87e8049242e4384882936910424e2a9bec1bf24b1485e93a9107272a1b5c11490fd00921a9c88281bd00da226444b891712be24b4479937f221e2074888937d04ca09bc38182cb21ce1184185830f05361de490b910aa6fb4dfc887847727014a7636792d0a4eb441c9be910524ea4384023939921ee4e9c44889a113222084413910f221a1f143eb85810b064a7484553a78daa3a7c74e806d00d2069c0d9802726a642bc84584cb0d56124c24884b10ae6163c27b85b30c214e6602391050daa06f40368891112e26844af899111ae24249d3837f070242bc88785b727314e9e1108257077219ec366910f103244341ae87d72116160494ec4cb0d564a729cec5b7215d49d69ca9109220a1b540de939d244a09bc16590e70dfe1c1c258859524ea0004013806d1132124c48b858112a6177293ac1bd00de49d444b858112be23cc9c79111104644349d2c583253a422a9d1c0dd01f94e7688281bd0daa4e7485784cb096205fc543826f0e06439c5c7877122164e8629180fca73f07940a9539d86f644140de804500da226444b888f122e257c4cf8953121222b41dd939b221e166c2ef821102d94e6e36a880d2733132c258539784421b341c38256a72b09c487b539383ea41aa9bed37d220d4e4611086cf04ad4e3e3c18461061d4ae611081a506fe4ae40365389859e09529c0c3a1270242ba9bed10921fa44149be90e1009206e49c45369a1fa4414024910f26fe24944cf888f26d14e36495937504a94e2e87b81bd271301b49c3c899270b245c49692c6a6fb09c436b8229220a43f402490f7037a01b444c8897122e257c49688f326fe443c9c290af0742099413782cb21ce117c9be830f01fa1dc4179910aa70b43f4882938388ee4e062cc849aa6ff11dc3658597093d4df69b1881d0e0644443c18b06a6f711549bcc64f04014dde4bd86eea6ab4d5446c42b7856e0aac20745c18b8223629bac95f11ad4db6495936d0dd14dce3488768a6e31a6c37752d380ba438402f90fd0d9e3f9c25e804103724b4a9b7d36b0ddd4db64af897aa6d74a5c4b95369837201b29b3c2d104a94d9616584b3220e0a1435e86f106260b9c18f876d20d644240648073261e412a9b1c70709a1170648b892d258916fe2df85ff0b814d863558830a6bf15cc2de535d8f921ad434b535b808a4d660b5800500d54d5e1c3933ca6ab245c4be86eaa6a700b4014904aa6a3069c2cc8b8aa69f)) (q (ReplayFast.packedGroup 6 0x50061108256a79b088436193cc855b1c4415653ff85d249a29c6c221242e0b6c9c653ef8d824b2a934c05d04520e8497d48b19132245c49682e50d431b04962449d92fa266c934436b913222c49ad406fa7de3f9c882806f0b2a0dac87e82e506021b9c13f849d215e16dc0dc86a0a7f700f401246a185ca443c35f84c70d424d4648b889900d91a86172897d27fd127617284c7034e01b417284c71132245c4be94010b2a0dac87e806105ca131c44c8917093a48944be86e304524d4433786f30f12207c888449d933625f4172837b072a443c35f926882d70114a0288af02d50dae17284c708ee1b04024849f03721a821b4c6ef0d3a44341b4836a80df4fbc24e82e51fce441426383010dce09fc0309403215e0e4c9fd891711324df4845802b036601baa02c02b036601aa9fdd3fb05c9500e17284c7034e01b444c891727f725f49fd9401a21e1afc9ffc6ef0de21a743c4910d27fb209488853fb92fa0b9440d881f221a444434e87890de54fe60718024a6a30b9493986ef22161a743b0935d221912761728fe7220a0c0437390fd09a24fbc13f804905ca1b0423b84c726a2422c0d9849ca6a30b9426393f926a242bc02e839324b14fe602482e50d8211dc2638197037e1a8485793f58b32127a9f7c2e50dce0c0414253e38f121bc29b3c22126cd4efe02f84b0a75b1b0c36553ab80f618429d4c69d26494e963878610893b1a8424e539d8d5e4e563868732a5ff226497f86eca4974bfc44c51078ece49e2350c2e5097e4eb2172cfe7220e1a848828e9d1d3e0b9425993ef0daa4e54857805f096216b432286ab1622422c0d98827221a4e949df924b008e1654410910f0f8a1b3441491110e060f941f080651132245c4a9899b0bb61fdc430885d17094e563509107104e4434410910f0f8a492c3669105044201442cd83870ff626644c288d504ad05ae081819f02d54c6e2d8931aa71f140c248533b8a421842943c05f0b6e12c2925c6a1220e09c48704b6b8c4e164a4cad28707751a8635090e121ee4fbc17284b3220e3f9c02389950022017c857837f16d6443c36691050b361f5c99d910d21161aac91dc59109252dae4ca801d0022441c9f786d505ca12cc74f8e9d0d56124c248862716d616ac2d887ff0c22136434b4b6ba7de265400891071fce0b9488286ab0966124c24886271032443440e911121ee017c85781a50d4243841bf8e9f1d3a135c91d851f0cc618442c5908b06ea071c1ae8b6d0b962daa91dc0470442442c3648257119e267c4818463077526567f386a121c243dc88393ef0daa0b942598e9f1d3a12c49ca8595273a19144ca910d0fae443c2db85ab101a1aac588908b06ea071c1ae8b64962300f424984910b1e14ba4cad0f70d4243849f791071fce4efc9ca80471032443c9c58991919e267c44780648faf011c9d546a1a20a4fbc88386d505ca12cc03084b10b2a08a487b8fe7272a4efc35586a1221a4e949c7910f0f8a2654291851920d6010c03288911132223c4d08917133e26444cd88a316220324165826506f61fec33787d696234fbc17284b3220e1b5403084b10c8a08a474f8e9d00e201cc9fc4995a71e443c7f386a1220e0b9435593ef09661b5403084b10c8a43dc4ca8383215e16b49fa910727de43dc7f386a1271e26541bd826f21ce1b5417284b300c212c48878383215e16b4322822904ca1c0c88591050d5644349d293951d3e3a7428d80dd0c224ea4925923b16214ea62c781cb27c52656887910b0d8a4fbc88386d505ca12cc03084b10b2a44343e287fb132a267c4819107272a4ea29c7d10705ca3f9c35593ef00c243dc9ca84b30daa12c432282291d3e3a742db881d0b561ffc40691110d2e099426e82970e0609bc3b0852d0c221c5c873910b01ba492c3bc858f038e2a3a350d10705ca1aac9f78061277e43dc9ca84b30daa12c432282291d3e3a7441188192222443c9fd826f0a461464873906b00861a84032837b0706225c13290af12be0b2c3b085ad11e64aec308938f0fc2492c88453fba20e2064887882322220b949f7806121ee12cc36a84b10c8a3a7c885885110861c0c13790e708c21de42398d42a7f34ef482553f788c20eea350d10727de01849df939504de439c23086a0a7eb14b42fc84d727e71244961d2c324ed1a8603286a107754fc60d8835d27d925fe4d0897ea7df43f41729105097a3f9a297c4d70c2114ae29586010a5d4fb61c0928927154f8606493d7933e228a9bad2a906194d6611093d6a4771dc4884490b88be0c3a483c9a712160fba350c6a1120d22be45786a1930a2252172d1070d420104172806100be43848578fe7247620844139105221e44340d383870d9a166c3e287fb1332266c4c28917112a22c49ac523b80c243841108fe700be42bc02090f7034a0dfc9ba923aa713233c4cf888f00d94dd602f806121c23f9c87b804100b641ac85781a525721b34887881927120dfc9ba90e70d92442c3d286d5003a0b2c9f087fd0daa1d7c9f5c6ff0d2d4f860088e9f1d3a1da434284dd094e147c9efc4910926189c98e53899fce42bc87b81a5038e1c1c9ef537584420b3c91dc06d256e094a172d1070d420b9487e8fe7105220848829111221e4ecc2cb8925133e253491d53498366160c2ee46cb84424e22172d0f721fa010488282e521c2) (q (ReplayFast.packedGroup 6 0x75c0fe50f78c96441a873c6df250d02f641d80bca1c3018491250af89fa1242845c40307fa0e9224cc6c108ee4dbc24c506b8ae616e2825c16f00493f9e1a993269d3f1b9c418449d8ce21d2a164c62902a1095e3618221093a095a161c2c307ea0b2274ec5f90a59266e3ae87be92fb1ddc375495180e603224a0c5f5124b17e429448cf8d82233c4a8932492271ac49b448bb91760fbc4b4891291b3245c46c49098bee16e2467c22108ee233c4928257093e0dec2ca8190916301cc06348ad89ae141a44bc22105a21ddc956487da5561bb23fcc70d23a1170636085c08fef11641de477d8d824c2239ed38b093b4aac37742e58c8a16f2156c4d70a4d0996315873c80df3f9c172806f098e4412040c9a3128101be7f382ad21c2011c17282ad21c21b0c1328081220a3f9c3be908b00de42bc2d685b30ff20aee4bd895f112e059e0dc806c80df3f9c8828167055a438417286c300de439c0d387f70dde1bc49b8869d0ed6442488682bb26a6127403547f79fce44140d3910a8efb3f9c882808102ce099415690e105ca1b0c2ca81b3280a226448b895312fa266c9a485df0dde1bc488686730efa42bc2db910f0fee21749fe477d9fce44140408167055a438417294051132245c2ca89532692443424ec89712be235c9ab881b221d0ab6a03816684cb02042ca91051fce0b9437390fd09a211dc3608049093e24ac492895f133e25ec44793a9280a443484593250d3200f491d416781021654882806f21ce3f9c17290f7037a0ab40b38041008e011402190e1215e41ac11486e30b6e0b9c887826506f64d4424e4167a1ee0ab48828fe7037a0b9404081670efa16b42db85b3221e1afc88587f9807a0b9474f8e9d0dde4dc434c869d221244342c8849524924ee21b5c1bd22150da6114828082cf43dc15691051fce06f417280810b2a01bc873908b280a226444b891712be254c4be899b11ae177c32881670b6e16cc02f910f0d7e4e2c24e86ef26e21bc4870837b0ce644243b582290dc609943fb87f9063649e442e88772221059e0408595220a3f9c87b81bd05ca422ca02888f133e22b444b895f11ae0ab403790e7215e0dac9e6816b0206443c870837b02ce08a403092fb05ce4e4a156d10511623f9a040c06f21ce3f9c17280811212493c88786bf055a06fc084887d00be09b49be90e106f60884023825711b2245c4be836890fb0ab4172924f221e1afc4848081220a3f9c37390fd09a201249bf892b12be0f3c4bd937d0dde4ea4008869924764432156c08100de439c7f3826d21c2011c03790e705ca3f9c882908b249e443c35f94051132245c4be86ef26e24424378876b0d3a443415d904b0cee225c4af88d70102242496990fd04da438412b837b0cea22444d0887d00be00ac74f8e9d07ca06440c780230202043c088864d001e01cc835851b03f218442c682aca5a701249bf92a32809493e4848081220a0e5c927908b25a64df2927c081220a01bc8738fe705ca206c136910d21c21a7436180470dde492ca024909a15e3f9c88281a701022424870806d05ca1b0c44c8897122e257c4be88d70dde4d5c34e910f10364432484d40701011c4623b93f481030b943738281281a1df402f91051fce43dc0de82e500de439c74f8e9d04521b8c484910f0d7e0204021906b05ce148428d8265073a0e64388908b263a493a388c77d281a1b8c02f822900de439c7f38081008641ac173826507320e741bd851b0a420b94484910f0d7e441487b81bd0e22493e156910b92f6228e4af889700d90ae62818494855b0b9474f8e9d0dde4dc4378869d22121dac88682ad2762103c28082b90e711c4674f8e9d0b02493c1ae926b221902068828fe721ee06f403682e51212443c35f940d0efa017c1148fe700de439c74f8e9d112222644d08917113e25f437793710de21a6434e91090ed6443415d904b11464d4c084803d0b220094924849500e2137c270809127620a6c29087350e220202451cfe700de439c88282e521ee06f4a06877d00be1b8c25886e71212226448b910f0d7e266c4be86ef0ce64dc488486f10ed61fe434e910d22161dcc88882bb20964c3c34c888f133e228c4a98e9f1d3a422c0e581df26464ffc54993650e862a029ffc05f01ee148428d80db2762063400a9248a6470aec23e932327b61ce41968a7a8ff308a4174870d04ca1da41bd88410ff14ec63e58611022215fa987c2291082192c3fc927927610aee15d930ea64716042c6858908fa178439986510e1e21dc325861092130b94a06877d0dc608a48828fe721ee06f403790e727fe442c35e932300d91df68828fe721ee0b9437390af06d6443c3be828086d7166c1b5477d9fce441487b81bd00da0b94a0680610dc608a48828fe721ee06f403790e71d3e3a7444c8897122e257c4be890903924c8c33786bd0de6442c3b582e90a3e146497d837b281e0ee43b483530d0a1c34884877d2222205c886835d211600f498e814f02a212543159411821a1842991c899122e25f4991540f85ca2044426875f22224aec3be86b122114c762c7931ca6470b9437793710d3a4424886935d0e1a442c3b99322a81b44147f390f7116306f487e8049116201b21b5c383034a127448b836a893b1afc24e540b84420b6c12a54098d5e1ccaa03c06f04da439aa01c6e30961) (ReplayFast.packedGroup 6 0x8748ab91c905aa40c4a3b80432612223c44988f127ae0324485877b234e01c48f890631f363e5c3a086cb226a08a4030850f0a124ef23a6c74d0cf21d3aa3bd031043a455c8e482d5008600a4039947b261340c4a3b8064843b4724a47821d20c609bc89a86c92936528c84080732611528e81894a3231e144ca4491a6a94740c4a50c4bd23794a9e9539030a9071b240149482a937472413791350d9209e48b59031043a418c014948f1f363e5ca4d9485292e4ae4840918f21b6016c93191bd0b6616b40de86ab1622072c5c8549f8d4a08e2a4dc4b320620874831949b2391527641191cca937132c8c794998d8e525e01492d0a92b136438b5493868a0e9aa40d481231d497692e83b8a91f40c4023826f2269513ea278126a91706e48de421d84f245aca4591c904de44d43649031008e09d488f802d043a523c12a82db2102144c8c79471270d5246a0e888ea91f40c40168990a91b0eac0325471807251c210ed031234e0874a44c4c3237908768e4826f226a1b24818804704ea447c016827922d6469ca42908101da01dca44948b00d622444478893247a47c44618911280251a486d805701d607cc8de8657043a150c22c83b10ed6496e92d8232a91706dc8185489a0620b2c0db89a2a90f209c8e654858d92011ca41c2db00d24adc12a54818a264202a3fd475206151f603982db019151ee9f0888ea8f340c4138916b28ef06f48de5475836646f2a39c4cb092151be3638049005251bc9625471a06212cc25c945ca8df4a8c033546d83be0232a33c04d28cd51ae018829d175d51a6028837f2801519e03993fe921f250c48752af861a4abc37854658bea16f2a31c17302251ba691e86e8a8c325ec37853038ae64c0a172c57305c9507e3c5941f0dd9514e3c5877728a6469aa2fd257077951768d386ab215d516e2cc84b5093d5166210846b07fa0b12a2bd2f1108922064508880910b221449454558472447aa29c5112391514613791c6a89f22ac465544d8272109c31591d4a8971a7c3775449808e5012a23c6cf00aa0b4496353f58d8212dc9fa92c4a88b0bcc36e922ea88700940c080eaa88306a41dd4165820606740b25427a84e4a62388c0530e2150fe1e4846aa87b138439953dd809e485c16a93dca1df1e2c3ba90eea8770d141b754398bfe181c29646e992ea1ba2a1bc6050c1e14a2a1ac2d50e9550ce2c88494a863080c0c7542f8d161cca03cc71500f20a62a16c44708e150ae22392309273441c49c853ea853113c2075427a46e24a29f8d37f0b2e4fc2a12c6b10e654f3602893cca84718fc4c75421a83e1bc2943c6c1250d05860b0887ea6db4b143ba936ca83f25cca0ed297220d506e32791e8a83348dc2f054178e1a4d72a0ac1350225504e34e86eea81f1e2c37853f5924e4a5c48889730a821bb427093f4a81b43a42cd90f2a80f1aac24853ff859e4bea9fec42323a94fd634c8490a7e324a491b85dea7db11340fe538586fe4e129f3caeb02c62c0a9f1c34702254f6e1148024a79f18ac0f553b9a7ae031a379c6010cc91bc6379866f0de14ece32181fea75b1ac445651f58b2247d29d3c4db24714e4e74c8e9b0c214e4632681fea71b01349d6536f8d8609529b4c6db0961032e12a9345019544763c5877b22394d9641a87c910654d4e02792d2a58f4b1c883534f8d6212429a6c78b0f0a446a9a4c5ff0c0e14a29a3c09300494cfe4398472a65721d423953238c8647a298fc8670cd54c3e31281eaa6130b6c97dc0c9268a095296cc5ff0b254b4e88386cf059e4b1e49688d904a94ab6946863f1d394a1e962929712e61bc293cc87108e549be326845523d1003e455800e966b2e0c5a482091669493e0c68191089a48c632691e8a41b208c23951d3818221fa492d28d0c7e24924d3c6c3268d268e023933e934312fc9a648978d86225a4cfc6c327c51cf6361873c933b1b1c9c64999808e4fb24cbc2292461261641f91d292e312ec9d4496980864eb23ebc3810fad259e02393f092bf011c365495d80a24f3a4adc055274d256623b934e92af01549f34955843e49ba491c62b241908d610f82348467087c1194239843e08e20f1c1cf03c5236e1d888da83ef07440fb42538442094a24fc477093d09561108254908b20e4422484b9072212a423c839108d128623b84a0909320e44244075924601d247ac96911e924d64b48966922f25a449a4899922e2262495c95f1255041e4ce8106914f268c45348839346220a498c9a3126124364d3890c91f3269c47c493b930a2662488c9971275230e4cb88c2868726841a1489f9342227a43cc99f10f11a064b886808be725742f9490f92b217ca486c9550be523d64ad85f2914f255c2f943ef921e0fba44dc91107dd220e48683ee868723d41a14107914e041a03ac89b00e9003e441800e91032204007487990f2003a91dc6910e6948960ea93daa42f013c90b52158c4a4b828ebc0552721444625e93b2968308a45a0510f844e4c7a886c83d25b108de3518236a21320ec995510780aa4b1a882c44524290ac611382b085d7016417550fd83aa475a089c1d902251f4e41e87d2853308ac14c48519076214242ac83b10a9215e41d885683d307540f441eb83aa07aa0f8c1d503e10936113824c8e2f20fc38b4351845a0d420ffc1d703fd08160eb820483fb)))) (q (q (ReplayFast.packedGroup 6 0xb4034407580ea099c88f407580e240c4840804300ea463c1738685898a14448d342e7875625ec17383bb8ed61bc2173c07105d240c484080430d3e00b4448923d04720d4c136916b0e82473494590a900ea463c870837b12aa0a6c44a92571f363e5c288851f0a320b9c8de81bd0776116419d803d0d6a4c7424a92bb0f96140c07b42e78d0a1a4403885190a3e3e6c7cb931d0fd50b4e086857e80eb223c94b9031097e1a82038c07100ea4202038d44f00e2471c8e482d305ce447c34f86bd24e21bb43ba91a725ba4f82a27d1c900e2471c16982e7223e49c434f86bd0dda1dd48d3903100860124a40527185a640c44bd83ab289d1ba634f86bd0eee1ba4a35407580e2471c173911f0d3e0b4c03a906323921af48188123824619de014804300d10b9ea3b888f252e0b4c03891c7239251fc9388775234e19dc1739081242e463a938d477075625ec16991c900e249c48e34677a8ee223c94b8071238e47243ba8677234d51fea3b83ab12f60b4c03891c7239240c4024918f0de21dd417391a6a8ef0b4c818944fa91601b29f0c2d3206201d48318589805201a2173c4c900e2471c8e483ab12f60b4c35e86b9247e00fc27c84f109261bbc03891c71f363e5c34e91cd0b120b9a9bbc03f09254b7644792970cef0b4c8e48071238e1af428992c5231d194e022802912f60eac034458d80521af43ba84d5a5fe01a2173c50f0c210ae615c903085a740c403882b9238d01d603891c7206201d415cc4c723790406a27823880eb472403891c70d7a40c403a911f0d3e040415c8047226a0b4c13691570eee442c37642d380e201d414290310572010c8408077008e44d4114804521b601049f0918f01da0b9c870803928850ae60808071238e01d488f869f0572472435e903100d6048e1d593768203522c8184075857240c403a9081008601a403a9081239201c48e386bd111e0eaca3f898312f6455c3bb86ed0ce250d203ac075006e4f848c7822700b601dc012810125ba42a415c90311f363e5c169915705664c0498c81dd0c561d3c887811106a6436c022819b00d6048c455889485a7472403891c7206246f40d9806d075625ec9394075806e4f848c7822700b601dc01280bf25ba42a415c8083239201c48e386bd20623e6c7cb80ef01da469c8ab8775035601b41d5897b0dda1a6434e91cd00ea011486d81110e9e140c2c6849480eb472403891c70eea1af481890a9035601b41d5897b0dda19dc33a8671112624444478983112204047ca807510fd0b36134916a80eb1d2c2a085430e920b4c16684d50ca6196c423807513614b7601b822705724f848c791c900e2471c35e9031291e420403b805b004a042486d804500d20eac4bd92dd01de469c3ba86ed0d3a51dc8e652dda06200dc9f0918f044e523c840805b00ee009408490db008a0ae40348893122204349f0918f00e2471c8e48f9b1f2e144c3a791a703ce1dd42a084e125b9523e01b82b92936523c8ab549ba062010c8e48071238e1af43bb82d500d2224c1d588f112f60c34376829b0d3a443c1b691cca91f40c402182b900d251fe818804300e2471c8e4888f23e2099c89a934585b64dba15cd3e1231e01c48e391c920623e6c7cb8001004e000c016802b223e42a415c908128fe099c89a82db01924d149b7547fa39201c48e386bd2062455c16a93ff019244d44528269237a224c8b5947b837a01b215cc6b900ee016c92a810d0a3614843a7931d057151e6264890aa8ef1ae42c8836d092a02a412653e180724f82a38c19b00d54f868e49031009201c48e386bd258a4f848d39031009224b4495889912f651c4a45806aa8e301c48e39031005a00ac88f90a90d7213f424a945d8b2246f44b891cca7c340c402491c900e2471c35e877526da4f8496286990d3a00ac49391cd215224442c8854109c212529f0d031239201c48e386bd25a14db635e936c843b1aac267890a80e340c4038918f29424724038918f043a455c9f0944722694f868e48071231e1b1c818826b259a447a9b3c03d23e9242e01c90ae80e301c410e9157239240c428991a70ef6242c023913528f246f4261936700d9242e0388513234e40c4a4491c9043a455c818890b215200aca3f806500e2144c8d3877b26cd4ef6135911ea6cf224c4888891247a144c8d3805b1f363e5c35584cb24c6146c2a084e124ee48fca399303223e00e42c69063239a1a94a35490b80e2144c8d3805b20623e6c7cb933b1216009c0168029223e418c35684cb092648fc931858f09ee4c0a99dd4892061242e10e9157239201c428991a70ef640c40348893122200f42a084e1113b1aaca39474f8a364cea3a6c6c926cd01c610e9157239240c4840807122d61d348f8874f04e244d23a6c07122d61d34818821d22ae010c447889d00d20194485906300e64ef4a3f90a8a77b242c83184b30e9a1aac01e82770922447c270829d0121242e259903128fe42a401a91bd098651723a6d031005a09dc88f4071a06208748ab91c928ee418c0388027000600b488f86ad237a06f43a6888f00da12cc26190af234d1d3681882d500864f82038d47720c640c410e915723920b5402193091122223c91e91f1252e260c3a791351216463c038874d0ef209ac8e7911f10461d048e6490ba8e2485a3a7c6c912bd1d061ad949e80e3) (ReplayFast.packedGroup 6 0x23e01c938e80f301d489a903105da45ac854802b2102010c0d88065111e47c4365915700f2471c448923d04ea447c3a091cd09ce208c23191ce80f301d489a82ed22d640c48408043215200ac0d881e100ca223c8f8940106fa095416c82d70d96455c1d5897b112a495c448923d2516447c01f86b9011e469c2628079077a1bbc1a98675020a093203cd031210242a4176916b00ea44d40f08043005606c4032888f23e250043659157112248f4945911f011e469c26286b9007e0df412a82d905ae0b2c1d5897b00e21cfc7ca8f9b1f2e3e6437886ef0f0e19d434e91cf020a473412682b106c60ae40418079081e1174427889b110623844d482a5108a327a15cd08121520bb48b58075226a40c40f08043005606c4032888f23e250043659157112248f4945911f01ee023e35c803f206200ac02181b100ca225492b88911152227c079906303be01cc046808f05361384187849507620e720b2c88f27a247c4448822128d20dfc081867d04a6474c0b241e1a1520ae40f0845920620bb48b581b1005642040218065112a495c273911f061f00fc187910e89cf225492b903103620d641de439d8b0204a2187c35307790ae614d81e108b242a481882ed22d606c403a9135005642040218065112623c415c9157059e0c2a15cc32703c342a481882ed22d606c403a913500564204021830f0cde19d415c91a700ca224444783ab247a47c44bd86cb04aa50048ab82cb05ae0b641be81e106760a6c0828233223d078603890310ed61e948e384c50de1041681890a9005601d489a82ed22d6420402181b100ca225491b888f27ae224444f82211f2a3e6414d82b320c601cc048808d10fe138427184e703c2041408c8915247e17cc25980c70c7218d42ec91bc85730c3c33790a920620bb48b581b100ea44d4015908100860e749cf9157057201ac4d188910596227c91e833b053608cc88f82b320c601cca36423386b208ca15cd39f22ae42a41ce903105da45ac01590810572471c9848891111e09d491e91f1223e49c41ac82cb24b50c3e854903105da45ac0d8802b2102010c0328075226a0c3c8e386c3215240c4176916b036200ac1d5897b0d0a26848c746858d0a1bba187c30f234e4e7c8ab90a9073a40c4176916b005642049848891111e48f48f893bd059649c2984d03100864c22938c075226a40c4840804300e249c412a539fa15240c4176916b036201d489a802b2102010c0388065111e47c436592718d9e49c21cec0710f561e8c8ab839d238d0c3e854903105da45ac0d88075226a00ac840804300e201944478893075647c4478897b273e1dac18791570f4a471c36184c50dd90c3e3b58075226a4204038938d059e471c18787a108c2473a9cfd031215200ac03a913505da45ac84080430362019444791f1273e471ca2a9157059e1b2c12986cf231e46f426184cb15e609ec1d891fd04762b82a2ad03129120bb48b58075226a40c4854802b2102010c0d88065111e47c4448923d273e471c9de82cb04a64a5c883918f09962bcc13a83b128a94ef619d827505362ebc88f539fa06242a40158075226a0bb48b59081008606c403283ab12f61b0c26286ee85db42a417691c7073a455c03a91350d8640c4015908100860ae40349383875625ec37793778d3e09cc88f45458d724dda1cec075226a40c4015908100864e3446b83ab28ea0192176d03128ea40c413b911f0056420402182ec85e319542a242eda90e0b36352835f00ca231c11c4075859a471c9cf82cd238e40c4840807522ae4ef488f82ed21b606949c142eda06206dc9de911f210201c436e807522ae0b348e3839d06b242a4084805d206200b40219309112248f43a091cd112a495c1768823239e4fdc1bd922f245a064417894518c9247a29dec2cd04d6471a176c2cd238e420403a9157032e0bb486d827122d64ef49c1d0310d56010c016839d06b24c241ad90a9111e47342c8803d252e46f424984b309964e0c8c7539f84e245aa176c197059a471c818908100ea455c03886dd0452010c02e827122d60bb4917826b0596447c01680651122224c91e88f10e824734354839d06a60d64854810908be0c2c14e9063006a164401284950136054a1ced031005a010c0328891247a1d048e6889524ae208c8e7846107790bb616691c704e245ac0cb908106f60bb49de9031008600b403288950733495c1dc42ed87320e7416691c704e245aca2880710dba3e6c7cb939f081e0bb438a876904d6192c88f885506b652729cfc17107ea0d4c16691c704e245ac02e82290d5609ac88f835b06b24734854803d0b224e7c01293a709294e7e01a939ea8a7251c2cf42cd859a463c818908100ea455c0219452a91f00e424754538d0a40c4a478069075625eca2986f0a91f1a14818802d0052447c83186b928f2469c3c5948e859b46f481884bf0d82420402192cb05995146818908100861daca28949b231e12fca47d48f2379526e8de86850ed6523ea2782cda06201a4036802d037a0b3488f468580e21a14818548b805251daa40c69f28d551fe35c803f092951dea278068a8c3110c90854518e06471aa27c3ab28c14f8636084bf005a4b7634f84d485330a6420751c98e2a0a6203ad45100e2420481880752392131425f91a724e314448c751c9a062010c133911f05cf)) (q (ReplayFast.packedGroup 6 0x539e24b8530a4230c8490854e585120c1415454e38c82219c33354e18c4a521aa6fc3e50e060a12a6ec3d9039552f626f94bca9b7098c98a47278e5a1c9c34b54d9886a211aa6bc86f29ab1554335543f888650fa99fc3e3267d4c2643893088f1f1e3c62154d3a152168aa68c3c708d5533e2b086230cc9530605094c0a99b0a3c18b80dd0ece114c17d54cb90b65222a64c20917f5531e06e92aca98b08ec1b754c38e862122a60c095004952fe4339488a97b034491c54bb865208ec13d54b98d62124aa5bc2111aa152d612e83a28f1f1e3c1088d510f1e08245848b2d17f51e3e3c78d20a9674bb44234d4990de3522a58c0a901fd52be0a08592a95b189487e91d5006a02640958024a4db004400d863d0b7649b40e1549b8d6a1242a43c63f0aaa1992596c429165951d62bb8112a8b3035417a4d498ad619aa596c62521011e3e2108b2d1a920cb43c7844924254dde1c481f505b91e3e3c78d589a932cb43c78d48a3a718949c7510587be07226a4cb0b089221a421083e308dd1e3e59694872936474ca3a9105197e11cc42d863b08821d0c42489ad135e222449a8d5104164ddc5fd878f0e3251640528b088f1f10840f684731aa211ac22183fd10b644143b58b091a8e352405285390c2e516415f878f0cba1acc37385c50e66353c34581c9050605f4917537784164ddaa55c13906e552a611d8370a3a70f8c596431588420c548e954a78ae616eaa4dcb2d293621c46aa54a59aa2082c5fd54a389561a5aa50c32f293f21c4a4ec3e308e5526e1f18473065e0cb458354898aae19aa996c5572659521e596887307c611cca3ac32d161151b60a08372a8bb18841bc545580b200929efc74313194ef62bf81e69fdf1a1c7f7539f8c4a21cc9c7c63f0ccd2cb65968b90a70721c4238533b926a1972596c197040e083c596933b16114dde8ec8bfaa677354499d908117f54cee3128bfaa6130f5c23952cd889230de4348470968b017c916498d931a2122596c42108522cb461b821304122d1261bcb7b040e30da959c64323ed4a9e47582dea3d720e43fa833f23d54a8e22183cb08dd455e2289156a4e30ddc92ec4030581496e0a391d4a3eb42a442551eba5e2212a8eec32123a7111423851cf888a0bea8e6c62527f9471e3fa8846a37b21cc89a51a78c7a199a8c7c4190c36022c8b5c12103c5455e06c9322a26b1884333511f87be436e1998472a16b036417d50a9929226ba840c0a503dd418e1498732a06300f49a74fef8d221cca7edc443077e47727eac44103ee211c0ab87ed074d3e6e12c82f49f33189490d4f958c4a07ba588c443079211ba48ac915162201540298fd4962324547f780511fb524560228047009242d2427c047097a1b3c03592a3093d17ce3a0835b24b90ac6021806483cf00d40a981d503ce1842058c6ab162101d602b91ea80e317cc058807500e240c47cd8f970a4a14741588027005a00ac88f90a90d5a4f7a158c84f00e201d4291918f2062145c8d384b9056201a2427c07100ea17cc291918f2062145c8d384b9056202c4448888f247a4a5c88392c5226a19bc137826b04e2455c88f916b28d600b43a0823920c647341ac90a9006a47d2342c10924a919d636782548be71c1c058430fa56251aa158c07100ea0ac481840b180ea01c481880b10563012415840b180ea01c405882b08217042c1a840b1a38e1b0481884bf0be6009c01590a90052418c962830f223e1ae481891c7097e1b04496892b113225ec33a83650d0a5174058947e8d0b40c40cb806c8ceb0c3c88f86b9238e01d40388f9b1f2e504c8e6836d0b220934a3f82b301620a0c02c867481630934058814e8ceb01dc1138025021a04bca3f850309ee4aca2f9d031238e12fc36092a68bb30164a2244e78d3e00b4448888f247a47c44aa823926de106414482d8861f40c48e3830f231e12fc36092cc873b00b49589480861f01d4291807085db192410042d98d86011c9b79401067e10dc17088eb11350ae6361869f0f161bb2158c523231d07860d8938682471b0c377407580ea46f2082c69f005a1b0c0218891111e48f48f88955047225a49b79401067e106416b82d900f3241c46e82a880eb04148318079238e08748d3933b00e901e681884c700eb01d40b3903080eb01d489a90312102010c44783ab23e225ec03c91c70d86131c4b481232802455c9bb82b122d501e64479297020a418c03c803d00ea44d40388f9b1f2e1aac10e91a72676441c8c784cb28e6124c27b851f2639048e1d5897b00ea44d481886c3098e1bba082c079007a01d489a9081206204148e386c303c247d48e6869d237a131c09141e180ea44d48188105238e1b0c84084b30cee223c8f8804328020eac4bd82b103c245aa158c075226a1b0c03c803d06fe436c37781090d321a7c34e911f239a0db42c8824d28fe47640a941e180ea44d48189081020a471c3618677111e47c44af938322ad0416818802900ea44d48de8105231e1b3c0b2c4bd25a104163558079007a51cc26b80790d5600f426584930b1e51cc0388083011f1444283407980ea44d48189081008601c47cd8f97215200ac176916b03620784032888f112a05949eb925721b601e436786c3231e471c02f86ab09964da4288851f0a3216b4308808f20c603e403980c904a209d41dc8359223d) (q (ReplayFast.packedGroup 6 0x2324478830d0ee21e146f98f570a263cec024830f097a3db243dc0270c1e18142fe860b143e374c7578771061a23bc479889f075600f471b87c300ca001c0248091272613a4289806e8f8707640eb81970362066c74a8e650e8f0e4c0c5471f811e0fdc20482c52ac2287c4de87710e3e364c3a3887b1d191d1eab0871f0e8e364c1fb8409058a023c4de8771143e009c3e1922f12fe09c474a8a1b112623c422f83109437286c03681bd1d41286e50f80270c1e18142fe860b0966261415880651c0e012402293931cca144ca01817f0a0e01bc2748b52930b06c44c2497f804e364c1428ea507263994022897f00ca066c4c2c03d1c6d25fe35e869b0ee21c2c30786050bfa182c4488893075625fc478897b0e422eec37684e91c0e12fc037851327251f0e35d86e30dae3a6475280490d3612fc26a471f8e8e0fdc20482c5011e55844de870b143e1dc435182371192260438f474787ee1024162808f2ac226f450f85fd0c0a183c3058985004e374c6c186a3175e23148f887471bae011c3a647478e161dc46e986a3004e2ebc91e8975118a4aa46f586d704e248bc6ee8dd3043e005c1fb8405007a1aac6e6836f0d2e0d643e18a1b18c225b436287471bf6204463952a98d7a1bb42638de8a48701140cd93c097770b5418649bd943e3abc6f980270c1e17f411b88cd075600f46db8e59143a141c7ab84e91379287630786050bfa182c0d582b100ca490c02485131e7526f60ea81df177521ee16886c9008e0c349548254811f07640ed9255011e0fdc20482c503b20ffc0ed887b137a28749ed82f6943b287c0ec81db2aaa554c50e8f8b05a24f6c7694a1daaaa28740ec81db09d25574aad8f5705a24f6c763555d83b2076c9ed9550aab707640ed81d701d6154c01286890921554eaaa81d903b637cc16893db1bad287eaad95531bdd26f643d808f07ee1024162860f03b20ffc2fe81db0a0e009411482f7143e5544aaa955b137a37baaadc29d05423aa2aa8d55105aa0b3c76b55518c1e18142fe860b1c160b449214a1f83b6075c50f487b811e0fdc20482c50c1e07641ff85fd03b6075c77b8ddb1df63a4443d82a30a0e009411482f71d7a555416d8e0f143f1534075408f87ee1024162860f03b217f40ed808f1dee376cab08e91054621ec283955d004921ee74882a303b2076c50e84e91dd6009411486890922133c13f408f83b2076c92a83ff07ee1024162955b10f60bd4aaf81d903b626f40478024937b375c6e58dd3059e0a7caaa408f87ee1024162955f0542023caae82a10d1226f42a98490811f21ecaad86890c1e1814047852890f7557c1fb8409058a556c30785fd0a2e141c291851703b2076c50f82a1143a13a492a8ec71e56009403786cf00aa1a2411b8491118a12cc43d4a1f8a2e07640ed8de50f0a55846e9829f004a1a54344868f0d26287caa88490aac307640ed9254943b07640ed8a1d0049557e1fb8409058a556c0ec81db1da600941138689011e3cdc3678def044e3aa401886892abe124425992d11b65557e6f782271d520a7430785fd0a0e55762a689bc811f183c2fe955d011e1242aaec4cb04fd556e0ec81db27b5556636092d0aaaf48f44ba86eaaaab07640ed8a190049554e14f8dd2910b165c442937eaaa31c1413f8227004a091434b472b8e4a1cac34b4713907e1c4c308554f845608a417a554d8c5201fc03b861107f207baaa5c217043229eaaa4c183030e0092aa3c6331072073c30c88a6aa8b0db4a955543852a0beaaa0c44d0c920624100553f8c6218cc69e553d889a05dc0fe553b8c9205e40ff55398c9205e41005537889a06140fe46018c0e18042de55358a964f12a99ca9f04162aba9c0c79d2701532606b84ad0a5552de18e80fca3c711048f1478f8f1e310ca6494b6a9bf0cdca6f54b7a96e3482a98c807089e54be3258854aa3f1054181951ea8b30fd41f8825b28b154b619b80fe8d5f1abc39a86910fd554ae35b824caa5317b42c342fd900a191c42a42f985fa0ff417c55278c8a05cc2de552582764892a7ec42729f9548e43288052211548640290f6aa3f0a24154551d83c6546e04180f6aa33055c05f81f6aa2f05f40e455158c4a4802a88c9ab108d53263c78c4329921894a885513814e07aaa88c379161153c618e80ef05f55326a648d20a9ab1124436950690eb21d4a6a478fa9e21e3ca88532b866a4caaa86c3df2a1954461ef950d1aa9543e2bd8112aa1b0cd493c49a5888a2692a85c445084654261f19508a9d70f8ca75478f8f1e2c22a84c87308dd541e20f83d508dd541618282890e3a022c1545503a1ce500c1d254a58e86351e220863b109132fe32086668f1f53c4621878f26e6351ca5283e3084653fc65f550189be48e2a7fc445064211aa6a3d0db10d2351aa7ec13903d1351ea5294e91ab210f431d8d47191153ee29c898c9a8f35446a3885d0e3a14e49ef537390e65222908c44524211a363469372a9f318941bc54f7851201e2a79c39300ba48b29efc30527bd4bb6976884aa3c7478c0fb54f1988653c443994f2a9eb241c46e82a6a9e72e441078d50a9e3436c584532d8c4a4cb29bbc3d708dd436e1f090da913710e40e883ef113623f44759376a9df21c495145e789de179c32e54ed87ea0fc41f9825905ee21341d254eb884611baa74c0a72439) (ReplayFast.packedGroup 6 0x1bc713c4fb27011d1e01481d903ae01b40348197037a069c0238e951cca1d1c746473780520a74a40839d0dd22324466923d000e012445083ab12ea024437884e10ed61e2c39b8e270e1a3cea7d3cfa70dba1b6476e4fa79f4e1b8476b52ff8092127a713ce271bca3d5c33b85231c31389e28885131be619dc7134ee586da054a71ecda30f1614446d34c818e1a4aea047c08f1de63bbc71e8ee51b36131c0de806d11220eac91e897b03b2076c92a8c811d22009434f82290dde1b0c75e427d844e08a413e52a98aa603fa785c4a30f1d38f61f28eef011e3bcc04281d903ae38f40c6818b06f60e4c1cb8ebd25523c2c7218257008e366a954c60b03ae4aa499b878e9c7b07640ed8e3d25fe00941148ebca5ff023c12792c383b2076c92a827ea55312cc2608f3f9dd631ae3588c6a9c7b3bbc0478e3c9e17131c6cd4e3d9de639b46cd8045098e390c013803f007a3a4471e940511220eac91e897b04720d7c77f8e1110363c0a721c69f007e3a42708c6bf0ddd320601f803d1d224a2c71e4c6b89f61242047c1d903b6023c635802498e70124636c1bd00d531ae042822707ee102415f86930d4e1c0c39a4c61942608245244bb58f324e52345c68b0e75023e0428ddb08120fdc01f82bf011d286e36784b925a1023e01e8e3d1b363bbc0d98a1b011d287e2cb884e9437366c35384b30902132c773946f27d23bea047cd9b011e1ebe3d7872389f61ce2047ceef1dd6130c3c14085811e021477b87231bb526163b686ea8e4700f471e8d9b007e3a440138eef03661c8c25e84c31dce3bac2898e0f008608dc3d1c8c700c91c8e6cd803d1c7a3bbc0d9803f1d221e8c11b4085811e0214391478383ae1e3a391c027007e00f450f8ea91b66394c39187831ed125fe022819b00c91e0e0d9806d056212f42618e251e6e144c7a947239bde224491e8baf290208cc3528f791e36209c7c7411780e60242042c3f708120b140428d830542183c2fe81170a0e369c38fc4e90f05045e1fb8409058a023c38f80851b060a840ea803d1b16077c54b851701e9021638f80850e4637840ec81db0a2249540428de50f0a1c8c6f0871f011e009c1fb8409058a075450f8dd30d46045c46488cd11e20eac18885231b9603e41588213152d1c8e042808f0e4612f46f44723804e01240348891247a55846e986a3022f287c5d78dd2810b1c7c0478027010a1c8c4bf811709aa145c71044d580921e0434d84bf0d82135208bc04908ee0a840138073130a00fc01e8ea51c9e087c11b88c51192233443c88a10756023408b8064930b1e0434d84bf0d824bfc33b497f804e14441508f330f0225fc44888d111de0c34165803d1c86145c70a938d05623b0c0cd81b10dba48bc73883931e1525fe30781d90c0a17f430581db247a08dc92a93928e470214150871f011e009c1fb8409058a183c2fe85070e4625fc2748f4f1e5600fc037821f2902231446683ab0a4603e470c8043130a0ac24bfc60f0bfa141c15083f708120b143c147c3898a148c79947a391462332391c60f0bfa141c04282a1011e0fdc20482c50e461e0e07f8aca8e4701242748f4f007e1e049f0806e810b0a8438f808f004e0fdc20482c50c1e07542fe84050f8608bc10f86a328d6231446683ab12fe1e0c283872308ee0124187806509723d6c01e83771c8e0d7c5da8c6b010a045c43c47238c1e17f428386a328d623341d588c911422604462821f0542009c1fb8409058a1e8c032898501f2148c795878509d21c8a4c2c02703aa2b2c54b89bf09d2021401e8879022e391a3d1c007008602442748a1a8f071f0c351946b119a0eac38f808f004e14443c1830f0cee012428b8e148f071e8c1fb897f0d4651ac46683ab0542009c20482c5130a012425e8065007a1e0c7258f75036220a4789498587ee0a8420482c51e7e08bc1fb85fd080a182c797803d06ee390c2c9835f0b0631b24bfc6a328d623341d588c911420a8401383f708120b141ff89850122001c039830f00ca31843d18823104e11b44bf84bd037a3c2c2918e1092ff3c4c4bf8f7498c30a841fb8409058a183c2fe8507159603e42918b5396a63cac2618f2e96a712e425e8f4a930b1a8c01383f708120b14274803d130a12cc26784cb061e0124795498589d21a8ca3588cd07560a844c28e471e9606cc03682b1097a286e70c85231e552616270927707ee0ffc3d18823104e1fa42368c71130a3c9c3c1c783193526164bf83591cc125fe3c1846119011f0e38f808f03b2076c3e1925505420fdc20482c50bfa182c13d882712fe138438392c292ff25fc3d1803d1c6e0f944148ea11d7206cc3c18b5692ff183c2fe8507191d1f0e5a9871f0542023c01383f708120b142fe860b04d6286c703897f0f8601cc4c28891113e0244270803d0d56133c93b92bb0fc2164a50dc5d91436224c28b8523122201bc74c878509d212e42a047c396a61c7c368808f07ee102416287c30ec248ba4c2c027130a0ac23e1c37b1436225492b803d1c6e1f0c1dc93f706ba3ae44118eb296a709ac1388e9492ff0fdc20482c50c1e17f428380f900de13a4565487b8fc60dca38fc71f0596023c43d8db712fe360a4ded23d11dd25fe3b882a1061a23bc91e823711e700fc6c9487b88120ffc38f82f705f60b2c04780272ac2287c43d86a3175e))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c16885171b6d0c2e6c380591b3636bc14180d706150eb66c78d971b4618141ff84050c1636fc1d685c30b3a0e1c654430b9b0e01646cb804100b6368c367825511a623c454b8db311a248f4a408d930d66015c6c7801103aa0c2c14d824d07b20d946c581df033229ea185cd8700b2365c020805b1b461b3c12a88d311e2015c6c781d503ae0c2c22c88ef047626fc54a821704262ae453e926d156e2ab62cc8daa937f082410683e514f5003e007812691e7023c4798da300be363c6cd80611b2e0b3c1ff80bf08120bd44df4a9785421e0418648f391e636aa4dfc0bf03ae03d40fa8aac91e702fc04780f5137e01744798d96937f125c302860b03ae363c2dd81f50b322ada479c08f1b361b3c6c1807300824ffa427c1a70b32213a477c1d503ae2b1c5558209152d23b6a998af89103183c30285fd0c16378414e93928dd338841678ece893b3a349c68ea484671a4c39d416b8c1e125c960416588120ffc0ed81d701d6148c17b4119892e4e02047c1650232183c302852702ca046404786e902d6021420481d907ee076c5dd86a704650c463bd854084671c343cc873482d737ac6d78f4f1e66012425c802903b2076c92a8ea524ea0c3a08cc1650dd2023c0ec81db093a08a40128027062237ac6d78f4f02323df43bd9255007a3a94727829d0f5e3d940d9806d1122224c91e88f104660c3478b82cb21c20dec1c983951cf63e142cd816a8f5f130c7b24119810a1c3437483111bd6076c0ec849d045200940b2808f08120fdc3589255057e3a9410f829d0e7600f47278daf1bd6009c0ea84e10912148c07c8e21159a2a5c4df804300e6045c08c888086231274042840907ee1a9c188870d0f3209ac15f87348e9320341d3431189960c443c1454383620d645b34311811e0594042849d07ee10240ed81d924aa0afc18887490c0a183c265852d2806076c0ec8229004a00f492a802707ee10142a1806f1c8e0a747a581b30f5e09c41b78f0f06b22b0c5a780dd02fe43823d7cf4b036618143058e750b7a011416688191eb5150e265940303b607641148025007a49541fb84050986150c870827106de3a847258f13053a06c41ac8b4f02fe071a2a1c0dd1eda076c0ec92550ef6150c14e8ea08a871c0c567431183b607641148025007a49540138d831b4e36dc479877b053a362c1fb840504e2367c1b7823306b2232463788f10f5a0c442308dc4893b059404781d903b6150c6c18da71b2e1ebc6db82d10d921dec92a8d9300620a7418688ef11da48f44c1849d175d210e35384050c161c3434b882710421f4a2a1c8430a86375c023808f03b2076c92a87af1ba637cc50ec069256e1d32421c54302ca1d266f284c31bd1150e0b285430f5e1d247ab84c31ed91ebe1fb840903b6076492a82bf25860594047808507fe1e6429180f905ea09ec1f08ada8e9310240ed81650c1e18141ff81d70e7e0bdc72c852c8ce3011c4c8874c8a87023c0b292c3010a10240ec83f70c0a0ffc0ed925509960afc3d78543008e01147638ed71d1a39a43bd829d21ce321c42c8edd0f5a322c4218ee08a87076c0ec9255005201a44478893130623c44888a1d1d8e3b5c746877b053a0c3c2a18311190e19c433787ad0e9221847704a1d805201a444791f103b6076492a874d1d5e0c3c352827b104e3e8a3d7c4cb0f32148c07c827b07c247f20b2c1650dd21ebc0478deb143a3df420481d907ee0ffc0ed851305f6388416a9255057e3a9414e80f51581059637487af1e661ba43d78daf143a3df43638deb005205947b253dd9bae3b5c76193271c151ebe0ed81d907ee10243d78bbb97760afa3d7c7af010947f68fe8af295b72b6c9ee8ac7060a2bea9eec303060e2b3a56dcac115b60c2456a53db809a4ffa6e9c02d0052374a50ec085143a1cda952c03b2a8948d602492a522212eee1139234943b0fdc2049561057d1ba6042840903b20fdc0ed8a1d0dd2495415f87368dd3021450e870d0dd2023c20481d907ee076c3589255057e2eec6c18d931b4e0a740189481096e23246d188a10a46361c08b84e10e752eee70e86e8943b07640ed9255143a1ba404781db03ae38746c18db71b261ddc14e9481119223c45dd830d1b0e0b2c72cc0ff01d5387626384c51e95287637484b3011e0214ab093db098e12fc6f480291c4e3874757948109f640c44668e590756287270ec5130eee3a8470e829d290226f45dd4e278c1e18142fe860b2726389c79d53dbaac2023c6c18db71b26389e3bb86bd0d3e555ca4047479122019239bc6b11c4d1ba639b8de903b2076c92a808f0e8e1cdc9ed86e927ba1cdc75046e98dce183c30285fd0c164e4c1ce86e9008e010c0228f3b1d863854738944507260a129eec39d0dd2010c7b685231c390eee4bd83baa7b700a4aac53c180924f829c0c60f0c0a149a44bc055112d4c9e03993dc9c7b148c07c47479b06023c0ec81db0e8d1cde04781d903b61cdc6c18747a4aa364ca4086e9247a36dc4ba81db03b249546c9869f0de24c9471e4737811e021420481d907ee07540ed9255057e1cdc6e9869f005a1d1c4ba897b247a0eac11c806d06a6065c0d381b31ba2373474ac03d264d1d1e0ed81d924aa374c34f86f124e64c943c58df31bc214446f247378d621cdc0ed81d924aa1ac43a383ab12f61bc4939878b1d5e) (ReplayFast.packedGroup 6 0xd9478d41cd9b6600a40e68e53007a04147a980851b6600a40e68e53099e3de434f84c91e6e3da425981d5073a3e3c4b889750ca6268491e8e7f032e3f9c11c439d839a394c0828f53010a36cc2678f790d3e132479b81d903aa16440a68197134107360828f53010a36cc2678f790d3e132479b8f6903662682042c0850f060e74712805b03990406352835f02010e763c18085073a39fc02f81cc873b021400881051ea60e746d9802d00523aa46f786b9215d0e760428041020a3d4c1ce82511bde01cc0fa8db309ce4ee444744e7810a0104458439d873a021400881051ea621e427348b180ca069c7b44879843a42bc07986b904fd139e04280411b660684032888f27ae07d44588dee873b1e0c0428061039b073479b42b9805219dc03982b1818a223a129c2cf034a0dfc15892b704a502160428f7903ae36cc3c784c71ed1094601c84fd25b502160828f53043a04147a98def010a094479b85130a2238947c580731b66010c13788791da509460eb878f039b36cc25e8f68820b09446f78039057238941ce8ea91afa07346d9802d0086139c2c68ed312d23c6c56180691122223c082923d23e23de43a0938b1f1e20647cb49699b662a5c1288def0072139c2c68ed31b6625a415c8e2500860e74754802d1afa0734034810504f23de2273c2b909cd25a615c839d04a237bc299840907ee0b0407e80b28b1b07640ed822900c20092273c6050c1e14cc29443ada5622eba15cc3ad04a237bc15c8ef701da02cc0ed81d700b60c4c07542b983b2076c6d983ad00b6139c01282291da62a5c023839d1d5200b40eb878f00d2132c1d58f7912f60ae2273c251007237ba1d6c2511bde07640ed8f37075a3b4c114805900720092059c1d503b600e405943ad873a3aa46d9802d14350e760ec81db24aa2b0c1ce8ed309ce3cdc1d68e7f0b1a36cc77b9107125a2264139806d036e3c6a1d6c4e70a66183c302852904a237bc01b81d503b60eb477b80ed056602ca1d6cdb302ae0e7476984e71e6e0104561853303ae0eb44ad8f97137e25a43c749bf834201b24b4c39d1da6139c79b8ac30d9e223c1d5929712f626fc7bc881b0f161bb434e8f8e8b1b139c79b8ac3073a3b4c02b93531c49139e02f805b1b6601047128e7f15860e7476982511bde00dc2738f790d864ae478d82731dee0b3c4b4878b11a6235c47883ab061a01a414d802b221e0d9472944e79cfe3894769840907fe1014265827504ee3bdc17a8f1b07460b3c1bf8ca4873b14cc3078605252209446f78037044e07640ed802484a3020c1288e25073a139c769805904ce0212273c39d1b66094471285330106139c7bc858d04ea02122c6c047049e016c02b82770759139e1ce82511c4a14cc30785fd0106141c0ec81db0dce495491f805b09a10e766d9802904a235f40e68ea9156e3de4262869f158a3b4c023858d00d20e742734ac59d5236cc55b8f79098a0944712808303b2076c1148059010a09b478d81b700da224491e928b27f6394a55bc2511c4a020c55b8ed304de01640474ab7956e2b0e54b8db2956f36cc023802903ae01a444792970f1e26fe26591071e6d19f6023806884a336cc05f85330c1e020c30282510cfa4a3c047467d8cfa3c6c128802903b2075454b826704de19dc7548f7911221a7c91e82390e824a2c1a98f8f1ca600f42c881528cfb09b4128ca970cee4adc03980431da626fc73f8221005219dc448888f07564a5c062897b220e0b3c79b8ef704a2500499e867d1ef221fc0818e530a66183c2fe80830a0e1aac01e947284a30dfc12883871e3601c44108f7904e6512c75449bf9da6010c54b8677111e4a5c8838f37156e47c4a00837b137d2ade36186cd1ef23e5c556c4cb21cd2a5e2618f68937f223c94b81d903ae441c79b805f1e16065243cc2db0d924bea062c22127ae47c412a8253018a19f40af88788f8712e43e148ef8d361bb2476c1d503ae23bc0ea81d711d926f677984bf1dcd24764f38207141d23ce470891c91df23bc54a8211154923be10b82091571210ea4089bd0619128625c949888c311846ff43ad9da639fc79b8f1b1ea61b3c25c92b886170c2c381808f11e6361c02c8d9700ae363c18584a104ee367c1bf8d831b360eb46d982a107ee1024162840507fe0e8c56280d518c631dc183846b18e9128604788f31b0e016418583ad1b66360c02d8da31b2e015c6c78d9304f608dc46291f123ae0e1c4108dbe875b0c2c04788f31b0e016c02c8d9700ae366c20483ff11de12846db82f705a21de41d6881d1b891286185808f11e6361c42180571b1e01646cb805b1b46367c4ab88d712561b3c0208aad094123be185808f11e6361c02d8da300b2365c36780571b1e360c6cd80410c0a0ffc202860b11de0a746c982771b3e0e8c1bf89bf0f3236ac2dd85991a1d26fe6cb8d9b08120ffc6db82f705a24d6465684610f5a3712421c01d0da2210a477c30b011e23cc6c380571b1e01646cb805b1b46366c02086050c161c7c6db87991b5616ec2cc80d7162d1c7e16893750e990c2e04788f31b0e016c6d180591b2e1b3c02b8d8f1b06366c00e8daf06160b446db88ef1b4e12dc4ad8dbf0db21c7c386935d1b761a74a0f471f91de369c6cd8d830c1e10241fb85fd058a36cc28382a10e3d23be04788f31b0e01646cb8d9b1b06)) (q (ReplayFast.packedGroup 6 0x23b402481d503b61cdc28280bb05360af47488069112248f493a8bae937b021444b806312a3133c63548ed896612e479f4161912e02140b08eef09861ebc77541619dde23b402d8e0f112e163402f8e6d1d7a011c11081d7034e249c6ed806d005201cca4188911df6144407c84ad094e2c0c55889cd02c1249e031939b010923b603180852736023a44bc0110072023a43cd34b1199203e10b82111641047e1058b2a823b1b3c96340b5816a2a0c08e8a9a816b048408f8a7a80c7021403180b50966244a05ac0b500c63bcc04281d903aa076c01c8505122602ec96d829b057a3a94016880f1d9e08a42c680251e66010402c805d00d2388473d8891111e48f494b8baf242e25643528f7d1f0a3e9c4de480f805a011c0348891111e48f48f88baf0e9a19bc7be895f1c4203bc29184d08f8700e42c6449d8d6251e205ac0630072018c0428505016a1634031808503aa076c05d82bd04fd02d603180850f86225c013802d0056203c05a8533110102d604281d503b6141405a80bb057a38dc35884950b223a8443c8eb3093a4aac4b84897912e00e4aac808503aa076c79584ff073a03bc05d8e1505360af40218e9900d2231c4aa48978a660214440c4d1122520463c593c08f8702140ea81db1dce012439b806911220eac91e897b0f86141405d8e4326491f0e042829b057a2554748473783aa076c39b40b58a0a07540ed87c3016a02ec07782bd00dd203e30781d50c0a17f430581db09ce4e4a3e1c1d503b6139c7034737804e00b474884e7857a0ae628280ba80c7021404780410572018c02c80570f86139c39b880f1bae3b0c73480290d8201a444792970e223b2a407c08f00c601643e180850572139c39b805700821b0c40780291bb637846e888811be6225c95c869d1bba206c6fb480f8d86023c0208069111e47c49b7880f05a24b44773480f8d864b4479d4737811e01047798deb1d9e3df40148a1c89cf1cdc27388ed1e65139e25f84e68f87018c28b808f00c6016415c87c3101e3ccc6f58ecf00524a72407c2b900c620443e180850e1a023c020880f0d824b449628029124e1ac46ed8de512221e2ca1e8540901f0ae404780411dce3cac3c5880e8f871f0c7a784bf1e5522066f58dd11bae37ec25f895a902302143ce876b011e0ae402081d7101e20440148deb097e13443c74811811e010415c806300b21dac042879d101e2544476929d1d9d203e7998de11e56032601484c528ed018e15c808f00820214307860511021acc0318f331dce38546f0807309ce19dc44791f127ae4e34761805d1ce2031c06482cb05aa3cec38686dd25760974408870d0082183c302860b0a52203c39985c30a9a151c9f344e7898a3cac25989be80c7023c0208063097e1b0450d805d292e1b0425f8dcb2596139a50dc4bf011e01044a880291bb6372c9698dd692a31b0425f92d080c7023c0208ef31bd6388401488ed00d2223c8f880631cf6017476786cf12bd018e0428ef31c4237ac04788ed264e3df43868041005201a444793d7252e01cc44086b30572183c302815712b2018c7c286dd25762544165880f10231e74294480f8e1a183c30287690e6614a42a38811101e15349f380c6909b1c34426879b0ed125464768041005201a444793d712a1220615c808f008202146e9873700d2224491e8a1b11012a5e12d82f491033ccc773888112aa3a6250dcdd3010a0ae439b9559011e09fc130805d0082374c04282b90e6e01a44479297003a3bcc7528deb1c4239ec187932712b21a947be8f85137b505c7c04737a57a26f44768f331bc2131479587371c4d23b625f84bd1ec91f2670392171d5d0ae60478061057209fa3d7c4c918d50ae604282b90dd313244df42b9811e0184141805b01f2286c15c8e1d0f5e3d3a15cc05b00be018402087c91bd639ec7108ecf0dd20ae23e4c04100c2017c02d82b10c1e18143e4852c8563386473a8de51d8e139c0148073059e0ac23e4c01d010a1c3435986db0d2e016c02f806100821e2c4768e0b1c0a372c361802900d2223c1d591f112f64d5c3768e2f0d3a1f2471548ed80be018430285fd03ae139c44791f1271a39a40fa81a114fa19941ef88ec89cf01b433b84e694370ffc047805b0812018417a805f003a021475e8e0f1de6376c7368eeb0d8600a426294850cee3bec44783ab0e1a1b6c8f8897b26ae3c0c9ae8eff0d3a1bb43b587870ed2213478349bf89f648fa4b4c7330a8e14a2494d3dd1d7922c62c1835d16d121e63588ea1098e08a430781d90c0a17f430581db007a1634012939300ba1b0473281a70b321c444949237249a52e424a865389f61342273c1a11ba10e7627f92da839b4a4c53d414b837201aa082c4b300d1021604284b3020a3d4c20481d907ee07540ed84cf09923de479b8f691b661b040a58def09fa094401c80bb01de03cc7128ef7058206e492a806d111e47c494b938d0e223b4c02e8e7e829704147a980851b663da40a58e530366073475481db03b2495401484c91e6e01242678f790d8212cc0eb806b111e47c494b92ff0e22165473f805700ba3894769938d23ae3bdc1bd82730396063a0a5c1cd1d5200fc0828f53010a36cc01484c91e6e01247b484cf1ef212cc0ec81d5029601ac1d5897b12e23e3c2c88ee4829700fc6d98f6903b207540cb81bd0296) (q (ReplayFast.packedGroup 6 0x25626ddc243050936de20182c69017200440586969b671d4c3ab86969b3f109c8ea4d9b84760a126cbc6450a59364e21f93de859b00cc166492990be24a21dec0330779076e25b81da84a7011c12948ef8d8623ba6c7c1d52a9917962f2952898db011c6364c73897a31ca6c5c4bd2469099600982649b0f10fca614a13888e284a4c6c63113190c2e2c6830a9b071a7470842518d4a09426bec57b2a4d25fe015897e8d97109ca554343898e5122146c0472689074e02686ca820f074c0834225844a0d0a111c22305192c5e31d8b1695af10ec56b49078c7e241a401c64b10052136311884c8ceb015433a4cad863a5162654c1bf29e53296214908092b318a492d405380a62562645c4472645248e0ea892298d7108c0f64ac58c9a2b12273c6b309cd0c4635a831098c70184a014bbb807e443a5dac4472a712da6321866696a748fc48982be969f47540f7807724552d060a281f0962f11044234b0384b24c5256bc637238d2b3e320844f10a92b1622880e904092b0e21494ac956f0294a7e4ab1814e549254dc44d068a05dc1e18a97900e0e9a50ec18927d9241e31185490cc50e168f08849108a17ac1c28906801f01cc017800e9437036c07b4a13865a11c24dec64d133b036c8f4498d8b8a48124b4c44b1f3524a621a8743060e2632493c64f08aa2152476c7e9295d23663ac80bc912f47a43c742fb85ee0bec03b94549103109492e94a890071d8c401885090fb0ff41f8832b0e5e0b12426c4d70a92141a3e4c805105d1f0e40288508f33016497e478d807a4c74a5c47838c5607ba39bc75f0d2d19be2a588ac8cab200c967454788aa193c05e88550eaa4b3a27fc13125a9139e01b82bd0499127626b861109f214b21c7c4f50a0218421c6c38f07d20e3224dcb4104011186016869f13410ef62c1835f024d0e76023936e862300f4a19430b8d56132ca3980610926498c179c62709ae4c0a178c207041e2a92128c35f0471076e02a936c82d721f412a411d8a8e4ca2077c37f04ad018e27d8732809f0214031830b023a013c9cd8da2809f013c077816a823b018c027830b010a2204031804f1b4e36bc6cd878b01de361c185808503aa076c08e858d1b2e0b3c9c688d30a0a23c405d816585360c3208ec0390615013e031830b043a018c077830b010a013c08e849d1b450476307860529cd013e0318daf0616021427f80ef1b0e36ac38685110f3a368c02784bb0d824b14495897b12e250246dd40ef80c60c2c042811d00220594077839c82cb018c08e805b1b4636ac02b8d8f0b3201646cb86cf0c0a182c2dd80411b3602142fe8da7096a511ca2d895b1b6e24b44958dbf11b225ec36c867512ae0b2c6cf884d1036198c6e28dbb0caa25c46a587071b5d04760318dab0616075c1789305059609446d382f31b2e05946d184b502390bce12882f105e60c42128c2f100c60944185431180c60c2c30786050f86149a178c0631b560c2c30285fd01de369c332865703b207540ed81d70072495401282291406284c13d8209040e29241ef89ee856302a43994161806e0a1208ec0550239046602a899c80c702140318897023205844a88b5282c3225c03180850c1e102430283ff0b1a0ac4047805b05ea05844de852c856304642598913010904660428063112e254430786050562149c04280630cde0462158c9270231058600e86d50d4e0ef208cc311112e058408c808f05620bc4020808500c61a9c6f0802900d2223c8f8943700b23b0c3a68bb51e750c4644b81610232023c15882f1010a018c353947285630104795858d00be016c15842f189c2023c00e8161112e021403186a708120ffc17883110daa163402d82f501f22b5caa883bd8e1a1e643b488ed0d2d0c4604780410232058403180851bc21cdc01480691126244418842f189c2023c020811902c2018c04284cb1bc23cbc0148069111e224c8f8891106221b443e4805900ae3b0c73882f11e8e28749cb8f4285e31e34178431186223cea08cc161112e018c04281d903aa125c0248119005200ac4a8849b011e374c6e68de504ee37a46ee81bd00da223c4498895252e244492b937f1bf61b4c273947f02a613841a983111be6287423083bc89cf018c24d8119005237a40248dd304ee37740de806d111e4a5c9bf8dfb0da6225491b91f1010a225c4a88de5011e125c0b085810bba17842cc86551ba237fc02b805d143a24a224dc08500c6225c08c8951005a1a9c24d806f0a0a3a8424a85810372195c03694191129126e042889703aa076c2734119912e018c04289510232126c04280630cdf1a9c386879925bd0bce0ed81d705e60164075449b811e021403184970f0619bc3e4805700b20124034888f252e012494e849b1cd2166476547c98d4e1c343cc860f0c0a25a2337c04900d2223c94b91f102c2018c50d892925a219bc3638df3061e09ac3e44a1b811e016450d4929892e24a4aa8867494374a7496886c71dad1cde00e86a708120ffc38687990da21a5c47687690e6e145c54b48ed8c0a0ffc202860b0ffa215441187d28e6f183c3028a1b0ed105864de8eeb010a225c0b08ee711da012403186a71dde1cdc0478ddb0052526403492351df6224c781870d0f321b444888a1d1e0e195439984e10a7d28763078605109a286e07385288e6f021444b81611dce) (ReplayFast.packedGroup 6 0x4ae41aa8466a8ab11344de544b81b649baa24d22903952d5660f820716a90ade15b92b6a88f0f84a23499d8c9a111c4ce544788e60ccc58d4d0d867e4f825a4cb491a19511631481eea87b0f3c12c908b12d1063602b818ca8670174917542d821e103a948c423089211ba5a4d2911691507e1ed8e7e9f0302ac1cdc13703d1043e1cd810e856f249c2118f8108aa193c10083971e8649bc05e81d51076043c20782ef056e07a417e937ca837007c00d80ea8f9b1f3430847cf849a00ec0e5410f821e1f3aa0cc3d9048209ea3e7c7cf06a10916122828085f3039c17c516b883645aaa0bc3e5039145ae30e916aa81304240fe53f98c5604dc9fc434b82e20d2a490c92115ad500e3f4946ca3d70a248f553ff82c64b2a5a0c629085202ac5a0416d887605b29fdc03b057d4fe605681eaa7ef080c62c533da67a33b29f6c03926014fa63ff85790b714f9e7fc8ffb09763fda7c5ce271f16009294fc6df253d4f86144841911054ade211942c8cdb0cd43364ed3867e0ecc7694d978d660a121abc645256e365a153c94b11060d5c15353df8846111c237c3e108dd4f766af8c990e3a35da9dcc64d03aa482c315892309ae481c754539b8a2e22b29cbc3cf07494e0611f82c2a6eb0f9438182828043008400e80eaa6df20149af4e4b889e392a9b6c3b307154d66210832725991f463e8857b06a13a762fa8e9c8afb15f43e952ef887605b43fa815d25dd4bb621d92ed07214d2e22880e92a9d494e22194d082db18dc929416982da00240b453458946134299ec3b11a254c9e11e8284a62f203441952d1876e34fa19ec3ed067a4b42057c23d015e0b0a909c44724254b8e193844708424b8a04ec09d2a914c560ae92caa5f71fd446d4d718c7235c275ec44f1d7911b622183c708d9391e36a869685c3391c17052df8c9a0fc48f452db866a216c33651c98e0e0a0a581c44f100e21a4a97434b86962c0a177c2ef23914b4e1e38472a3d710dc3a1863723d54b461d2824f05bd4b3e1f6835505494b2e21d87f525de2b5a963c7e122190b8e171908aa5871f9441a52c18ae64cc2191c323088a11b295ec7e50d2d1f7e01b803506dd1f663ef86730fb14ae620a82a69df74aac77d80b6a56f14c4251856c8e1f1c3c29852b186e600ec1b852ab8032004405b5293816e07c2948c15d02b23142947c05d05f149d614a9500a4db08ac11482f6a4bb1374981525b8d661cd2929c7f510951d963b087650d2d49369269318830b06140c080249bbb20f46ee524d806a00dc1ba52358c4e494a902c5f909be37a28e4c07d239147f62bd86109ceb109c0a18e749d531934754460f92b2109c0ea862b289a248c132860f1b3d471e296852b09ba528a76bc44d1dad443e3f48629221d1ade1b786b706e53abe3268eaea2a7017c0c84eeb889a3baa6dfc3451b7d443e0a391e689df245c277510790b623626e6c85b1b9942be12186ff05010e1621f88e70709420609a83729f1f11247c7506790d2541a825c70110693f9e21f874305c13e9e22391e89f471f9c3f18db29f3735bc50e8d1298b719348fb4299887a10fc62d407f8c1a01fc26e82989f2f154474c4f8f90d638927c5c17527213e160bd94da9f03111c2374f7d8dba1da27bcc09924713db671393909ed312942954f5b8af21ffc3f18df28e4f1c9c6f786969eaf071c1b688309ea70d141d14f478c9a3d0e100805723d13cfe2128143015607a279dd1e115ad3cde2fa85f90a610b5e1be82d69e57128c32285269e3726a456b400f8b06003a78bc64b10061cdc42b42d7886e0e0416b94569e2741c41bf90669d1b19341008e8d23d13c3e212824702860dba785c1a5204d3c0e3838280871b23f41c64eff8492220277dc01503213bde19391de9de7454c8a7876d22a13bbe25986ee9dd70614a5a4ee7900e249a772c6371b0d3b762e492049daf20340c483a69da705641c548538eb2214a767c62b11593b2e7638190932f193c22a89969d8f0d1c084836e9d87100c1bb4ebd90262162759c417082a2f02757c3fb068e3aa671391e89d4b19146314ea18db220526dbc4251b6e0dba74cc70109a13a360b78e269cff1f9c12183748a8f02f43a885469cf71f8c4184297852e37ba73ac24106dd39c641d8d789c4b1d647124e6d8c9654d2365c259074904a6251852a824b1f8c3654005825200140924e69845a37aa562c1791589399630992009cb320fc149840e870b0e1416f4e5387f60fc41b94e4f82ea412a725c85b100e54ba723c455017e506a721c2491c6f1f9c1ba485390ca214a717c5c7240938ae0b794749c4f039498b4e258c96215a710c7e70d2d387639f93ae9c33039c9fc4e158dfa1f9c41848e1848e04f41ba48b991c222e2707d30500224c02705c64f23ed381e31686109c0b04c40a18024973b49a40e44997932e0164a0d4b49973a058c5a44dfb8d12100c1fa829506e60dc401d8df7825a0092686cb751a1a056c6194df386921f4a6f7c4dd0e2d37ae1a380248c1f04c401240b38bfa183c05985069bd347546f481ee995710c46554de9806a02da6f2c1ef23aa00d49804de190ca2362655c42f195537761a4840e930f24f44c34ddb9b6e0dda6ebc0390929374e00f81908f9b1f3434b4dd18c9e115442c4b4f8c522d3a6e6c8072211372e40390f69b7f11342074959884e)))) (q (q (ReplayFast.packedGroup 6 0x154634184b086c7090432680210aa21fa438084d10906128c2538363095e14b43cd87a907b60dd41138987050512be30385f90b250d8e0a08135249e4e42120c02104821e6c32687b10a5a1374a9a920a8483008432682410f5254d41ed87b90f7639ec7d38f530fc61f9c101864d0a5a137c26e85f90c0e14ac50e8e3706d20a048f2869706da0d8c2578ec29ea7193429588311cff439c0ff4e7b8c9a14b426e8f6928fe39ec3f187e70d2e005c24a4e7b8c9a388271bc427143a0a048f2836d2525090671b83db0e060a141208dbb0506465c438864d0042261c73f87a704062874298860709ba137c73d87e306da0d8c34b82611d870094089816f25d139ee3268e7a9cff0f6c38191970506193401087bf13363e8c73dce7b1061261e2a884d10f7e266c7d187532576261c8704e378e060f6c6dd8285232e38dc2a24e7ba4d207fa71bc64d03ae154426887bf28fe14643a98fa30c564a7c4184e21a3d2376e1fd83f106e128768708a1d18c536fe9e58530816f007c00a80b6873f0d248864265a47e1d3a010c0210f5209943d0839e8937089c24d474f884a3b0a132c0210f521e9c3d0879b07b61d3c4ac82650a46134491f8284930f2004418474f87b600843d487a1130e148c3d387a109a119be2ec828284cb189c2449319273505262cb849880ff180c30685268043008403f887112b252b203fc3db00421fa403f842504ca0dc41ba822d02923aba132c42501ca038411382471c4e39a4840407f80420394074864d07b601fc3dd87b70506518c932407f80421fa41ed8959249a039407080e90c9a075c6df84d70c4e11f433785270f5a1ecc3a7840107f201fc1324dbf80420f6c4ac887101ca03840748dbf0f720da4a2492e89b7f193438187bf24ca1a2ca0a828280ff193410080e501d2075c1a2954100fe540c29342f18ca20bc21a3c577068d2e060eb8dbe804300841958dda8e4b1c0c6cd449b84560b02059c6170c2a348a010c871016600843dc872507ba0da45c04021816621c401087b709361c9611994ac89370f740709197050a090439291971c9d08ce1ee814d8272072a010c0b310e200840a682330f5a126c70cd44d2959126e26b83dd0c9a03a429391f704cb4384141423387ba1efc2a286fb10460dd409e8492829b02cc07587ad04660f740e481cb05060a141b688311c3249a2075c7030f7d02ce010849b0a96376c3d987b907b638dc18f80b32836539c710805901d60994249814d1cfd38de26b864d01d2149c71090e12a82318a710c5450501376e01083db0e06261e2a28284893721c438183db06d2126c3dd8283050a0904a428059260203846ed449b8e0621c424d831f290a0f6c1b4864d01c203944c38ddba5d2109c70281e8930f02e49808427240a39d48f28527068a438224dc3db0e0621c48cb8283050a1efc12082430d161ceca42864d09364742405c719009d1c96a2181c08e2f15ec4c347058dc61caa290d23f091a49f471b451b8d521ab41b844a58d56124a1cfc23b07b60a12010c7050aa2008426842eb848200f41ba407d887652cc1c840218e4a0c7c3d983350e0a0f6c25184a500b6148403e94dd039204f401090e129a20a0407082271c9d00861ed81c923ee202c01082eb24d237bc41887e31c4101f61ed805b0a42146c03e90e10502089ca3f860f25d101f61ed8345101608a4133839f10621f8c3f386970e2e0fd403e83fd05d60dbc1d3803d03090e7e1a2881724d20e7c1b883750402109c01e941b0299202e1ed91e50502089c1218ddb1bde1a5c4058e7a9bb70ff403e8f529703510c0e54b7f97022dfc2e68d2c9703174c2e28b809acf376c5cd85cd1acd376e2e985c517411c96382855109a21c141ed8285048609048cb85510f7e1c64027851b0a421294392449b8a4201640748e27093606048704725a49251fc392872b253e39ea5ffc6190c2e18545ff4a7d807e376a178c2f114fa085454a42f185e2082c53d5529884e39a41b98371044e3812a93c33701f9541e93485b886d3089c1b454638dc25056934849aa32f089c8cb53b78922005c34b40a3814600921a3c34728291d3e31382f30e9e12c42448577276d08ce3448232930f0d1ca31468b8d061a2a2a0c9870a8153ce30b8b0ea9cf004c00880eaa9b7192c6e8845521ce0802507ca0f041627f2a68c1cb039204b40ca54c38422085c4fb52718c3218546054df7806a37da8cbc22904f545d6108901584162fd25d6d175232e12fc80a4b43884a49c2407d3cb0a4d047e407811f101e2d0c10a8bac901f0864407411f841e047aa5ac6b10919375e3588dd6a95f105c20a8bc4a85320ec1a29428a88704f40968e26a5d3552c54f82151509376e2128039007a376a7a9c22704ce510c7a94e19825a04f470c4ec3a5d20b0c16080351d8552b6a99821704222a52905c6b10e7537ae9058deb081d1e0e0538782a957185c30a8d5aa9531564a4cc0a501fd5216a4c9484a94717dc0895499841e0864557548594fa084454254838c0e14c2a3bc6310b3d374e00c8dd2a8eb18a46525473865203d428b80fea8df036ca9d546d803600440a9546b81b654f295ec63902c607da3f0c7e12579516e26b80a90a9a499aa2cc52d0c2215d43b248dfa9ca237c6c35457886218ec42f88390612104c1448d87135226c44a593e1111a) (q (ReplayFast.packedGroup 6 0x8442ed41fb9ffa04242da845f0682015c0fd819506f626548eb43419f823ff436794671f89088e40e834100cd002610e84b304d609bc0938541001200f4249849112a216042708223068306dc0dd90268447088c01687411192233445083ab068201240324341805a452c82a829d252a0192111c35b0d4a3ff47e09033046e0a7401888c9119617cc4c088a113260dec08b87db1f8a19fc2ec87210ee240d2004c30f018a0d040048fd31f8200bc12885f31196088ca2f4009805a00243a04341a04e461c85280490599088e21788cb132622ac46286a5049e1fb40048dc31b8e3ff47e98fc108b6160c1de829d0fb6003408183410cfe3f841c8926911f60b2c1118882801323341d588cb11561ec484d83bd00120b322a0d1c1206e12f48ca44f7a29644a43389192895f12bc27b91870972468227bc4bd098645ea257d027203612d4809430f861e409c0da8fd2861f06f40d890a4824f3fb488c84bd220503161ac835b215502463138b6b23ce17fc30485750f9a525420183fd0746215c40a406780ce12cc4108819103a45cc8b486ff012200f401f909321f6400c12884bd119a458c1d590e712fe4332048c4b31e52400c26184bd22ca458ca3c87af0a26439c185905122da41c486691250052010c03981a700ca2244447923d018a08dc16784ae80cf208440e9003103a20848b4830f219a019c8b181a7103245cc37f8707127238849a8895280cf20744108f2910320c3c8b490cd034e132c556830b224a227427080450dfe049c8b294790f5e144c828916d20e200a403980671122227c04882a3054212be87d82752289049e40e86d31032208437f830f099645a486681a7155a2274299812709c2124c7938f29095e141427b916d263a16c4258805b0a3e41c48b886c90ede1c2c16d85410e9512be37f84cb103a2064410830f22d243340d38aad09261b4c44e81270b16189c0228f271e5241444568029071e019c2d8888f09624f5c02d851f20e251f48b84127a2d243340d38aad0926189c8b98939008a3c9c0e3909316d612bc8f389eb150e00ac08185ff0962019c94f805b112250e4454870d024e0ef4a2d8353177643ea556d173007a00fc1ba81c7212643ec1af8b66927316042c18493007a424a187c821103a0c3c5569162861f208440c881d22e645a437f8049061e449458385810b06424c01e849509261384267916522d2195c49c4b07903a2084024830f224a2c1ca0e894c960f20744108049061e38ac892430f9042206440e91730dfe1c1c137870304d6451487d86a5005a0c3c828821d0072244c8b2849122da1e1414f8b070152321a715c821103a45a4a4880490372178432b9165043a414401480669c43069c2cc85dc8297011c0a54dd78d9e4afa33dc7db0cf651a2658c8611af531ce6a8885d1ab12e562119444961b2c1c29a8b0c96af2e545ab808b166d2c0629d8b0098af18848f34b4387c621c48254a7d80260044a244a1d8d621ccc41f93a494270cfc98a4a0f8a9e4a324c3c30908cd233e1d88466901f20e414492f11b0d1ede22081f68f6300b46394717882e1c5a3d3c43925790d2e1e6834a8f4304bc715457d8c422da2128c03304a110262108a1287ef038c93a434f869e15f214bc761052d013e204804f0e320fdc1624753805a01ba3a7c055119d1c9e31d8fd485f749b417d40c580960312392c4271c0a39a41bb409d8876328a010c3db00420274198872481d71aa477f409d81d61ea43d0809d0042156407f80fd01b61c9c04f8959014e36ec24a4727823e3f6c33740eb80420cdc07542b98c8a203a0b0c435086210bc65840eb8042156407e80d101ae03fc0758427013e029c975952881d700842ac80fd01a203fc07587ad02c20ae2382c2290e091bd69b3836e813b0f7404e87a10f521d7414186f505090276010833701391c5e20e8c82813b00842ac870326ea537c3df809d01ba1bd61ee81cb03920db49348830848f530c50740f9827a091c1b7409d9d3a50e407c88ed013916ee09687168a0718cc31a863118ad129e35a8494890718cc31a8abe88af115c20742418c8a16ea010c24107b6072c09c802110e252b223fc5ff29050e7e371869686c733142e28cc884cb3154124c5c5189d090601088712909051e01c8490813b14146eb402186c61ea4120879b0f4e1e843268021049202743f4814724ca220450e9329247d051e3f487a9084a1e6c24d881f028e12242438db31d5e44320a3c265247e051a04ec24106c61ea43d08d9b004209041b182490f361e9c3268825013a4ca4393409d904a0084120836304921ea4212879b093619341cf8a7d23d24e441fe805f058a02749b4439f80420d8c412824104921e6c39342498f5210943cd849b0ea61e8432681d71f2e128c25385191f4629f41cf8831110209246d9929f107a0d241b9931d0dea140c16283fd28124b521cfc7a9084a1e6c24d8fa3103e0f7423f86f509060e7c6d9447f94fa11fc6d993911d5e15f492746f594fa1094a3f874f058213fc5a1436384820cac1ed8241004219346cd84250f6e1bd437d881d10461eb4296849b0c0e37cc1b14147828e2d0a393ca7d091d0d8e34b82930e4d09061b182410c9a00843f489870f421e9c1ed9265143a4ca43d84a1d8c9a39fa4c3c2410fd20d8c32680212a6a0f6c3d8d23f1c41) (ReplayFast.packedGroup 6 0x36944ad8673897636b2338d35723e225cc46a893b07021b0c37586730ff6166c6d645ff907e1dac3b68db50a830ad492d44f7895e09d427b854105ae37022a0c54105ae3b7a2a0c2230dbe3e1c74393cd034a235c1d5806d098e3dca27bc223095e09d435d84f71da236647358ec5097e17fc2a0888e8bff069425f806c8a834a5c3888ecc89ef12bc13a84f70db23e1c6e08e871e8a12fc9e681a5271113de35d8915095e09d4203840107461b9427b837f1b2239f473984bf0efa15022f9d2970d4116c60de8e7889ef1aeca0091f112e6235492b868304ea20fc2d8854109ee0c4c18f8735077236c46dc8db50b6b1a6c4c245b18d763cd479e85b10ee6504c7a488171e8116c66d2856d898e3cc227bc6bb280247c44b988d70756235492b868304ea150427b876b065615b41dc85ab9b6212ec26c43b9834a0ee41a98bba8adb1bc46d881a5077201ac1a98027049915066c88e7d1d0612fc3b994131d16205c74244f789ee12cc9c244f7995e13dc6dc8f7f097e341a27bc83b1a321d0c68a44d99ece12fc6d644af850611c637c822288b73b047378f0d12b63c921ded4ad15722be41048aa48723047c59a8391041a081c5f84391987a084c5d84341901216e2191c7890eee3eaa187cf0d00aa3b02175c6db04450b5e36f8222859b3bf43ba8eec84a71dd477486db1df9088e41f883d044e1ae434b41fb9d9a3bc49c68e1e83531ad462b419390c253620b5c87107ae0c8a0b4cb1d0e3a2c3a062c42303d102c636886dd04fd0246361816a80a310841978470809708043c7402f88aa419a004c643088e0802002c4d7248d000e38184b300ce208440c881d000a0024001802f238244c413584af204e446487380c506160694022803d059a4292017c02f0966130c257816900a2439c06281a9009501461358ff28097130c2598ff31fda318c185835b05d600f40488fd3038e315c973402f896646848d6912b04d612bc80d875300de439c0de8741018a2334022948c8007001440e84af000a20740018f611eea130c6e24003903a2064002800902d200bc25990e7018a014403386ff0006409c8d09119034a00fc2a282750b024554093835306ba0934852829b0b1602c428f8193237d000e40e8819000a00240b4802f0966439c06280670dfe1b4c0d481fb098601bc1138545247e09d42c0914d024e0d7484f858b009612c402d80b10a3e41dc8d582530d92000c9ed41fb8012207440c800502d200bc25990e7018a014403386ff20363fb401f854504ea16047fe812706a60d741268fd30536162c0fd404b8ffe16c4025869683f702c428f903503271dec38f412786fe0ee4481812723e225720b4d1c1235a130c81b402f80ce207400284b321ce03141bf86ff06b61a9401784930b02049c1dc81a91e15049e482890325ae47c433d40c5a1a6435c2618fe081230c3c0e38b6f0a762db2025c4d9263900be013803d061e17ca004c005103a3ddc7b184c31b91001625986ff0da6207410e80050a2600bc004840107f220f4205883f1c6a144434b93b71f56089c11484fb058e3aec77182ff1f420a8c16d8a18801300bc00285130966439c0338821103220740048faf1d123dd471981a900960c2c7708dc506fe00a412985f31e0e09d475c404b9eea3a240d48faf0bfa182c175803d038e39842c988b0801300bc25980050a1e144c873870300ce208440c86d3103a002400882eb007a00fc025851109620c3c0e3824f101a20142d5850904f6184424e927718ae18a42b6831d06520ccc0ff8b57167e074404880c5216207d4836409196ca2dcc5ad81931e2620e43a182d680130c2c004404b800a00bc259850f0a26439c10e870300ce208440c86d3103a0044175803d007e1444258830f038e16ac24e927718ae15b40258ff3227644c485b906f211a438c022835d0206087c4f1800e809709bc07a402f800a144c25990e7043a019c40c881d20be38048329047207206a40258fc1005e413c135830b209a00f41669040805f087440e905f00ce12cc00290e7208e06a46ff881920ca3804127837f0012009c01f85f32099002628790e70dfe208440c86d3103a124c248895109f213c498e91e7099a00742888090800b207440c86ff00ce002410e8223000a05a4023834100522644002881d043a0d0440c86ff00ce088c004802f005205a402385410966151409381178f461d02017c005103a08741a0802910321bfc0338223001205a401784e1008e15042c0848900ca224444f923d25ae1d04093827503f61d343ec8353049a0a6c08b8391097a41f428b91be872313dc28b90748683417c25e905483f7455425e914a805f15042598491247e009c0938741119a0eac0174169a26212f4894402f804e011c03240058446207440c85410dfe019c004821d096620848138fc1202600bc13a812706b61a9401882391192232c45088ab132605a493b84910b0200f47e981df000905a601884e109f640cc151811709e237146e48fc502d23f4c01e84930a2a4c720b4c5830fb100be7f986cf1f82409c259827b1ffa26fc2a2923f2066160427084f909e20a840b48fe103f63f4c5b591e7005e0d742bb834106f60e447e28057039606421c8c1d3022e22844694341a512475a0fdcdc51b9207ec98e41698b32255c1bf88d52672495c91b81692882))) (q (ReplayFast.packedGroup 6 0x59c7c3411980a60f6c13b8db104e63b440238ef504462eec14d811902cf207c36c8f891efe1de438f41199da2032479a8f87023237b40148d8b1ecd04660648f350d7200fc02382270232242c27e8f67096651fc2c081b91109046677a8f5109724d4c711805700ee00940848e5100564a72064c29b0446011c77a86db1efe03246f682bd1ef61dc438f40c984461b6c7bf829b008e3bd420583f901060b1438f86e90ef63d42029c05302ce032416b847105063b4408c8f87007e0acc1dc81e11ca10ace7c3939911ae0eac02382b31bda00a47b381bd00c90ee6952883083c306c44b389991f060d4ca9541198c061ae411385fb107e1834206929f1e6a0e6411186d91efe180c35c82270bf620fc306840d253e3cd402381191ca200ac0f041198232388c02b82230d76042492a8077292e37b21ccc4bd1ecd0db658b863b23c50b5e06484711b610ad641f883d1c8d00de01b82b301da4c020edc4bf00921df2064c1670dce0a0c06482d706da014c0ed8109097e0ad41dc802907761a6c34e8f711f260e6463643bb805212fc09189a112f6065c0de83ab0e9e19dc02b8e1e86db076c2c8836c87731b9c14183b904461a6c34e8df91f260acc282868a8773059c373828301920b5c0ed82b5097e4c2a15ac4bf1d9a06f415a80291bb20acc9528edb221625c215acecd037a116c4d082b50d3a4a9476d41db897e01240ed8ecd1c7600aca02845b07330eac1dd854083b713dc25f8049092e088c37383b909a24e1c25f802b0732393472489132792395c72f869b0db2076c72d43b989ee12fc111803f077200ac1cc8e4d01e60acc27e93c92602397c70186d90232396a1b6c4bf0092125c11186bb0d7200fc373883d092a15143f584d10aba0d4c11d836d09fa13ec2af839908b612bc27bc1bd03623932257c06b1346225416592570fee0cea22dcecd1daa06f434d89a0877312fc9e34399805200ac6e742d781921b9c14181671b32088c6d684bb2792370436c8db90bfe5082064c2230d761ae4373828302ce20fc306840d0c0610042fd883b080e089c0648d991b4a088494f86db074a37046dc83810bfe0b5c6d68e9f0732150468b8a3f1b6a1a6c38585b512ea25bc3f784ab1a1d0e6611186bb06561ecc5dd92a51b6a0d4c6c685b5036a0e644bc42d78c061ae411385fb107e1834206929f1065032611186e70506059c16b83b908b63b1479c8047056a150434587b50a0a3cb40648de288b70ee40b386e705060b5c35c883f0c1a103430185fb044e4a7c22d85410f6620ca22dced500e23dac02384c7134d0ee60b386e705060b5c22d82230c061ae411385fb107e1834206929f0d361aec25783b90dd63b344bd84c7037a228a257c2230d763dcc26381bd22164dc222dc1670dce0a0c16b8ec508b625ec1d58f31098e51ea22dc2230d761a6c1dc8f450db216d479e43b9a6aa4e6216bc2230ed6150416b8ec51e72011c34d876d1e7a1b641dc8f4485af088c35c883f0c1a103430185fb044e4a7c36d82d71f521db403842d784461b6c16b8f8d1db21a6c02383b98e7a131c33d42d78d721db43ba867f1eaa4e64a3c88d71be20eac0148f6b098e31b20b3cda104460ee478686d50db60a0c78c8f2105ae088c36a8f1908b625ec1d58f15098e059a22dc2230db63c8436a8f190d761bc42628f110dd216d478f43b984460ee437c8f188773088c6d08ec1008e1b9c25f8283250e1aec3b585411e3e1df49b842d78ed61db42a08f1e80a712bc0298ec11cde0ee47928da104ea3c6416b8047107e183420686030bf6089c35c929f1e1a1df430182270bf620fc306840d0d724a7c7868da104ea3c6416b86c309ee3c8c22d82b526e23c7a27bc9711e29116e30182270bf620fc306840d0d724a7c78692a51c8200ac4278f1485af12fc16b8f0c8773014c6d08ec1008e39bc25782751e324d5c46b91f1075625cc1dc845b098e3c5222dcd831e464a94720802b28e10ee6257827500a63c647608e6f26ae47c44b986c31b420ad478f83b9097e3c3417585b51e410ee634d8ec11cde4d5c8f889730fda1b0c22d86ed05d61db47904053895e09d427b867100a639f413a8ed12732235c1d581a507722eec1a98998877309d47688047056616c46f64053895e13dc3388053077215043688ed50d361db42cd84c71d991b461dc85410d7e19c4023939911ae47c41d589730b6a3a040d2899906a615045dd82b31be216c6014806487731afc338876b06560ee437886eb098a12fc34d867f17760d4c4cc81a50b6119fe7648ec50dd23b521dcc97312f247c492b93991cd60e0c1dc405389ee1afc25786710fda09d4029867f06561b447358ed9008a06943d587a90f3e3b2476a84c50d361bb4416897b254a0eac71d802b00d51b4633f8053008e269c2628bbb06a626640d28e830f5639da33fc0530a821b4434d8e810cfe3b52368c6bf0dd625cc8f8859b27321d2c76c459b8d7e1bac2cd80470e79166e4bd83ab12e64f447358383034a4d6c2cd8ecc80a71afc3b585410da23b547358ed90d361d2c3778973252e014c36f474b897e1b7e1758ec48da31dac2a086bf008e4e2c8f889730cfe3a0c7409371097e0bac7394541907e150233fc0472716235c1d581a500da131c25f867b9e620bac7b7467184ea36c46cc8d91044619c42ff8db90db6) (q (ReplayFast.packedGroup 6 0x2eac10a8b3c8fdf082c1078b228fb30a3c3da47cd928624ca3dac45121691e7e29d879d8aba361a1b3c64906cd0c9e210832724251dbe221876e877f0efc93047898c66361a3bec42113491dee22380508ef3029415f47738ab214aa3b7c3bf29251d4e18d867e8e9b10fc407474b81ba14aa390c7030f811c7e211943e8ddb1c746c946e99f420a7c78446df807e01bc14f8eec8d0b102c34246d190b6436a35cc24d05090d9e06c83668d170ccc1ef867e8d0b00fc160467f884611aa33dc0d924dd19c622486708cf321a488f4677961a14e4580467190d253aa302c45505f917fe19c93088be7153407f45c18c56029c0f84589883e16222d5c4552a71166e31595128b230d142278a968b130d141df83728adb111c9bb41938c66064a2aed27b0cb91506311854925191416302866689ef145c33544af8fd620d2238c44728a1116e19c949e87770ce423943ad8c860e7e312866686d71af42da436788a247a21b2c63f0c2105ae20f816a8647083c1058b3683a71e140e986790e4101a602184c500d10af602282bc85af012401683ac85a31a7c37642bd805a069403542bb8f7e0b0c64342b3a936164a139d2210cb9099e332887684a706d42cb894f1109088e41f883b05d23df20b2d485151a2be41068ab882334ba45468af904262a92064d2a11b5212fc796403f807e04640b280c9007e09ac6d2856d1e69076e3598c8082cb0594064803f04d2099c135883f107a089c35c92bb02ce3cf47868f351dd21ddc798836b0de1059e41f883d073d0596064803f1b4a04663718222819300fc133826b019236c46ce86c1023236b40b28973252e088c3708dc10b2e4a620b2d3250de21a641294119807e09ac2d580c9807e09ac0648399007e09ac06482691e320464496889928f63d9a08cc2230d764ed2064c03f04ce20fc41e86c1097e1ae495d81db107e4dc4378876b019204649398f5900c63e3208cc83f1df2018c77640c98f161dd477e4053907a20ec37083a1102900fe08c8d9900a609cc75f80c908160fe435c803f1d8a059476486e928f20b141ed8bba82cb3b3426282230db63b6415d9272807f00fc08c8d9900a609cc75f80c904ee125c024816509a23b243c593f482cb04640648d991d9a12fc0248165005200ac6ec8e3b09fa0c4476d877d12e1059608c8053019209cc75f8d991d9a12fc02482231b1601a476f83ab0db225ec9398ed88233032408c81651b4a19cc08c80c902ce25cc0b28da500aa17ca0b2c11900a609cc6ce80c902ce25cc8f8938d1b12148c08c8db900a609cc08c8d9d02ce0b44064877707b625dc47881651775094e41f876b0f161e046d480631b69059e08c86b900a609cc6ce80c90d8620fc0b393710de236d43b5878b0e6613ec6d441678232014c1398d9d01921b0c25981670dd61a6c6da89bf03f736a40f0c4c11b59059e3c587811b5226fc6da41198192059c08c84bf008e170208cc16723e225cc46b83ab01921b0c0298273107a046435c81e106ce1fac1598591104a07ec7a6867b098a49ca0fdc4c70686267c73141e1844607ec34e82bd1e021314a0741198a66046434d82bd0566209416b86f10966131c4df8f6a82331b0c08c82b3104a0b5c37541198d86094c08c81e109923ba2129ceef137d078608c84b30992078479c41198d72102c1fc85fb0c1215144858593058a04620fdc1fb098a1bb43c5825283f73bb479686db12fa3d620b3c0470192014c1398167098e12fc0fd42eb9dda4e343a68f591e5a148c70d42d78f120c8c1758f48857b1a6c34e8f931eba1ba47a041fb9de21d3433d41678192014c139883f0c1a103430185fb044e1ae4111816703f60af436d929f1dfa3c146c18f01104a1dcc78442bd83f6011c77493a91e024fbc159c6b9107a0d9c3f585911c7e0d0c77841fb92f60eac03681b91de1059e02380c90d86014c13b874d02ce07ec7ac878b05660d9c1b28fa51cb61a7401586ed249619f2159c0470e9a4e3471486b90d86500441f860d081a180c2fd8227057a3ea494f8f3d289e16240368df509ce3e344778973252e375c0ae8e8300ae0aca15ec0470e9a4e3471482230fda4d5c3728e8300b60acca458df48567011c27380771f1a4954477810912f6396c1d5802b00d107ee0b380c9271a088c36180472802014c36c81fb27de162415982bd03c2360c16b83bb09ce503c6f343bba81e3d5216bc6b9107e0d9c11d8f931bf2141439d42bd8192011c0b3877d03f50ace023858906f638c47af8dfd0f1601a4036802b032e397c1b284e700e223bc4b992971bae16540ae8e8700ae49620fdc2230db21b6c9c68e171e8a3cb49ab878b1ce6513c02b80470b1201a46f1802b00ee1a147224167808e1d34064938d0446059c4b9897b075616240fd86db0566145c70b42b38192011c3be816683f71ae46fa9479283a3cf20b3c0470e9a088c35c80c900a609dc139883f0c1a103430185fb044e059c36c929f1e7a3dbc4b8881b1f49059e0f080470e9a4e3411186b9107e07ec36d816700e21e7403141fb84461b943748f8c83c31e0447741679b06088c01f80470dca494428b85811c5a164470181fb1c2e06cc442411986ca2eea064c05304ee3b446d8827307b6046473e8167177603241cc8f3482cf0f6c13b8db104e6011c77a82231776032414d8f3512b6) (ReplayFast.packedGroup 6 0x3d32030c02704ba007405180610f52088a030c60308023bd477680610192225a030c6030802148c2ec80610726012a051c02704ba052c05182cd1de9028e0a5876b014600720a5c25d004e09b403f814b0452059c35887bf1aa9052e1368ef51dda03262628d9c8147180c2fd883b08d2099a030cef51dda12dc774402784ba007401f80610146052c064806f269a3a9c7568d951d36012426a802727e903260e980c903c225d44b9923d252e2554000802d0d4236920f0d40f1eaa3cb43c086c105a1074e7a88f7b1b623cd435184b905ad052e18084b1107e1ac439a879b00fd028e18084b1007e20fc05186b112261cd43b5879b029601bc6ca8e9b1baa1284758414b853a37b46c293c11bc5028e180803f03a607840518ead1ef6204479c40a383c2052c01c803f053e1e147538e9b00924fd2030c25d003a00fc2ce80a303c20184753829f1ef5078601f8d95053e36d2030c01d04ba1674051830103a613143c5803f04fe01843718d5513360af20e9c6df1ea9028e2ce803f0146074c0378f551b521a7c016878112aa48f44ba86eb0d7e0e8a0e9c0a3060212c42ce81d304f21b8c03082bd0f160b2c0f092ae83a71e2c18084c5190e2b249d087be8147028c2ce803f1d4e3d447bd8db10f0a1a8c0168baf118a23248f8898111e20c3416582cf09c24f0c7bf85230db6388c0e982ba859f00e418084b107f2124424786890d060b3c711805b00ee2d3c05d42cf85960b3c15dced100c20af2051c59d060212c430685fb0a0e052c0518f511ef637b43c284e9191a2b2c71e87be8147167418084b101461e2c0a58301007e0aec26281e0829700fc175814b1d590bae14f829d1be10aee15d8e3d1591028e24b8301007e01bc7aa8da91bce1e04a4080a3118a0b2c8f882eb1d92170e03086e305790bae02382ea8b3b0c04258803f107e20f435887350e761c1413f44b1807e102c1fc82bf12261a121d1c81f1ebd0ba601a8074857b0f3c91742798602098601f827e84bb20a400e414b8542375202acecd03723662020c5fb0c121aac9f9401d80823d2400e8f77097a372200ec0551f1201047a4801d029620847d985971eed052e02a8f8900823d2400e803f1d7609c47718dc91bae00b449688990cf901560208f49007e3aec34f8f77097601540a48fb280ab01547d580411e923ddc00e84bb0d8200fc75d869f10361bbc7d8897512e648f494b82510e22485c7318e8b1c6a06fc084839700ae06442ca92ff1b9101560208f491eee12ec360801d107a20ec02a8ee30dba052c1ca881b102a37247d8859525fe4dac4b8414b80823d247bb84bb0c0618247d985b90b2e353a02ac4bb007e3aec34f805502964b947d9414b80aa00fc75d84bb0d821a7c091825712e60dec94b884e808301047bb40678d6a059a020c0670daa3e2412e804100ce1b8c36a8ee302963722033c0411f66019c7c4803f1d761a7c1308e1112ea48f400e8dc9005a25540a58ee30452059c13686b10dd1052e01f8ebb1f663e2434f8e11005a25ec1d5814a84c3019c7c4825d898e3722033c041003a20fc41e86030c121aac9648697276e12c400b89070b7a124c03380230bf6209c8f381bf04ba0f3c0c5425d84ba175c13c870307c23c249a58a6b14920c1c515425d84f21c0c1f08f09269627c44f3830713c1019e011801d04f23c241f283cf0e060f840c58a55148a4d2c1838a28808300741d7804100ce3e22020c0411b9103be8738884808300747bb90e71d16069c01f8ebb005a131c022806b075625ec34f81230dde1bc477186bd1f5609b428888a11e11007601f8ebb1e52372400e804104ba3e2434f826107463d248738f771d16131c02282bd01de0eac771897b25fa1bbc14286bd05d23eaa1d1c03f1d7611840de8f7684c320cc12ec25d105e09747d98dc91e523ddc0de803f1d7600b441f883d0d52098434b82b50dae3d2450f8ee284c309747d98dc91e523ddc0de803f1d7608a4771899906b24d9c731425d9e5200fc75d883f107a0fe420386d30dfe206400186971f620dc41ad8a3280830984020825d1e92318c20084070e92439c4194261808208a412e8f490d56059a12ec041045220fc41e8857007e3aec6e48f29036e1182020c37b1e5200fc75d8dc90802101c77183a50746439c12e401d9e5200fc75d8dc90802101c00e837b00823b8c1d1805f04bb3d248eb88a311ad010612e801d9e52372441f883d0c06182400e806100ba3d2474581a500823ecc2e183830b3a340413084bf25921aac7c4404180c23d246e4803f1d7620fc41e86e125921bfc2308f88803b007441f860d081a180c2fd80411f6619d47a4929f0dfe227233ac0411f663b8c7948dc9107e1834301883b092e1b3c45488d70cea51a41658e8b00ae38d44af82db1e123eac36c87690f5614a2454cf29007e3aec6e488a387561ec47bb40419dc60104794938b11ae24ac454805f11463d22454cf29007e3aec6e4802d1dc601049c588d707563a2c0d28064914737248888f7691431e2c7b1489d8d6a20d2442c6030802012a42bcf890dae4faa427c6d9107a20ec40a8595093e12ec0018f88908725d4091410d821a481c1f891d48f1b1e34283480f88060fd41b740a3853a210a04bc09701451ffe04f93468fef2dfc3fb47fb802a4d023fbcd2f1a6e17245c147ef8fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3702031c7ed07020e9451880628083012c034801d001609bc01f80411d46024401f8e8f1d2e102c2008407098612f40378e9b0a261444355881d056a382417f8eb1074a3adc16d83811449024601f8e8f1d2e183430185fb0c121aac04893932792207475b4091807e3a3c74b8401080e207415a83a51d6e0e0451d4041809601a400e800b04de010404880c90daa20fc41e86ab14ae1a5a064c02d01923c547b88f310e8201240db8878819300b40648f0d1d820c3c0dc9386819300b40648f411d8a1d044638c6c819300b402487b11122223c91e92970e824dfc40e8fac8123012c411801c8083012c034801d001609bc0208823005a024478a8f711e621d0402481b70f45024601684bd1e823c347628741037a011c3d14041809601a400e800b0daa208c137883f107a1004203881d0dfe4e5c96492630b2a010406480911e29032615a8017007e101c1fc882306e2102c20084c301923c4476094790a2614444a8854d058e377c70982ff1e423c7c15182db158103260de80c91d923b6c2a6835b138503260648f5d1f5a15341c089c48193011c016811681233dc47b987d71d9901a6025883d001620fc8cb806280cb00fc0328e971d6a0d7471c40659cba0d6c1af8e4080c71be49f54055807e3adc1ac8e5e809700fc00582810c06100402a804b1b620154031822902ce3c6473e81a5008a00fc753802d0d6a045c7c140558452015487381670d6a20c202ac03f1d4e36c40168f191e6a01240318055032e01ac448923d0e823e0c114803f1d4e3c6441f883d07f2101c9b386b506de394434b87eb06b21b842c08f8704a63d9a02ac06300aa36c2031cf35073236c202ac03f1d4e3c641fc840700aa4d9c1b88f8306b62d9c0de8f6680ab00fc7538f1907f2101c1b785431ca1009e0128077112d002e00e825d0016009c6d8803f1d4e20ec01680551dea11a43dd88771ece209440f86511f063e1c0dc86a500c23cd42888f7f0d8a09b4768804700ca2244447923d23e22ebc12a829b05960b6c19d80f11c45018602484bd27e101561808279103e3e1c0318f351ece00fc753802d1b1500c63f78b551781009e013803104ba09e2018c0270602002c00e803f103e018c0188d951b82369434f86bf00aa4c946d689730b2e4a5c94c40318016009c180806300620182031c40b080248cc2e14061803a207c3018401009601741c980610802180c025860907ca16e45c5937d037206ac72640618802180c02583930f1e0ebc41d83db07ca26f45708b0b15d6284c54340558ce63692018c4c7097e3cc2013c00b04ba007401880551d7e367440f80271e0a102c30184010c123bc42638e1112e64a5c8888ee918c616f4919839321c1015601f824f04fd00c600e800b0062009c3dd8825103e015403080630d86131c25f802d1e6214447b78069051a144c70f406991a247c491e8973175e16d414d87231ed5018e361801d0f7620fc6de8dc11b5a1f1425d8da50a2236e4034923d12ea16d46da86b100c501a6361821f04a2363401e87af1b6a1db438585b512ea29d44b740618d86180c20086ef12ea25ec91e83ab00c2225c02580571b7a09446c68109037e1d3c2898da480c3011c1734055803a002c018805500c209b47664061898e09b46cc40558c06100444b826d1b32015423085131d8900c601f883b1d2611a43dd8ea310ee207c328806104da00c47474061807e131c6ca4031807e3adc3018401112e36540dc804727e2144c74d400b803a07ec0058027904a0322005c031003a009c030825d029607840fd80910016011c1d7803f106e01a4091897512e625ec91e91f107560e7421b881f1d6e3604016823912aa01ac19f93e111f60e2c0d38f7280d307ec00e802700c209740a581e10062002c4218257044607ec00e802700c209740a581e10062002c3618221247a01a44b7425783c22962111c1e1012220ec3f88d5880d30074013806104ba052c0f081fb0062002c41d8d590d8600fc41b86ef12e625ec8f883ab073a1d141458f591d6235fc016823912aa01a420c82d8801700fc41d8e8f1d923b6475f821f0d3e00b43ba82670d7a11a4168800b12ea25dc91e8911103e255476f829b044625bc3858ed50f661ce443b84e10ca214f2111c7c5104a3b6a048c03103f6078400e825d00c2052c01f80911d623b6434f804704ad024601881fb03c2007401f8223008e0984048881f1d6d088e0fd86bd006207840308027003a00fc41f8e8f1d923afc016877505a225d44bd923d07562554034829b04ce0114735829d1bb208dc1118ed4853b0184706801d004e3afc23481e107f217ec07680770f1e2bac4e58af3079a0614550803523a9099e01f8e8f005a1af43ba92dc84c31af401f8047280247c44b98d830122209475a40918d3e095a018c1fb03c2007412e802700c2052c01f8d9d1b5236646dc8d950eea1a7c0488d89007e365436182d112ea48f4018807712e647c46d486030bf6207c6e093571b2220946de86651b5a094432b8d8d14a60ba2018c03f1b2a20fc6c28031046e25546da829b04471ecc358873481230b6c026809083f709746d8825d03c23d9c7a886030bf6199432b81b907ca2e320f0c25d01463d447b384c31b61074e9f0891a8297098430185fb107611a43d48266819300fc34f869d1d69028e0fd84c5098e) (ReplayFast.packedGroup 6 0x5e1ed80168b6b159c97045058b6a14144fb820d13b516d648e89fc804716d401189e686ff0dfc00540ef894603ba2e1c37d14de085c502437d940a084c4f98a050412285422c83a307ba48641be4505842608244ef44078bfa14121bec37d140a082450a944b13a90df622c837d080e27ca1bec5c306fa28122eec0db0aae4ab21bec37d041228521beca7714ce18dc34786952566205452087f513aa4acc5208a77082e073c349868f045235248ab830f14e628b43b4832910be1d0c510874d06fa44e22e1c45907462814349868f0d2a170c1ee820914ce29dc50a89d52566455c6a48815148228b43b48a730fea1d0c8b745c3940a084c4f942e787ca0b9a2d8c30f0b6116d601189db042e27ba2d8c5b107b6465a2d8c00b074627cc10c8a6e8b3b274410c89f289b318f4331427d8c6621220a4c83905121d0c1c2400b845a089c00583f109b20f5c1b8920d04f9048e2ce8149024642e20a4c387029244822ced1430292430a2c9c3e105cd150e43890da89b3002c2238a150016112453b800b088a28b426c883903a2002c221842d146a28846868a4089b326a431d801709b227cc1078a6e89b35274a4f885b1b0e29ca26ac8bb231d0f4e31d874c84fb0f4c13e44a189422882258c567131d002e1f08a21001611aa250ca730e3a297a005c411083e108c2398a3504fa1c0c5028a73039e216c114822d10e621a440e8a6f14ee4e5c3198a41067e1d34516800b0416285224cc0d905e90dfe115822d0842126c405840e848f091c6308a028047008c10c821513f9008e50182131491005e1bf89f306fe0e8c24c8017004605441f081a2835b153c98841a3834606bc0dc81bb1f91068e0d18fff035a3f320d1c1b70356423a0ccc1a3033206840d590848333068c7e681991fb912661d184698c7e46f20d1c1af0372068c7e344618ace4c421d1c3a30c4a0de44ea43a38746101e526821314090e963128a0e86d32094411836887470dfc4f9439d8d261a248ec84290e66126a1ccd2451b7d0e0e31f913486ff005c01189d506f218843128153063f0f940e5430f87ca465a186c63d299d0b363fa82cc85d70f3c383883085d3188433142e78e0609f216cc17f27c90b4631f854f0cc50b3e323936e8017002c9a542cd867e4db211ec23d04f50af602b805f12810aee0b48ad0823b1914251811c853b1144991423590ce190440281e129c619ac2fb82348517036c9c8427988a206d2133c30325350986066807484ab108c3128f9504aa475212fd1e91e862d3a12ec3e10ea5095e2bd81830b79095600480ed1915094e251824083b70a3c17a920303b60afa11bc28f0132038ca8042358a2216e2111c64110da112442a41fb9d2a164a0f0c64710a106d6321932300ea08020b3c625197d052e3b1873682930e0c1bf91228247430c1c090b2822f192c94140efa6924cda076c07705d103268f480a387e207ba048c807159d01a63e5926b0fd5019e02185b080cb10d431b91f50b51018e2b786310b41015631e906a80a74b6489a40418c8e1f0a013caa115e5007607681ee80170c6c18f88768003032411480410dce002c00081670d6a20c4000801d01dd0006033801d019208a402086e7001600fc41f860d107a180c2fd860900024e4c360802700a60d4c02a86e10d2e1a649928973252e4bfc6ca40558c12183401f86030bf64e4c0138e97107a20c435a93670fd638e42c081b5284e1772029c0c900ce0004304860d007e180c2fd9393004e002c020801d0dce0fe420380530fda16e467186f51061014e064806700021824306803f0c0617ec9c9802700820074114883f107a3adc37086970d321262013c03f0b2a165c2cc8eb700a6399a000c00b0082032400e8229007e20fc41e83f90c0620ec20386090d3e000435a93670d2e0dbc35d86e10dde16e44ba923d004e339c671823904be00cc66887f51cbd009e020869f0016032400e883d107e08a400086b50d2e4d9c3708067004e052478683591c89009e02a8f248003010400580c904521b9c41f883d00021ac434b86e11061000600580410d3e0324033801d0dce009c78f8f391f261b04992835b12ea25cc91e9297106208e438880011d02127c2ca8052804f002c020869f0192019c00e82290c061004034806300ca1b04992803d12ea25cc4bd923d252e0eac11b87110122377c737805d0212009a048c35b0f6236f2034c03f080e0fe40058371003a3392033c01d0082002c01f8ea31e2a1a7c0338f31264a25d491e928b1c9a4d9c7b88741005a36b2033c03f1d46002c00e80c904520fe420381670d6a0dc40348ce4803b00740058041019202440338229022e048c0b386b11ed600fc75180a31b5a14440168f6f0e821af492085b482471b9c26c8f30822f131c25d8da5098e045c05185111b71045e11481670d62131c6da86bd098e024403387d5007e101c1fc83710d3a1db438580a31b2a144c1ad8d890b6a25d44b9923d130608dc11a94351b0a0a6c6ce84fd0f76012a033c1170452131c25f8f7100ce3cc208bc2291b5a36f425d80671b49032602086e7001600fc14040919e2a131c6d040699e2a0d6c7b840639e820d6c786404b99d231c438e8cee8083012c00e8069001601041378063104636f2031cd99007e36546d0883f107a0fe420084070faa0d6c1b88063103a)) (q (ReplayFast.packedGroup 6 0x26a445f89d7088218ec31e855706f219ac2fb885b108e351c3f6873f0b7a54649564857839e07444db89ff133a27e2427ca070c3e29823dbc47b08ee1eda421d26f0a46536a244c489004920de42d800090230e749d9480b90b61ffe00086108fc311542c941b5836a150453041b5a9ae06d453a47ad8f46514a2a8c48f091a00442a845dd921e161a0dac1b50bba18941bc89d68bc704ac3424385a9ca09e61c288dc836b1f845038a17036a1ffc2f1846114b214dc13c8a23165a275a13cc203145e1c7449487ad14f106d650b87e1140e1894321892f126e478447281b514461c7420a82790192036c4eb42799446020ca728203145d06d6312842921fa02648ea80ab04f206d4517842d08aa29e442f87431dca211453487ed073a095c32a47ff88c2296429b847909d613b438e808321fa288a3f0ca170f5a29e44eb8203042651541458157145e27d43a181790ffe29a23ebca170f5b11544de89d68bbb082450344618f5a285c3eb89d70fc21184145945502ae177439f8a790fff11ec23b80650fea290a3ebc9d714d2159c06d87d68fe305e499887eb903e07223f0c9d70fbb159c98f47d7894624923e1c625085243f407691d48f770d1476b47b78f46251c2d047b388f611dc3fa85a88f63201499b455b8c46156a3d6c63f0f5a11823d7c11503951186259865108c10b464338805266e17dc16847ad8412281c4eb86250ace19923d5c20d010211ec5328a4f0b0e081c08a91cd140d11864eb8a7114b2118452742ff8c92529a171c259079e112ca1e82e305fd1ea61a283c11cea3bac01244dd89e2504492f400b8682191431481d50ae616e499b84ad00024c0c26e84df00151e8e23c847b114d1e5e3cb89891a8d1e6e02d92628f1704ac3a74789862625a20c2c643030a0802075c6f90476476c075888105261f8c113478589f652d23bcc415130d043632684d70c561414086840107f2080403a91d4821b075408686108eeb10a40f7476587f6483a3a9c2030f1d0ab631f854905591c3e386870e8e831314036423986be1f7411c400b80161d02027c00b009d0986005826081db002c076414b8016052a13cc00b04f106d600581b484bf002c12f4255801609523a7c00b0ffd025e005809680eb002c03a4735801629f215ac00b05691c9600587248e57002ca2146d38016512234bc00b1bed1a560058e048d27002ca2c468f80161f82344c00b253d061600581848d0b002c7c546738016393a32ac00b1ed9183e00587648bfb002c30745c380161b4a2d8c00b1b6516760058f168b27002c746454780163aa2282c00b1c4d128600585468813002c5a743a3801619521cec00b2a910dfe0059228861f002c39542e7801648aa158c00b2981091e0058ac28457002c9ae422780161a5a012c00b004904060f481eb07e217d410040238b0600cc0804017918e0942005c0230456091c11380170936002c01182e6802f0dfc12380170016194418782b10b390dfe123800b149908a621f91ec802f29bc0118229044e005c13d430f80460e742d842e78b622932005c0230016164c1ce42b180460b9a123c5c3149a0f842e18247149a008c005842108e611ac223887313a226e410589b4848f008c12382b1061e1412158c0230bfa002a123c0230452089c123800b088e0dfc21084090d0a0ac43d6827e848f170c526422d884e1e0a065c2891fcd008e4ea833700462754116833310b619ac065422d804627542ab878501971d3c5374023845a032c4ea87850ea61a4c3448329063a1cd41b489070a9a1a3c34a8023048e51bca3580db289620543bc437d814e18ac32680db0191032e3c28a4d13aa1d4c116837d01964cb43ba40cb8d261a3c34482290456089c0f980db0406512c4de876907e21ccc06584a1014a0b1a065d1372106472c02686c905b6032a1bec785045a1d4c4ea86930d1e1a24114837d01b6512c4de84510ed20ca439a84a10ce644dc84182db23950df63c2878886d315340538ece845b27541998a4d13aa1d4c3c5822d0ee90b2616481e8845b1d4c1be8867045a089c1d1842707b60da41b8478b8d261a3c101944b10ee1da42ee437d8ea627543c480db149a0df493788768f1329341be82468f0b0ccc4ea47798d261a3c32689270ed24f123baca15042229ba3a9c33713a91d3e526886314e51d263ac8e6c87470e8c43b47418fc21d021a0c5730c8a12ac1a047458c42521a17cc25b05f11d06314922b23cd1cee4308b1e8de312cc3784101820604022bac57500091cde37f92c2814707fc0fe85f50145064600a801103211c8e19494b0809f0764a60804e8e2321845c34705822a078a031c5c500c50976222825c8adb107c2b646f58766284a26cc62109b11bbe42e87888b270cd42c942d987a20b6212bc64904ad0efe22183be8b230f142c846eb8c761eda048c86701211a161fc868487d300fc74942a788320a9a19ec3e906790e1641c83848dd30744a2b46df883247aa36dcdd31df51b4e32291c68d9f1a9c6cb46bd87ce4b3a075c6a701d51aee1ee9402887310e476946a9866a4e0a351c3d1262d1a861168eae8a8f21942a3467d82ae094a33ac44910d20bf2130d37904c249ba2cec59d138d19ce4fd8a27042e0df4515465787e226f22fec4210b260ac224dc4290ef10ac634986890456089c15f82b10935) (q (ReplayFast.packedGroup 6 0x4dda111c86904451eb631294e28f57022ca8f41858c4a3e548ea8035089a061403b93228f47108c61b476f90d252723a5c443078e19fa2cec64b0b391cde00a857e8b3b21543fe859c8cd30f74721465790e6241a32ac86f16d1186e04d86728ad31c0493144f790ce489a1cdc74f073512a67ad941f0295120611d94de85ff0bfc113447b8d56052a23cc6b5091900264eb800909ee085410b847b08f21204254856913d229443199547128e0a2c06d953d28de055c52387b3147115a64ce84a9801213dc1058a168903002427b820b2896285a08bc1170e6e1672204c64d01b615349e243c9879649e217fc5791be5081631581d509ae191408e84810c22034406b857b0049059e22386490f5611c2004c00902ce29c2056c17b015905160f281450c7203b4204805b05fd07ae324839d0409059e50383c903d6059c53289d70c2a174c2e885c513ea2964534807b142e128c2548a750e0215a426844a9907218cc0e887a31352110442e94a5109228bc39f85530e950f260f583c902cd02b604d80ad004912162568240879329e453285c514d21eb433441eb82ce07ac50b83c9041e27d21e4c1eb142e31ac30d41eb879229a42e689f503da54941f983f103d6275a1e4c06914b2175c4fa81ed07e254e20f5c09f01260f22099c65703d9040609c85bb29fa1d3c0be81c280f70404a9d813702560faa034c64912b218a40ea813323ce47540f587e507e20fe42428069040201ec1ce41338c9215cc09981450c72363c1ce802509520bfa31cc6490ae618a40ea81ff23d203241ce8401275516f61448228821b0384086410182f254e4a9d810107f60fc406991d529461d3a230c64907d607fc3b780c882cf16f40b384f713ea083c23045bd82ce13dc527821913e9059e27b863902ce21743db8a4f14ea116c4eb41678f6e18e427b8a0702ce29a43e68137025616f450b81790ca916f63e6813b022a18cc41c81d10b7a29923e6c633107211ec23c8a4f176a4ff450b85f90c2618ac0e8844114c2229c4d489631092197439f85330a6a3cac52c47b789ee281c0b3821114d2285c0bc95392a760fec1f887b7020247544eb809f0bee044c1f547b7826e04ac28247ad8422086450b85ab13e91eae07682008edf024c1ce41b5889221ac0da47559e7e141231cc16714f218e4334ca690cea293a31cc00914e208443eb45a190e20cbc95b459f8af6060c09893e284c31d540204167940e275c0b3826118d607b4a9283f307e2027c04983c9001229c430d8a1689db070423bc17102f61d3a1e4c7a107d619cc0fe426182ce09841e4800908ee52ac5384477801211ec23b84ed022a04dc0958a1714e229941f5859f0b0e49bc521893f14f225143fa947681470fac05144ed942e168404f809309d9168632b81e889db19cc14543c982ce098423d847708f2074431c84f70ede19a45328a610f56031404183c90b421edc4a38a79126213b429c88788793055c0b18a43079207023d5c1150b7a20e43388a788edf185430b8a5c8cd3186c27b426182ce002431589d7156253a405381ef0b364fe41f983f114e2186c13043eb81a60faa2cfd53d0b4a0fae066802484c318c408a847b08ee285c5328a4f04c218542c38a790b3e24fc41c83eb128a1fb43fa85a11486055c1e883a68c37084452745dd888e164a2dec47b08f218542ee416782ce27d22d2c0d32a6d0fae318847b08ee51dc3d6888707d654422cfc86114f1097e211844704bd13de0048a7082cf00245388167043213da230c461142d1626438856c89ef285c5278461933a275a111c56d056d06d619c922282cf00241078a708013088c0048589109e22040da87cd02ce28243128f9927fa020c08a886d08f611e430d41678012213c0b38a06844700242c4884f0f9a118444285c714b6059c50040098b7a29a42c4800909ee29e431c87cd0c3a06d42c0847b08ee088c3f6859f128e02043d589f50b0e53540908a3689ef07cc3e684610b8e1e3a004c589109e06d4230800914b6284493f84f7191500263e685c7142e162453c81b519161f3423b800902ae190c30e846108f649fc11188430fda16944a380810b0e145c42788810f9a160423084770cd2188c0ef948f20a516260da87cd08f620e44428637111e073c30e8875127e1dbc44885c70f6e1eb42c3858502ae1fd408a81210faa002450685891415224631b88390f46251c0da87cd08c2284400481570f6e1ecc2e48a3d256627b23b7c46103e61e3c44788850c6e20e43e6861d039e081c43a893f03ba06d423d85c70f6e1eb42c3815702c61fb408a876f07c60702447c84f120e223c4428881036a11e45308a071f3209540418a1709da074443a892e911f213c309938e910b16f45344881836a21cc299866a8edf06d43e689dd13ca04843b789e290f33e3c53a487588f611e441c8637121921b64838a628f5b11ec23b87ac8f9b06d42348a648ac3158497047b7907218dc3db461b8c3613b43e6858690af24fc2c345bd8c7a16f43128667109f21cc0dac1b5149d16f60da8a4f0b7a213c53c886d2911213e33a89d88b7b16f4427887526e6274a427c1b5149635244e445bd8a82213c0da8857149e16f443c899d142d21e631e89bb19162ed410189b313821d0c23089cd08ee21cc8de866b139e145c28985d5230116f641c863b0f46) (ReplayFast.packedGroup 6 0x2c7429c8d9315a122fe45f89ce8bcf185c49a89170bcd273e1078c5e917f083c4cf88bf041e2af4319820f139a185c4e785390dde1d0c4d689af111224d4455865d0ba63084a3a8c4e939f083c4cf8c5c939b18a44e389c31397267454849c98a721bb24e3c215137627164ce8aa68f6f0ce43db499f933e2a4431489c5088e267c10a87bf154d27164cf8a91133e19da4e1cb4d1383082c59c49bb841e26e610a8bb2936f333c42e8ccc936b1c7460b49b3884653ba1dfc24f077d269e21f88391a19268e21089a1865a494a4cfc5430c511efe21186a889cf139c3df499b8666494a16bc69f097e0b5a4ccc05d0315265638e8b5893271c7461049918666477a4c1c0d7245d18a6314898304322e5a4c3c8631ac124ee96a893a878310a41e0439b802a0e6a2f1c1370bc503ae1ed80ea8c531384314488f8656223a065c305019515d641e8574859b10ec1664475925611d2130c86504c11ece20f87b28f130a3c3c443998c8a0e62166c15d0599014e31080528c53260c314853504322e4431485330a6a260c10b82190a7208444c38b8f166e2d2c2308a8e930734a431489830a6a34824c1c8090c5214cc4c38983042a264c29c899093272fcc2308afa93232fac57a84618c92036c145895b0192060c04f8460930f128c7cb498596f608545f4498396fa14e45c249818c32185c5e5497d8306061c3a744d5851213524bbc7c50d0122ae38e89768c5318a410c8211169a18a410c8b61115618a410c8a912896036c145859f0306061c3a780f70aa615644588ba912f318cc5cd8b91174a225c94048ab8c52086410b8b38873b0e741004267882a099a314c62910132e1c31cc20f188118a645589bd05160fc41fe8183030e18a43a794bd03d200f41ce4629926e2e1a094c55301df04a440480ee8b3f18a43248639013e0322051c6490b3e028c04f809307d60e740ff40a38c92167c0a180a3073a0fac3e944d5883a073c19f84d48287109c0a181e892ef0c143ca4973841e30e23e9d1e907fa1f4c06449719eb61f9c113496f903e4f624b6d0e104824384a834713907e4972094c4a3286e04a2372c8090dc90b0691f8b53058104a625186450252256c9a4871292bf0f7c141495d8c8e3af24adc4a3128102c613f80b1245d255e5b7820f185525463228201030614123e8c683285d182e30587d0929f00d49fd493f8c2e2e5a257d365095d1da628586108e271c4c3b446b3a60a015c46642c58bee1cc45a285b8857f0b1435982be8fa318243e8840e9277009440792388fab0a443ea4939a1c2207436b94330b7d24de10a8bf4926717446ac492f95fa218c58e492b9256218c658492b9a8a21746a0435183060d4248ec54505851a8e38186a2922b2194302454b89ae152c2934417882e2a9a489c1d923f902d605a8b12921f128c795847b09a1241616282c300764b52481c057245923c621491d48f7749f4a4781e8878b0f143dd481b901e1dd2398c5f728c91bf63988729044d02ae1bb881b06dd027621a843f0139026604c80aa8497092c16146f78dee1bf411348ef895620242df40ab81560e723e9c5f9247115e62bc87d2918f05f4463480f8132203a06fc6150c2e3112028c0df00a223b61058aa691cb1e3c29d928091ab05f488242b78ae6189c47640df81be228c02840df856e1df406f405180a22af2466c4ad0b7d232e1088afc919314d494048c782e6009215bc0510cfa0adc06f94a10cea1a9a462cc5f117f217462e48bb9576083c54748a3841e2a4215bc051056e19f239dca89041e2aca33eca910cef083c55e42b781be31ac5898add01be0f8c18c80510cea528455e84830e6e476421e8b1d0e76230433e82b70ced1cee4d794a5163d19f618c80df0e6e0144460893525021e3c15bc2b70132097a18cc1730256071215bc737018a1dd409585f70bf2097c1489239017e19f40fb425faa2e009206fc05115fa01de1088abc80a3075c3249541114610a48ec805108a20a3c8f4820101be0e740558f3f03d21dd401d85fb057e0b1c20783191fde042a028c8a300ee111c12f885b00a21cec15b86a7963e168642e8b1c84bf097c1118b1e8abb0afc16186a720c5097e32491d904be52ac31988bb15ba2c4c58785d30b42157458e48bb976a2a42458cba9115b21745d2473b8e7611c203bc07711572bf43aac2191521051621486290eea05148ea473b8b3e1d5212bc73b15f901de451887f1151016e43f953b02f216fc12b933100b617dc01280770ee922a6a9c83fb2a7605e407086850bc6543a2aec6ef0a721572451d2e325d222860bc9416913b18cc377853b24f64a0244bd27b0ddd21ae4358972901f02ac01244ff840632da1e0c3c104760d145c0880f1dd63c3c27f48918dc22052447c70307ca4c9a1c6c38d13551f360a587cc910b1a1c91d4881a622145c93f47978e861e5a43fc4291f0121e63a1822890eb02642fb86850ce6044a30dc64d27f218ac08693910c360322122c3e3088e382c43489970b3a164c37f82448fb7111c2c98737826e02ac06246818fb6264c340434d907a0d32007c73709250026004800e90db00244b7468180121a02435c00912d92156004887e830b10a40c2484fa9722132421c7e30fce16c23ebd48f24fa4c3a3eac4df1ef11f3640b8dd08bfb3d1c2fe47b790e24ada3d9c44910d2)))) (q (q (ReplayFast.packedGroup 6 0x2bd20adc75d0c72088c23887b5163217343df86390286063c0ad886921ad1ed63da944b0c7108e6352823882b705740ad8c308f7f050c58794550f691ede10c89728c73050c6b186330c72050c23889c10432085410787b71a4a30e45f58af528aa33cc56b86f502ba1fd44d58cd7110e256476e8d228f6f1ed40a1899d161d1ed6107814318911cee56b815d115518e631c81431ac518e631c875d02862184107885b1a5231245878339256d18e610c81431ac61d7439d8143041e18e4624473b828611c410787bf0e761ed466b87b715c51ed637a87b519e61edc576473b88e2050c10787bf187230a439d842306721bd49298c308f7f2c6469287b7188d1ed64d98d288ebb050c10a8c048c73162469441438432050a2f7c8631ae507f61018cce828718e42f7814303fa194423a944b125d18e62f781fd0c72216c9ef4639938a17be4dd85ef0c7207f442d92908cef108c2374659884647722f7c143122e07f2192c41f2545050e0fe885b0286236419294851f1e050a192c1430bde06d40fe847112ae37340c783250cb617342ac90d0803b38941f891090ab21d64325852b23a24bdc1d186fb003a1f022f7c1431f1e047a192c15d02b630ba0a1c1fd0cb219dc3df825708e2196433b87bf02861ed46a28d3b12b234cc67e815d0fea263444389ab02da1cfc06d855905163a742958dd31b3e017c34a41438cb219dc3df81fd0286095a143c15d0fea3b720a1c8570286196433b87bf03fa11c4a9f875d1a7633846a284190b9a20e467e815d07660b3419f843b0fea23ec48088fd25de252439f85a30bde269c1f78cbb050e0c9242bc1fd0cb219dc3df82570f6b515433b477ba43e3b7232cc9bb138a24da192c3250f69050e0fe885b0cee1dec32c821508e22fd412b8d3b08520294a3a814303d234cc67081151a8a15bc30b89a110ad050e21480a50662050c0f4813107d603d24d0c8f9059a276a33bc1fd13a2216c86d867683fb08640fe47a3860e2c721e0c83b078107f63d189a103fa088c4e2c21513891e8e10787a3188211c40fe89cf1376083c7c787391842108c1078c5d0e3a21a4951818f186a057486e49cf841e31524e3c86921b51e8e3d189a1841e2bf40fe87f7a89631023d1c1fd041e271c3d1822315791e9621092cc8f47112419687a288db1084196886908d9174e1d794c483fb08640fe8afd03fa2c7c0fe85d308e22c6433b87a50cee16242388b190fee1bd457348ab8fea534a3d2c5cd0c66185c455865d04061e92455c53916391e964b091e10f4a2b723dfc4470f7d1fde4d98af08f4b1bbc58e45d383fa13fe10a8aa683fb07f46a2899d139d07f64eb81fd0c2e11c431985d313421e944ee853909fe173432e896123c21bbc56b89de89ff13fc29c86330c2e19443778743135a26bc44489351156197463e94750fed277668a8d3915ae1fd437a815d1356337c44389591dba34c23d2c6330c2e1e9429c89570b9a083c32e8c2f1e7625824d0c5d328aa18e24abc20f18751e961078c3e8ba7275c0fe820f0f4a2674319861708e2255c29c85d30b9a19744b091e113b9174e23889570ba6097461145d38a7218cc30b86ef0e8626b44d78889126a22ac32e8c1d0ba651d462549579a2a314c56b87f50dea05744d58957110e25644c68c4c8f4b083c4eb81fd08e226744d084230c66185c62e853913c2173432e896123c21bbc3d28c2693c314e42118633183a1c746c987a51845277656b8c348e970ccc3a549a1884626824ebc9bb13ae26746a249d793ba173431889bb03fa185c4ce821517e614e432e896123c22b5c4eb49df8406328a4eec471130a08545f74985933a26ea3d2c32124a507f62a181fd1a89169e39f8e9c83fb27742388543130a34ec2e6953f0c2e036c2ac9455040626f4145809d07e2055c0fe91d50212454c07e852b0e7e1e9442489ab135e221c49a8cfd0cba1fd437a85351dba169c4ac8d328b4f134466a41fd9d3a250439f8497109226ac4438cfd0fea169a0c0c44d030207f24eec5430c71261623885432a7e08545fb821517de173408f86170ab251541458bdd02ae2b5c3fa89ab135e221c49a85a70cba125c29a8e99130906062d281810e9e03d24edd45519f9276606b80fc93af51545ee49d58a76346a4e0c85d1ac1181642d860508e925e62db882a8ebb1d7464f468f8e3a3502238c47104061a3a390c3250e411a3e4e0897916990d061a0868e938308444bc8b8708e225e412e89c093a72afc42e8aba8ebb218464147218eba1c824e8c20f139125e610c8978857f10a4052831724061ccc214828f014a0afa4bcc20f12f1273606780d500492726620886118bd267e32293e90c1d25e6620847104ba26ea48bc20f11891b2e60d885d182d18a61f986ca88e318a433a8470917f1c74456c5390bce238ca72447188e22c3c314899d115a11c45cb48ad88e2083c624447188e22b74314899d08e222b45b048bb8aa646a2456c4710b43083c6134471933e18a42d088ad08e202fc5d4899d00a22e9437789ad11d6032c5ac48ad8b422ea42d0899f115a18cc2d0899f117e014453f89c9117522fe2d088bf0a721bbc3a189ad111222ac5ac88bf0a7216844e6899f0c5251d44bc8553065a526245fc99f174a1686314899f117e16844ce8b1e8b43245c4ce85a0922f18cc4ce80510576) (q (ReplayFast.packedGroup 6 0x3e749688475008e1bec6bc8d771a7e332c21a9455114d0f4e6bc8d7718b20f4c66542ef85de50b235ed44b0d7a21a4a2386bd8d7a1bec0234767a02e2eb425d90048e8f17542e78d648e7b00f424846fb9a7e083462c46cfa97a009235ec6bd0f720a1c37d891722111af62ac82870eb221943de428786520cdc39c416d850e42a40b642c7a96a0b1a33dc17b0cf51a5e0b891fa8cf705c4158462f860e0b7a2b8c32d287d0faea9d85bb07d5044e33985f70bea08040ff83fb01a60fac34b8112850f18dc14344e58ab2549a166c0cf2a85057631b82cd0fea05743bd44e38f5e078a21ccb17135623f421c449b934e26a223bc3d12775119620e950488c70c14a7b445f8a9a03fc4ec809685c70374171445d8df2089a229d2a713590d6e31d8d70847b08241848bd92a361af2102c645014e075426b854d040a1e320f5c4df03d508be29b84ea8437105447940c3819a04b40e0407b866e4dd2023cd5f1a7e030c9fb8d770186061c023832902363162023c0c3008e210443b8475030e1ce49ee903300f608bca578c1519963264045823d11be344c31791f680f74f740c381dd0436230c449806d0a6e3164665807b125218dc6b740c3808e061c1ad8d7701861644214887f014a07a43df812b1399030e42088770e724f74061435b808e061c6bb835b0b220fbe052842903d204ac43f83ed865203d4148836181ae00921adc84110ee11d439c93dd041230541f2916d08ba18ec1ad8ccb0dd232621adcccb193233b41ad88de869718ec21f81630fea05b497689ad07da4a9a17cc55301f90b6627184e512510a5e4de828b07fa05bc0ba8673056252f211fc435124108be117823e85270f4423b81c884f30cfc1d893fe847b1d0c183885f047908fe42f8eb3184a307c5d88c33060e1d0c11e422fa8aa217c7598435184a307c5d883070e861c74144808b045e237c46e863711ce314416f824f05b108f61448279045f1c743d5415f8652046e14580db02de05d415880f480eb01d40e44047808e34fa083c6ff047e0a1203cd525027613b2023c187008e01e46bc8719289631642c88329085202940f480f50256035c482407980f235e206ac31704b20d2c3c483cd01a901e66bb94cd065201e442d83e519960224083830718b254c43678d130e661c3442d80411ade058c1f2859d07e216441948ab710fe029467680f503d20a441d88075217101e603c83e518b2041e194926f26f6382c4cb80d3019a05bc11e4079820e01e41838cca80f308241948079182a113c4038ca5014a17d4a398858820f0ca4665830707ca041c68986cf0e660a4c2c88429156e029424d81e919da08bc08a841307620cfc1b088f72535041e194844f100e164465280a50bea03d407f851710b1011e6bc80471aed02262328106810f02248ac4047808e021c91340c3863a0f940619159020f118c8a040c386123262044c45f22d9021e023867b18b232640c38047010e0c249ee8739063a0f948a0820901860ec41f2831d08a603743b390f7052e022407e87bf29e20be440b83a31bf62f62061cbe301130f9418e80dd0ece1efc17c878b039501e61f29141182a344c1d88078810f372c023cccb030e512c62c80470b2201e61198cec808f030c68983b1193210541838cab030e1ce49ee859103a20cfc1448a6d07ca400478e807907de226c0418089010e011ca9287471ad215c40af811b020d16461048c1486b7020ca7e40c3aa62061c70580c306ab082462c40c3a7ba1ce40c380c3182a33b4a7e84770b21030e0c38e0b18b2061c42d880707a22504665818710b6201c038844f06b638741e88c99060e10cc0e8841305120d54474898b26420b7c19e87950f22030ca7a85370d3e1cf21aac4131296220c1aa92b886b70d4c1ad8bbb1d550d6e1ac835b1caa0c447c849419e3a332c21981d10826113c183929b1232246c4738c9927c2387419e48a788260c1c94d891b1932343468940d581aa033c11ec23d004921562a989d88f7f0c7407a474790aa1d1a2e9d4b5200104b6096813d0049134e2a980f685230a44a5e4187830e2a421f3c54f09460e1697b9332830f061c9b98ba2830f061c54842bd8516036c15e8e9d26d225020c3cba31a922e5c5c38a9117460e144d08b2d07ce2cdc30f8b2d166e073c321944b0516036c2ab9455030e2e9c0ab898f16ee1efc5cf8839173218dc3fa8ad70ade26a44d588a7110e134c95a85a887cf0e145d189a128960f9c5d1915716c10f9e59689a10c86155ca2a898f16f2061c3df89bd07e20feca2a828b17520f9c5d041878aae036c145818703060ac407b43e782ae165477287f5032226ac4d8928511fa223446d85d307ce117496545d3860e4a6c2e98b7093432a445c38b2d169a082459c499590ce02f21c2cba313422e945488b97170e455c5ac8b61132a1054184828928962ea43a19455137a2de41f889b30f7e0e124d9c08301163e5459c48f391e653924d0ca9117462e1c5a6820929f22ce24c3c0f322b125ce38e86e891e723cc13349578116237a49bc18f21890e76324839c922f05541d149018f3614b247dcb790fea2e8214ac3f5052a37a2098c4271b3e04c43a781ee91570ec459442c7a8fe0b1a42bca81060e2a123dfcba9174a217c5c347b5930e34a22e6c64f08aa4dec7a18eca82b71ed40a1815b0432) (ReplayFast.packedGroup 6 0x10cc089802f06ea0844238835702022af21bac3751881059e1088c488227059c089842a861f21942b184d70e921d6432591091006035c29387fd0ad20c3a1e9c24f00f50f0633787c0861f0c3c3de4167805e3154089c167005e19441e080ab07ba044c2d0884307a5168632283dd0ac654d4a6484ed81a204b40e543d38e0601ec3908799106107c630c8bb282cf00bc0f883d310c634ec42d8f5b02ce11c41ee892b016702cc020416790c6059a059c0b30f9107c60f8802f08673154215c2111a7507c601781f107a735041088c5c83e30434017842b086608440f88357842e2eca0f8c47107ba0c1c3288101221e04e4028833b0e7214840f8887707a507c640284271eb61ec470a85f70c0e052c0f88e0f06ad10ce10883c1042e08b45d9442b805e3104215837588e2082c57e810117e903be32283dd0b763d6c251855301de0dd426880d706221bdc158947f0ff236da1bac55301de035c068947f025a0dd2215c02f02cf3104105816707833864a4243bb8f62154c303890e86d3107438e808b11590d8e29c89d4821b328407cc0f9005e04343d983dd199e309c1058bd315ba513409c8c6b018a17fc55b8101068e33041b18083199a26dc6348cc9195e1c7429c8ad70bce26ba05dc41f01761aea1a3c13909da53f2157c75112e1044e1ee880d02fe1c0c7ab94de80430f5401083ba80eb0f540e5811d027a034403a410d984e084465d40f996c200bc2d040bb87f61aa2055c22d072100be1a3802f0156267465d40ab95ba00be017899d015500be0178ae6815700bc1a38ce0806f19342118923021a3e9a017c03708aa26f4017803706d202aa017c037015600bc055803701760cec54d899708aa50642c940bb9bc200da055c037289602aa059c7e7029502ae01b87b3006e193c22a883b03ae4ba4937937b1e86109c9dc80e108e21a540f480b307823cfc3508deb055e173439280ab104a249a059c6db016e1ea201bc347006e10cc4ce811307ba0fac35e80b317ee34f46a180f9012e10ac3578d2b083a022c38e8d350b8a24ac45640b38d7a0faca9f83dd0186044c0eb86510d5e036c32689bd051603e404b83fb07e210040b785a5016614cc50d87df0176137c296868d0afe381a2d2c6bd125502ce059843f0b4a17f44d789350cba17146988d23088e31ea2fec6ef15ae33ea2d2c43f1a7234942238c7c8b1310fc5f98bb917d6136e42e8447860a1dea219c03708660d1c57e443387aa177409e81ca881317142e58d1c806f0d1c2048037133a10cc5c487110866136c5c444338c72059e1168bf4806f10241a3803710b615b41a3840904ae00de57e841f07ae162459c81670866111c33f841f0c9a3e9c1008f4301c21a54062803728763b2a2c4c44702b617f45534433888e17f20b3c4710c564ff40b381ee881310241a38215133a2e1a215c99d19090efe3f683be881307743268409042a4ba45498a8f088e1bbc8f489ad017e23ac0658ef714fd0bce179847d000110260ee858925d10e6e39f8408817b10ac05e434788660d1c334821717b605d606d864d137a0a2c1f8816f02ea1d3c1cd87d30d090d1e1a3944b08650d1e33485a5068d1dee31987430e3a53ea2d2c2170cd210cc1be8bda868f18e45b84135868e04d40888b6a82ef15d424385b0818754f41e181770b4a030a334c433289619a23adc86317491bf63778d1515ae303a07cc425137a0a5c1fd80f88cd310cc10c82170cd2218460d8113175119a610b86fd0226306c10b86690df91c862b19526812f51bc04b466982260fac3578c11181651ac145866917c9025e06d864d051605bc0ba80968dfb08645d482170432136e59c80a312b22e6c5d0945505162de447d815709b51af606d84e48d5f0f748fc4113a40253f404f809302250fae1f5813d02f2070a04bc54d2652025c9e284d326d119a60ab85078fea136e56b90a913190da6937845507ba0da42c9872b11c219a43f187cc88672b9c3aa83dd029a0e9a1e9c2bb22b10e9e10b8aa686d311542ce8669027a1f82177cb1515ae2bba05ec1d71076115405e892724de0bbc9bd407d8c76058c3fa807c85c30f7c4af827b0dfe1f3a169c5590e4109be432875b0f8108f60e592a51069011e19980471a7d0816a2d85750df905ee26b930d24cd011e67682e1066e08141d88d1328aa0ca464c831d19960a241db8ba30762344c1d78d770826011c1808c5903a205ec6bc83d3294a1ba431d8743045226a438c80bf129615341b4823c82f70ca4023844f100e082460a80a70c562ac49fc83a70f0605c40bd83f307ea00949cb84db274e09bc07888310d5e141a102c329040a080c102804706fa104c170830119964a6c48c88e723c2246c64c8205066e35dc60a81cf289635e406589a71dca02fc7cd420586520c04170841318b210cc233891923c20cdc02385910d7a18ac0ea8d77294a35e4738854d09ae0da432588850c224c349e280d701a2166c173820505a51bee2a694bd06c203da2c8c59118b11af618e8cca874f0f441d383f30f050b86676833708ea216c1808329063a1af49bd80bd124e3b9c0ab873f0fda32ac64c8ccb1a260a2446d88ff11d60b8235ec33708ea216c0238c5904123054053862b0f060fc42a693ad0b390a1e3158204808f0ccc676831d0d7a0cdc23a8877008e0ca414393dd1f3e))) (q (ReplayFast.packedGroup 6 0x2c6405d8179115204dc0e1441f98b62bc42838157272203842f1831e86d32c7c177c1750175048669d80f987aa357205dc0bb16260bbc2d580bb01f2080c09082171632171457e8add161e2b441b48f8f16390bbe05d8021083e2b3460581cf042e2b9457b8bb51632080c177441f817603e4090820318b600bc20f8bb51632106c0e78af115ba2c7c568843b067e2b5c144883925e1107e10b802102d62b1c56f8af51072193410191f715aa2ba404e84d482432a9c05dd44b0242107c10b80bb133a51bc69640bb883e085c090849b133a073c0108cd90406515465a8cf501763c6a24dc99d1a69107e0908c0d28de302420f899d17d9107e0108bd7177a10641019455179a2f8420ec30305e30ec411f412181f22ffc1788217133a04821eaccc9192a10fc22d84471ae50486010812107aa20e420e8203137a51bca2a842d1a4a31f465b84d519ed10760178ac519b50f56090946f1a7904860e786310b8a15bc6a2883902020484a2a828b02ae141c6798c75231e22cc45b890d12861792178c99d28aa080c07c8bff05e2036c4de946f085a304c6008bbf179e111c2728c0e85e3040431885c501b626f4145842d02ae107420f891912c219742838bb70a660f5429c9527083234545f982f117a1107e2ca91e1128a2b5c13e806317921cfc24b87730df910762e28631180e2f1c5f38bf717aa0ec41338919123e251449a80630cba232424b85330a722ff474c8c1887ab10645e58beb17be0bc618183b1253503e604b82f101f2085c1228afc85df2b6462d8b1515de126c17740f985e2073c04b8323176a2c64101802f15a22c7c56e8c5b01f22bc2191c21715f90916101824485e3025c55340f9934e3c6a05dcc7b134e33d2055c65d250217145fc40218042186430a861701560c8c05d80f912b208b4545820f156903e605580bb0ca20e441a983ff083e03e4178432382b62cbc4ac8b9281770d4c1ea80ab8d5e17f4010c35300420c8c1ff80ab04065212055c3230156056c05d8b4d06460d4c1eac20307fd02ae1a9832307fe0084328820301550c8e1a9810104660c8a1dfcc5d18820e3438e8309130e46a21c6cc5d0a723122191c0bb004208a61ab8c4083eb037407a416b9552085c57f402186a600841ff820302d507661c68ad682d70d4c01083ff083e05ac07cc3d729fd01d60ad8b4c80430d4c0808075289a02ec1a98c21189205ac908834701f2008461a8c5d086e1ecc191416b81762af203ac35302021ecc1ea80bb06a62af4908845b0d5e03e403a8c2118ba2ecc62f85690c620a24182841d087e111c6c387430f1e08a462489a90396157c05f88b5022a5472080c203005d02ee107821101762e1c119917501771ecc108820f01762e1c0b5895901760844699816b017607644658101068e084467e85ff1a7507661088d4482d745d405dc20f06a6107c1eb80bb07fe53fc54840bb8466107c0f9835307ae02ec1ff94ff05e102ee20f820b06a607640b580bb08b621c403a8aa315522c442ff8a9c83b3082c3578c0b06a623b490880f900ea082c0ec94610602306c3038289182e0d4c07c843d00ea18d46c38743135626b4114888711d607d416f83bf131918ae2238c048c0f082c5e241d984162f9410585ff183505ee0ec857702f517fe0b185068bfb399493845e79a76058c67e43c392c2478461a8c5f15ae31521a3c3c3068d173637f8dba8b4b015c94745a19a162b5c6b6452f983621845fa44898e222ea2228c4b922f910ae02e827e83b73bcc0ed87710eee46ba0edd1b90f0246c206cc0d908a2075c18b828f084a1f640548ddd03b50ffe03a810d005e122429785ff0856082c1ff8b390b2a25646b3848907fe14bc3d988b10b421694a748631127e197429c8ba48b4b1ecc458896123c216947728ba48b4b1ecc5d445a1a9d22e5a297c3ff152112261ff842b090708445c3442b969a0ffe107837507fe1ecc31c820f29d22af21ffc219041e1944a4280ab028630e2179c6870d06205215bc0d701a212220bdc83b0c9614ba0a6c02f16990476383828482271d6c5c340ef98ba218c620407580ea044c0178c55041e082c5d08c1107aa053204fc17b0a5901d6089810d005e01d415b84e108e20f5420f83ff013e15c419682f30239027e270847107aa0ffc04f80ef0416305c270847107aa0ffc04f80ef041619d45e284e108e2027c10586cb087a111c60d43ff81de19d458e86a700a2138415d86350a722b446c98b1e85e752ec49c8d9a81df107c270847107aa0bcc1ff832d08d60fec22486bb0ad203bc3c743ff85e619d461083ff085a26421ffc8c518ba0c8e2238c5e85e7014433a89d3157614e42418aab0dda2afa15bc4e12a1a11c208ec2b700a101d60898075023a082c1798c0507aa027c58742f385e6513447642f38b7616820e0c9331ad9027e09c94fd0126027c46381c0823b01d4089810d005e228c08e85ff041e19d4458411d8bfe083c23894e90416047459882f307fe264208ec20f08e253a4105867516760c8ca5289af126a26b4475863511ca11c42a694e90646083c1058b3b023a02fc06587ef065a52c215bc32d08e501d6089810d005e10ac55e8c49004219d415b80750ad21e3a2d0c33308bd15a64628c5d18be2274627443381da0722215c113005e11c455e94e906eb26e45a64113805e) (q (ReplayFast.packedGroup 6 0xee882817302a600ec117c3330239059e0b380ab0416302c2e28c1082cf02ac05d8264815702040b3822f015600841f1874b223e0ccc170831f083e24e41dc828483db312462f863304e5059e0558081004211dc1f1911f06660b84a0b831f02e6054c01a803b01ea0a1406e8938821b0c140a440e58c661e7c3c740ab8102116c04080ab0ce2039404080ab02ce35ec6b98d6b0bfe1d2c68a40e582ce18d407286170a7219744b091e1010202ac117810d0e9609240f685a0849302041ea8d7483db020401080bb0c6a08bc29c86170cba1a2c216833305c2093c3a5896111ce07441248289060a0b7405f81ec849332bc2ff8cce82cf02ac0728081017619c4281822f04e5043605580810ce2008405d80e5185a02ac040822f02ce0432117c42302e30f8ca7f4167804210f4677844719e102ae010808101ca138439c80bb02ce08bc0558b03049102ae1058c0b041626d460b817107c6082c30b853918360e9c055422f845e18c462a422f9766185c270838d045e313a139c4e118be0e3462e86ed184d059e0b38c2c845f09cc8c740e58102116c04080e529d208bc6ae808129d252ac6ad80810ce20204a7480bb054e1c7c18083211ac618d46b08cc105121e7c43c878f017e154c14980f6854f0204a748d090bfe358a117c08101ca53a411740ab8882110c31a8bfb0a761e7c0558bd312c20c84a7f88bd23c20fcc1fa872704fa02fc39f91ce8493020433c8171841630445f28c1b0bfe302a0b3c20b17b50396072808107c600840e581c902e2054c1f1803d0395039604080bb00420f8c0e5946d0392037e08481948103037c641808101be2bf2040c2e301be3504072837f05e2092406f8d3301761ce415380810ba21e3c29c868f0ca2059a040c0bb01be310431a80e505e2092469982a70a721a3c30b865d0102258c2f6893109d50bc6072819301be34ec06f8d330c62037c2e2856f1a82020606f82a70d1e0dfc39c8617004214e432e896301020bc21d3c55323310bc667085870b0a0d7c1ae83e5177643e2153c0df06fe34a206fc21101bd074e0ab941681bf02ec06f8c2082cf059c0bfc64709464fa41dd416790ee22ea06fc21101be02ec55e40df8422505c01080bb01be0394616817302fa1d3ca928c4f02ce310c2a984a326c5059e0b380df0176055c0bf82a7119217a42f5863305e230d462f842f067e548ca908c5d184e074c3bc42f1876230d2153c0bb12c225ac47c888d186a10bc19f83b10ef20e241e98c5c828f04ec2b981472449059e1bf80bb02cd092609d92250072024c46381c281bf039406f819382760c7a06fc2110176315405d8abd05c6064c05d824906fe0bc431880bb01be00841c684150cba30b462e896512d60c2438e8889111a1e5439f838b054e30d21c5c42f119d0bc61bf822e8327064c05d807680f30f4403c419383260b8e01082f08327084407280bb06fe19440c9813b244a21dc39c83bf1891064e10880bb0a060dfc62781930176037c05d838d0cba171462a419392c20f0c8f08c5d18be10d40c986ef04fa1fb4613873f05c50dfe1bf8afd0176084455e837f81ca0da63c183f50b3604ac9fc80a70df50d5e2b48c26861f548c1874101866e0404a9642f19776537a165c5cb18a90a9e2278807275d08be05d8c4883fb02ec61041ed8a720a241828419117e1974041896309a604cc3c74179a31e22e423241338e3a0204498822f0bda17c41538584824308445d940e581ca02ec80a82288203537c38184e681cb02ec1088356817702ec080926f01ca03840904101817604cc0808b190ae605e4242953b01c20dfc0e1416b867e0ec49654147a65e1f940a34133826602ec0b581012a4a4aac0f683f30f420fc42a38013024105ae30d8133826654340808afd02020e9a099c13302d604040fe8b1d02022b4408080bb0576549404181ed082231ac31888df0406316c0178adb15aa0bc456941fd82022c7a0b5c61b026704cc62d810115e104ce101802f026602ec080816b07c61cd42ee416b842e073c0b58afb158e1b7c56a4133954e0406a25810082430f943694101a8d6040463c809702020484099946b042e080c6848caf087e111c68a845b19f904ce05d813328d62f92090c10128d63462080c2cb02020da410b80bb026651bc5df4101812e0b2c0fe8633020210ec05d838b039e085c1018463134e26a442387ed25820482231d46f19910e2e16580bb026651bc60841fd859607f4a378c9683fb02ec165838b093607f4231845b1a89126e05d82cb042e0e2e099946f18250b2e05d813305962f1410b899d19050b2e24d8ad7135220e405d813307160b2c017833f086e10649f0841d039e135422d8bf489ab02ec099838b086e0b2c017833f09362b5c4d4883927c2073c20c841d012e26742c4449b993e02ec099838b0936118c22d82171a89118e165802f08320cfc21b8097042e267430c81cf1a56350c045871d0a72119423188e30be213ba24dc13318350e2e1018c690406025c4c08bd303fa2b5c08082170832080c19f89ab11fa26a445a87f50876025c145899d02ae32cc1c5808b075e138a20fc3e306662e741704369992a2ed464142ef88260bc205dc41f01760da42d582ef1632171411182030c36378456d833b0e720aec8a8436986d2107e1778b1286d30bbc05d8369083e) (ReplayFast.packedGroup 6 0x512c077814d19c2392c3258d2100c60fbc64140638f6a1a3c6998409040a074430b859510b632ec6a085e719fa0a2421e8305026623a44a3898b00c626343f688510e7e0b7c3c98381097e0f942e9407b83ee07a200ec01d00f60404a74848906fa2742080c07b003a045c2a1848880f70da40c98100803b0c3c0da801d289609745a68211003a512c0da825d170d00760a68e4b00f600720a6c85b244e053212ec0bb0f6d053642d865905a624aa06cc01f029a00bc5b8802180ea0364010414da89601d41be899d04ca007c22c821728aa0a2c0ab814c82e3083c1ba414d96562cec0b58b28825f2e1c1088b4c80eb097c4e3801f08e203e45d0825f02e2097400f80f9172e0a5c07c801f025e2ea403a80f9003e11045b08b5909b62e92097c171052e097c03a80f9003e268ca3a8273175203e4097863505223b9429c89af029a4cea0b8c075041605c214bc54304bd0a465bb85ff173109ce5b18b5d0bfe2d7a132c01f170d05c600f817084bf007c07c848300e905c607c8b38829b11c46b34075803e03e45a6899d00ea080ca25801f01f2053407c8471051651540ab817080eb007c03a424b96a2085c591417196f22ea45c3816b1741007e0508003065a007c072c3e305f2024c954401f803e082c00180a1065a10843b7845b02e2484c3c783570142000c19684210ede484c62f80a108b6000c1968421242602540b883e3003e18640e486d302fa039462e420586c6349c29a8d1e82b716ec01240a1803e082c05041218c9602a42a6862728b6056c9d68729056e0e8c9e287630296081420292c68143000c1948003023602846204107884a1aea080d47f29bd028610b801e80f7438403d409d813a32f421b8cfe809f0a5c0508a1a803f000c00f83312952013a069c331094249bc9bd80d3019a1cb40b786730562092a027c01f000619442ac80950662120403d888f07ca041c4ec87232a4e040402780250da614942d885d90a3a18b440087cb069d007e001801f065a108412f8c17003e000c210832d0242097e05281e90e6e08e607a81f7825602541b0412184be000c00f8421065a484c3b78239176618d41f1846b085a14e430b8c1b0dde26bc4608935012a1974a0b831f02ae04240fb8121017e1e3c07a85cb0142231c608425f80063014124c54d0e4508e65e98003003e10840b8401f803e000c43f80a5085207a409583ed0005048695488550561007e5fa801f024108be18382ee83b31fd40ec41fda91e0b1a0f8c4310c5d0076432801c838318dc39d417b82262e8a0b9c4130715059e2eb874682bf154c230415b8c4e05ea0a9c42329fd050e2108570827f18d41ad412f927e061a094c35307fd045e0cb863881f3065c0ad40bb89c2050a04ac095052102b60cb875c810313e426e403b8bea0b12019c0330471007e0af80038176000c00f820b1841007e0018081007631ac5e24003803e082c0018081007631ac55340038076020422d800307c6072c097847d0e6a007c6358c17015a19e460d40ad888218ac0568bd2800702ec040803b000631ac05540038102116c0408679003e082c01d808107be008419982e1282e017436980bb01f20fc41f9801f18d62fec5dd82850dce1bfc37c8003258e089c08b8c1718d614ec60d8bd3060a1e5a00fc0812a1a007a076d52d01da549a08bc761059902b619089cd05f1007e040803b18d602ec00f80aa813f192c26b86270a9a05ec15b809e803f007c0408449015a00ea00fc0bb18ba020401d8c6b017607c4010801f06660f7c1709417063e107c02e80cf045e0a143c786f9245e11dc62f80e585960392067c26b0771007e08b83f10076020405d802106420f7c65682e10da6505c12c801f019e550c0ca94b717760a1428886ff133d045e040803b0176008407cc171223e0ccc1ef899b05c2505c18f805d027e04bc0ca922f12721a0c35c40e581ca309a056c3e310d2045a01dc03b1926054c056803b15a102b601d8c9b007602b431a80f901020f8c21194ff29d2059c647853902e61744644863501020f8c21194ff29d2323c29c81730b8a19c40e581c9026e325409488c682e7185432e889718d1059e01d80f9010219c464f40f98076181c056c1fd007702b401d8b12815b02b40b9808100420f8c5a188710e021ad425740ad81f2092401d80810ce20f8c58f8b1d088202b458c831903822c3c2238166815b2c740408671163e0f8c05d81ed04ba2b74223831f161e072409580ad2439092605d803b157907069fc921d0136097a0b9c0bb02e60204a8681c083db2af458f85ff15e1070605d808101f219c401d8615163e2c74072816784ba2b720a9d50d010103e601d80bb015723b455e403b8102116c01d40938866072a01dc0931ad602ec040803b0ce2024c1f194e9084653fc0f681531ad9024e01d808107c6072c09b812b084653fc01080ab04be11dc049921b0bee17d44b68248815702ac01d808129d2059c2e2842307c653fc07c808107c6072c09b812b084653fc33881c084930ccc17041c19aea097c094c0d10251059e05580bb02e635ac05d8081007619c405594e908460f8ca7f817303da07040a9c4411ab6111c662403b8076054c1058c0a807702ac0b38081017600841f181730076072a0b9c5d10f1d054e05d8c4f017602040b380ab0ba2310c1f181cb0042))))) (q (q (q (ReplayFast.packedGroup 6 0x31ba089c0d51a92082462e40d581aa044c0278bbe822751ac08980f8822f188c2b04113a2ae04040278bc682032f6c42f8be5045e2f4a07ccd49182d03566088bb31a922f6c07c8bc5182e306c42f827901aa2f9207ccd4917b62f1460b8c1b17a6217c18382ef17ca18fc2ab8379131e17dc2fc85fb063e0ca434b81e701fd03be39f8557298d036606e85a6809f155c027409b8276026a035c02f163254ec035953881a71c4c1a040cd8006316205ec0031af1026e9fc81c3279e026c46340af8006326202dc4fd291d00960178b1910fe016c010863d0c4a091c333817d0fd608dc6be88c7119a009202dc02f1632016c0108625048e1914333881f2a2d016e001802f1632016c05786b321fa2c6a057c02f163221fc21487d5118e16fc300873123aa12b405740bb8006354205bc003267902be09b812b127502863d18adc80ef0f741a48124805f00bca8a8020805f2b9c010802f2a1600848e980210a820f940108077005e165405780a104061f5c09d952525564c3c0e280b7032902be01082470392017402b8157005e0a3c42d80770f5a0c4c17a85a5085a1cfc57e8b1f0c6e21244d588fd25f62bc2055cd210b8e34ca050c3a5004101de01091d307a201dc09d81ca813f3504641871d1a5101de010885b074a0004017802107a201dc2a08625251a18fc2ca809f014101de9878f9507ee04dc095807681430084312802f052a0f44225859503aa02dc0e5813703ca13cc1a693bc813f18fc225862503aa10a41478247069a103c00d826301ce15fc3b4876480ef00941f98f84805f0084a8a802f15cd01d60018cec80d70fc46f240518e3a086a01bc4b300d500be56e802f0042189432a80370042189401792b316d21eb457887a310b60bbc58f4037805e008412a8afc805f0084a708add005e00843d18abd163a1eb458f885f05de2bc41e891ef048e2b44374854102d100be57e939f0043000c58d401f8216115a00ec0031a7d0066a238003803a000c10b82110432006400f807500a210d403b8b21004224648f0839b04f90086001821700ee086400c82111642007c01b8b3306ce2c940108b272a820484594801d00ea1164133817304960c1c0178b3680ef007400f807506fa007c00e80750f060fe42cd80370032000c10c82110201014600c8003043202f201bc01d003e000c10c845901b203e200fc0030eaa0066001801d003e085c55380190006007400f8076805f158c054872f066221f407d80af019a0e72001c0370006034c017899d006e08540018b86805f07740174003806e044c00e8003064e014203dcc5b15e1014600e801f03ba02aa01bc01d006e02ec094807b00a2027c05080ef15210286028801d0fb6000a028c07b013e007455e820f1522000c6358051065e2c4c58c871f03d900de050801d006e02ee5538bf5003e26740174037813e04a403d80bb1522045c1078037157902ee03d8b1d0c66007400180bb18d6047c02894f3161e2c4c56e8b190a7217143ce4129803a2bf400f807506fa2022050c09f02660282010c01d003e008409441339a8a01ec60d412f8ae607ec1724121876e22aa08fc01d0efa000a089c01d003e2bf2077c037022d02f604f8ba881432c7c04fc0bd013e03bc22a80a1137a4ba2050c01d013e028405e8323154d03be05e809f003a19441c880a1077902f6077944b017a0864077809f01f104061438b4681f3007400f812e81df02f407780190ea903be03b80bd817a512c00e80bd003e027c40440bd813e2bf200cc01d0032000a05dc01d23b2000a04fc01d017603e404f94e91309027e04f80bb044613fa05dd359003a000c4e58869017501ee00e807a8177112433b801d000600ba03dd4e900e9007605d807b003a1a9a05dd2db00f6007412b4019817a04ac2f180bb0032203a05ec87f0b260fec21481e910ea475205dc64d026e04ac2f185050fa501ee05d807b003a24ba05dc0bd0176088c00e8aa701a7085454840bd848a02ee00e809f815619c433e407b9f1e00746f08afd04222af400ec6d100f6027c42d865108ea007405e82fd07e218140778783041602ea03dc09f0ca2007405e860501de45d404f801d017a01ec328847510b60bf41fe83e5282e0c7c18c817d026e1e2c36740bd8bde34ea04fc09f01a602f424482150a5d034e05e809f09122744069809f06fa11c204fc85b01a61a8c2ac885b066e0f94381809e81a7007405e8d3b10c235d205ed107017a0074108952318a902f600e95231a750076368801c805f05c44e1401d805e007405d865108ea082ca2580ee81772fd44318c16805f1b4401740ad8ce607fa04fc3c12a4d00be017801d0a5e1af410589c880c7036ca93402f805e018c0f9801d023d018e187801d005e216c05688d9169900be0178211003a4054017c85b244e216c00e802f003a08a2017c02f01a60d4c05e401d8ca2007405d80a729d211d40318121013d018e031801d017653a4089865108ea0534094859510b6040410780ee82034dec773859b03224c1a05dc063003a02ec08b88b081770074031807b10b61124199922280f71ed405d811280c7007442d8063223e24aa031c3690ce208cc0c9801d00c605d410880ee80c700740318d330b8a154c08080a5085221fc03d84d282031ed439c8c830d1e196c8cc4063803a512c0778211003a) (ReplayFast.packedGroup 6 0x25c092830703fd04f600e830701f1044e00e81e5042604a204bc3050612044a028c217133a025c0ba946f00a2537409e8141091d079e9f381e7228e131c8a441e7897a12fc8a74117a89602ec0f38223022e061a111c2290446356442f80bb038251542188307241208bc23389191a0e0524644422f844651541da8d06845302ec5968bfb0426088e4ce8d2083cf51bc05d855703cd085e2ab946f03cd074ea5a891c838326740e991570382085ca258229198e2d7c65a8cc304465154653422390be10d41da8ad713622234109877904462f32114c6430aae263a111cb2d18c9085e0e091570aae4cd466241c183a6070410b8223061a061a111c04f22ae53e41098bd28433216c8d34217a2ae33220e0d44b009e074c8ab8b610b9215bc8ab8ccf10be07048ab9455195d074e3b5944b0aae51bc0e981e7857a0de20e9c5571436036c8ab85b51d3a4c4c18f803525e906c6439856c834b2204645419d86660c6c56e416f82de421c86581b11fbd05be0b79091033640020b7c1a5033a3f420b1c9931891050e5e189b51805047e0e9820d023d04fe21385c08237090c17f410792fe22bc92140958652085408d809501cb033400e820903c90256072832d08420f9423583fd012a505c18f894f118d03964ce80cd028605c4196842107ca11ac224813f01ca08544ce8249017a085c0b5832d08e6216c58b89af118226ac44389a9116a108423583fb02c61e9c3c780bf1c5e07940f3816f0c3e041c07a80750396020c20d8704842f1fd40b5421590fe0294214823903d108462848610808f0d241ee887a8007000c02341878006061a030c00300c1083e0018b488417000c9ee420580060a620ffc00318cd07de0018c2483db000c29f41e78006357a0f2c0031829074e0018af8839f000c2ed41c58006177a0dac0030bc1064e0018cd282fb000c6814173800633e20b8c0031a2505be0018d6882db000c6a5416b800635ba0a6c003170504ee0018b6c826f000c66e413380062dd2094c003174504960018c7e8243000c29e411f80062a32089c003197103de0018d5281df000c58240d381a6479a00dc01100360b243ba40ab8e5a4e0204fcafd009f000c69f8557000634fc31f86650006027c69d804f1a4234fc31080ab0225036693e803d109d027e0018d3f2912000c69f8d49000634fc31e80d910b6013c69094cf1a52027c699813317ea350429b81210baa2e1c433946f1a8a310431d811f1976361c4d4894b08ca320c194812881b3000c2ab8d3e813f000ca2e8d3e809f000c69f804f0ace04ec999404f9a76013c06c87f6809f000c09b8d411a7e159c6a2804f188203dc4d7866b10b63b946a380ef1975013e001804f170e04dc6a08d3f0ace190c8ab898f197634cc3a1816d13b5013e00181371a8234fc2b381250cd617dc311862510b62fd406c8c4122ae32ec3f88d3b1436013ca25808319061c5c04f8d450c6e237a06cc12501b204ec69d40d9800634fc2b3866b01b2219c6a24129825203f206cc0031a7e159c335885b026e350409280f7135e52946a380d9197504ee00185f71a7e159c4ad82d104a64cdc05f80db1a8a19ac0ab87ed1882216c1b641378006159469f4133800653e469f412b8f864dea094c0031a7e03fc04180db01ba310465d812b02520e94670866b17ea216c8b588b323c2352498f8d41294a3512095c0031a7e18fc07f8581299e523a094c3dd012504960018d3f0ace4a32089c0031a7e188c310947f0c4a2fd469484b3291e49dca5a812919060494045856b20b63efc262811282530ca41614125800634fc3128bf50c4634a4641809f01164172090c11324fa077c84e40f7800634fc2b380f7170e081c9798bf481ef000c0908d330ade34fc2b389491116230431b81250dd602fc07b812919fa1fd42d48497124904a6041829307a22fd40e481cb0c3a19ec08a871703c504962ca815723f6179a090c0031a7e159ca114113a91e415a080c83d107e089a07cc003199503b60018d7680c702a42f94051803a000c02885912896000c031876b00a2011c23a8ced182a0d540018d6f1af218dc209876b012e046c1018d5f27ba32644ab8cca80c7000c0288d770006014460a85590412018c62c40d58ab20c7c076941680a352fc025c0d501f2012c028810119e2317ca359157022e34646678d63076205e4045871d1ada086c42d857c8203035410480f880a335246bd404b81aa03e4080885f009608246758c5528d6455c08b8d11199235741d8808b00a1012e42f84151a9218dc104863f0aae15041bc898f0c26012c08f830910be0bbc090946b1a12342c0bc8cae80970a6c61681130096455c04588df1941044e2a08ce8820335246b984151a920824a44885b18ba33bca3591571a2a107466640f99836304408980f902022eca089c5571a922f6c60b811f0a822f4c4b98c04820351ac8ab810081ab03540898209192a013c62a411f81ba52da089c113193e0354089804f0412317a089c11301aa047c321828b137a155c50d837902de10044c785f70bf2079c18f411f8a82047c1048c20823f047c1048c2d28ba0de430981219892217c31b8839039e309c6278ee50ade26a44d788f5116a0b648b5411f862e155c9d141139a92044c08f804f1939047e6a4811f2996013ca358d4918ee074c0b5411f809e)) (q (ReplayFast.packedGroup 6 0x68e0ef8a7a8327195c0c3416382c631720bdc5ad0b660e3a0b6c1d503ae057e0b68aaf040e2a7a0adc1cb0346061a0aad26b08f104ee0e1815e827314dc05d403f807e48fc2a284f12469011e023876b004204ec1f2817a8163063c10790bc80ef10ac05840478042064c04a819303fe1dac42d8021027611d402780af061208a411b8803008e1ce40aa815b00ee04e4a0f822682b704ec01080d781860392023c02102e2080402380d7215e16740ad814a81af153426b864b0a5a035c276415b8ffa1f8c6ed82751059011e2a684d70c96056c2e693290a4e167406b80d102960fc40968046846f1dac42d813b2a6211d2114c76b10b604ec913847483271dac010813b02f7064c0bd4223841a03320c9c193009d07fe3b580210276013c0ff819302f507fe3b5885b0042000c09d804f0186039404a836903fd04ee42d8018826704cc1d8813a82eb13440ba80ba83b31f1401941d18c7607443a194a50e9a0c144d688eb067906a63b580d4833f15cc50e411790b60ba205dc78f01762c2408b8d5482fb241c0c340bba9ae02ea08cc1492079009e1f2802704e24d1408c416d841a084c54a4119823209b41c9805d245e05b49d1802082db09c40be8175004e16b41c9805d02da4d0c916858d0316067c41b8906831712440d4848e82fb0e4c02e81190ea648ba0b6c05d02320e4c101922e8233009c37186e10dba0ae2088c64700ba265c4b68111031503de08c80ef81860e42013c027072643841f29430804f09c41c9824f02ae0ebc11184d1045203bc013816d02fa03dc63981d8804f08a41118393046e009c64585d925f1009e90a827109a2045c1f28026846f0e4c1f2818e81df08a413884d104460e4c1f2818f022e03bc27b8996845308a411b931f01d908de138839300ba2194134826d0f8209bc058422981aa09c426882230726093c0ab83af046e19ac42d8228846f47fc6a6422990de34140ec8d56844709c40ba4217812a008208fc43f08a6212a06ac021023e04a406a80ec823f008408f80cd0d7a03b208fc0ed042e19b410c811e842f085c111811f832e047a111c21704330834027421790e203b20adc2830daa192c13d82432832472410b852d01a2035c0ad879a842f1d7c0a583a31eb64efc0914201a1c2192c26b854d1006260c29441ff84161ce4043411b884e07541a294291026257484586dd0e2a25c408d837082eb05d410b81ff0446401a0fcc3df039507ae87790ea817f0c8405f887325a502fe1e3825903d61fb4222832124a611cc9e983f510b653b40ab8969093202f405f836d019907ae1e5844b0c5253fa0cfc62309ae0d920c9c20d0042060e06180cc829305240d9819f1f6d052681d81a71f690386070849082631b24a0540db963a01fe57e885f163d004e06d81490a56155c79b86490a6204c4009807f07e20fec45082ad030e4e440c191a712de4f6440b80e12562053c0d1418995aa084c54c41839f2a02646f441498292036c03f81f911420ab40afc199030d052601e81318262036c324853109be2042098c07f03f214142bd824080ff01fc4a8807f0c9207ac298407f81b60e1403f80db07ce26f4584407f81b619241f389bd02622284156818700fe05241d6815f1042068c290814e82bf061c01e848d283e086405a818880ff036c45082ad030e01fc412803d034501fe0eb80db00fe0fe43248201264614341f389bd02620ab445086610c2216bc246818726c220a43eb803d0326507c10c413180fe0fe406d81d703024c8c286933481c300f462b407f81b64c8c06d815f0aae0bb403f82ad114203840988183045106267e681891f9508a62378237030d060e0eb80db081614340c082ad0aae038409881830a0a228432486610c2216bc439854f0aae0ab4114423795fa08be1098aa68453100c0138187007a068c4128829247e0ddc0c98219816a086425e84bf214108660dc9094832748fc0c99007035e3f2a0c9c1a3104a20a424694b50d320624811901f204240947f4901d0f8a1c2c1b586c5043e21aa0c4c1af09763f3a0c0c6212605057e1c280da821f09fc14283950f3101fe087807f01b6153c00085fb043104c631287c31bd1043e06d838501b6192409883e72a820ab408780550b721484305410f83ae036c32482012646143409883e7081e0ab408785af0c221884290413183ae103c324820127d20f6c09841499212199a098c18906a103ee1da83b70325036e05188a10042030c4ce800301da156408980db051625f407d40a38042267405188a10225030e101822901b6267409e80f9018600743b5884110be1d0c43b915b0d1a04c40a4946f133a00743b580c3027a217c420887701f21d0c8ad93130d1a036c09881490226036c2cf837d02be12320a4c171108205ac75087f522b904c6061899d2a7a060408940c384521dac4ce884110ee007421a885f065202bc20a800306020c741ed80f9018605c40a489190ef20ed4094805107d61c1c9b28833047a224414040c3863a03e43a1800307b6267400e885f065202bc18083c5089a0d14061816b1dd618dc2de8113017e47a42fa81308453512c05e4223842e12dc80e421782ea07fc26084b5201107fe26284c308a105d63b38bad098e12f48bb416782ce02ea044c5f90de5021e044808682a3219c3209134824b15cc2bd8150812f) (q (ReplayFast.packedGroup 6 0x81c085c1830041041e348810b1cb104060c9812881e713c498e406d97520186094886702f901261f893d4808b00ec0b983b3026d00de82b8fbd025a4162017c02f163100ae4148906804f00ac1428fe3004e42b487481a7006e43cc03090e5099643a47f18027215a069c01b90f300c2439401580bb00de09ec10e8ea518c64d7c3c29277109a08ca01bc02b1fc643a413d80452112012401b80f2809300ac08e4045805609ec7f18027215a43a40d38115038e061c08e80379fc643a41f48e910176050403790e509f213c498d8c6280573f8c874802b025a43ac4108fe321d200ac09690eb00da422401390ad21e650341388107070e437a015c04921ca132c7f1806d211200ac02490e5004e42b402290e9034e43ac264806f0242503401b8895075648dc4bd81b50de2160c3bf810121e207ac87641219fc601b4844802b004e42b402290e9034e07144a98899006d01b602490e51fc643a403690eb025a1324090417b87ca061a090cfe321d201b4875812d004e42b40d3806f02421d041d5897b0de21e1c40f90f482433f8c874806d21d604b401390ad034e50340e2895311323f8c87490eb034e1d02036c04921ca43a47f183e91d2201b405d80f300de1aac01e84f10926143c98e406d8092132c87240499fc6009c856804521d2069c0a0859900c20714879894d252e070436081d2804f009c8758fe321d20fa474886ab009202ec0a0806f21ca242c289805f209241a42878511000a133484485950b5a06cc24e806724ee22542c09237039d01267f1802721d6132c872817f099e01bc11a8187045601b2013c1bf004e25ec1d581210091009e0138fe321d204b40df847d0dce0fa47488eef0de21a7434d90f121da194c27d817b09ea140403793b10a3e0402013cfe321d204b437386c10d86439486f84c9004d04867f190e90052412427e806f03721d02024c93d075606fc2708fe321d204b43738235006e010c834812100924392090c4c90a46048211ac2351fc506fe7f190e9025a1b9c0df8311211206cc0c3817f21ca1324037823b21be0d0c11c83ab0d3625ec87686f10ed64e74080423b9fc643a409681bf062242240d9818702fe439426486e7004f009c14241bf8dce43c434e81bf050908e67f190e9025a1b0c777897b07561d020dfc23b21ca3f8c874812d0992009c86f86c31dde25ec1d58343211206fc11c423b9fc643a40bf82398372061a11bc63d246904860378101024108d60dc90e882ff43a40bf814083a72084875417f83a6133c0bf41d3892e065c874806f02ea08d4355803d00da224c44a8911246e06d42c081d2846b01240cb90e9211200ac01b8895246e08d48788583036908d611a8497103205d20bfc04921d61b040bf8197125a22640364235832e08d487441d3892a13840e9423580c243ca0f5c70d03d508ce2a680208457224c270891103a503ce09680a321d503c600186250c8603cc07880c883af000c321805109620f940eb42298e0e075a10ac743069507b631e86210cce315c412815a8007030c10081ed0006033422c80e5041a0d1c09442018666013a0f6c1ed0307060c06a41ed866608040f68003065207cc1148215035203b4105804f0456086c04180e529fa08340c3422b80060ccc02781f302e20ed4094823301c908a619480ae844f23748f094a50179080619980030402030ca2680e4842b0c7407c40c381860352100c00302520804116811284030ce4a7480ed03ca030c0ffc207019907b619b81c283d71b6411541e78a9e19aa0f0c6210565074e25981ec838b12cc0e241b5896606d20e0c4b3093d01b6259806c82ff12cc96241218966048205dc4c3017505962e780ba82c3171c05d4147897e02ea0a0c4bd017504fe25d80ba826712e405d4131896a02ea096c4c70175046e26280ba8223130405d4101a23a07aa04dc09b028d006e214801a81f7523c0e940ef809a04c2055c32b015502760b0809c816707040614005807a1244249858b000a000442d8907038604043ab854b056a4d9c26b883f0b1e1a2441540a38d561cf2020c0bb24ee079a00ec235003a008201dc0fb02650076a9080410cea039433a801d0076010406680a30006085405940a38cea0074051804101a30334059c20d0251028e05780a308ee05c2051c0f906060f940cb803b000620141bd80a3076201d2051d13f22863fd4030913d21c22eec13d404181862454076403b87b608d4010880501660784323885907e200ec1fd837310461adc1b783fd2a4208d402080a31eb619d4068813f01de089c6f7823b0e7103be4ae84ab11de044437240d181de03b2059c03b0951010601d886500820bf40ff8e528147537401dc235007605fc010403b81a208d433a80a3072202cc0968675046a034405181650a9a0504402811b00763294432873904010506402926524f904b64028229046a028c06880b31eb6191c4028823025a21644ae83fb07e2376c28d85c312060b3c2a2412d9eb611ea068c2351eb620140108141046e11ec323885929920fec1f8812d0a3603442e14237900a08a69b38830828308d401081410a9a49f2100cf5b0c8e201423d885907f60fc41fe851b1bde1172059cf5b016507fe13082ae83bf175405d41d78ace07240e587dd02ea51fc01e8311092a20c42db82f307423c0a0e1c04701d9) (ReplayFast.packedGroup 6 0xc400c802100060a1401a895928fd00d6010800300320a1410b8bba806300d409480d10042000c3b780bd0042000ca1f8411042e02fc22183d10352070c07680c3019a02bc05b80f90c760a243a181d10fda047c1278030806b00d409480190042000c1f28283049e00ec072876f042e06a407680c3019a05c405e816b016e085407c403b81ca0084001801907ca0a0c127876f242206a40e180c3019a05c405e816b00ea0cfc03e40358252007402383e30042000c10b801903f223540188285019e4bf49088bba80630064010800312bd006601a803b020200ec018801904d609c401a86d70352070c061802100060474a74842302a605cc239922f1272082c39c805d009d00ee0188047006a016401d801904e206a40e180c30e0e0074631820f031e0184863405980b200c402f8047003209ac13880350352030c0108063084e08b409b818704161ce401880350352070c061801d009f083c0274063806a044a02cc03100be011c00c86ff0dae06a40108003299a4384917805901ea02a407587330c961c3a02fc01904d609c4010800308e6208c02f40619fb20504031403180320964018808f035203b404b80350042000c03080f7014e060a030c01904e200d40d48021000621dc0658060811f006413580d501a200c604780210e96006412c8271006a06a407680c30006032c4d18030811f04a401ac03507a2006406b87070dfe01640108003063e024c04780ff0a2a001206bc021000603f410e80f4806b006436b80c30042000c06b80df1046207418f94170dfe042402e8195245e11144d283f307ea15e409a80350c1e0bea09ac01900421b5ca0b805d245e000c0fa40df8042447c06bc019026a096c06b80c3282e037c18f4135803209c436b922f00ba072206bc01d008d03560d48021000610a405291d90ab9034606b804680c7432441490d6809f43747ef8829219606f486a401980c6013c4148018816f06a407680af060a03e2053c1a9038600840018ffd014e03fc07a85130abe452c0a09154809f018c010804f07ca02da031c021000609ec010800301a2018c383802101a2035411680030a9a03fc07e809308be044c2398823026a151206ac0d10d5a0084001824d002a117a068c707247d02de06180d0812b09fc8708174810f030c0108003041e24da03cd2630022501a023c0c30042000c02780cd02ba01e406a80b70ed6011c106887702520254057830907ca451203cc0210006021c2ac80e5034a0da403c819300060a4c95441a5825200840cec04f02f3030c11140e581860392043c0c301ca21dc010804f01860334001820d025202541b4873904160f34043415d8186039406a876b10ee030c0668021009e000c106822d02522adc39c820b07b2021a0a6c0030371030e0618020827304b48a4412b818a2e54983410d825649ba05ac1391639012e02580b51e9e04b46d340b5817604446d7404b809636aa045c02108d2057457883cb016a1ebc05a814d034a0774188808a816b04340a681dd029e02d4045c02110e64a8c21080b905761ce4045903e821b04340ae8af0829b05740a68af082bb0084439838316260084439815d0376061a0aec021033a322c0d8817910e62b9c58f815d163219ac0e0c5170a26004a0cec19d004221cc0ddc1e7034a160423c41a587c600844398835039606b4051419d830e081c55e417982f22af40d2802082f300840bc8151162505e63d9844900422c3c5738207030e4cfc1f195092656108458e8ad102f206720dcc03901fd066e0cd904481172c3c553808b15a106d60af8186822b0a847dc410d836a0082078c4f1007a4c7425240cb819644fc0dc8ff4819706dc0dd8ff8806307940188207060a07da063d245277d02ce5538abd0412027a024c3f507e20bdc28b804881230a8c7dd407390b619843ff405f9bb6264202bc11b24ee46ba025cf4b02363d92006c057203d000e02580030666003202bc13322fd0036106809e8007015c00694f9000500360068bb280af0804109804b80061504025404da69e0142025c04d0096000c0c383cd23f208a4a6e83cd23f249f2025c003009a02440c3804d0402000c23b94f9009501460288057027e051c80f4057a01604b48bf4051a05246bc0a09188809b061c1f2804d030e014400681c902b6017c06f4051809a061c001800d0392056c084819500ae0704492404d830e0704001815b266a08a493e400d80063524028804d001a000c19983291ac2187ca2a8073174a0c7c1f292190e2e045464d808b03c622cc8f081c10cd64c7c42d8d731af62b5c68a4073809a084c10040518a82000a026c0030a8200340268337182e000c32180f1131e1f5a026c0030aca000c2b3800d242a305a006d44b0382000c0288541030e5154059820103e60ca4180866b242a216c1098bc517ca306c1da841505121d0c41c84310ef2246448d91e111ce04344a588451b0e032c0f886cd0bd6013411094011106234446987c7114a031c0068073044a086c15282310e3621b2028c0510006190c2ad870703ad07062ab80028287050c5e2871d180906fe8db811b234106d643983248327523c07f4183838603b41058739012e456206bc8530042035c076414d866a0f2201dc03b008a05320bfc0cd02b205c20b9d4e9014a157209bcec713310486094811d83ca)))) (q (q (ReplayFast.packedGroup 6 0xae03880550b2e2c62011c00500a2024c008c0a302b5002607880a2800b021400b80110046002402f80b10126135c0238039020a035442d805d0d561b54252830b000a4c0c2ba879b12024efc58c802b00b21cfc0bb814b02de071c40e8ba5020201b41d488570f22027431b89891091002600b800900473dec35582b48013004400b80850046142401980430956045c0049277007e031c03a882a80870214019923f0a261444631855100f2019c05c4009810a00cc91f85130a12045c02d927d24ee46bc83090a7223641fc8e290d9020606cc10f804306be0022011c011002e021401180bf022e49dc8d180bb00ad008e0088017004602fe03c805c8173446c83f91c32266471485380ef23e60942011c5f90022005c042802300bb01748d14023a4ee028c0694011802e02148148db50d56008c2468491015e004493193030a1202fa011c6d50d5636d404280b109ae011c00280391fa2124c1858581025649ac7f88105203e2c649df902f02ca00ac7ef81272001005e04280171b6a407c0889019004640bc049803388f202c4284926a8047407c0889019020a36d4042803300e2143c8738fdf012648fc7f58509007e154498e8b191fa20594011403f81261424873811724fa04ea019d01f022240643e28093203e044480c8db5010a48fc7f5803f0b0200cc7e880678162142498e403fa47e3fac80f927d005b3f442c18032802f005c08d812d010a3dac8cc803f0a12024c08b927d005900fe7b58085016214240498551263a00b602290a2802f046c09681052332005c631912f0a26024c288907b030e48fc8dc802f222a0a3446888d7247a00b41d5895500ce0a6c05c905c802f04b408d91991ed6021405a8017015e15cc1084017816a021401f911500b64174289809301b241ec23c90a300ce005c8dd41798126123a082c0b1006a000c05b8105032505ae0b58179202604c480d4179817605048bd416ba342409c0999186827304e40b5410d821a04e40ed4041a4ee04340204171837a05040d981a7025a457c84b8ca9219d04e60b88141027105c67fb813f1ff5058e0b5816302e2051c83c82d5236105c67e182d52041058e8c082d520e504de246873d092204ec0ad8137079e06420a1c163040e050a070c0a701c105ae8a78ff9028e451a070c0e12062056a070c82902d605c4412881f0fa226fc3c290310d621604070813b0e664e5458c93bf0e1205e40be817b82ca05ea0bed17d236a42848d991b122261b1c3e2821f0d4a05f20bcc17902e6051c8c290952306076487f4173a042408c8128fe902e63f320bec35f0d0105e6096813f201a40447f2900f1f9605ce362821f0d3e0d7c4bb416b82d652d20b8c035029a4d3a0b5c0af017d059e0b182190575057e0af81cc82bb017c24641598202059458c41538162032a0a8d12d23620b6c83c412786ba049a09ec0b5015e067a086c05103b61e043b8918b028240aa003c10d000d01ce0398006826f07b4003402b8056001a09ac1e1000d04ae11b8006825305f40034123830a001a090c1ad000d047e2038006823b062c00340e181c2001a08bc181000d044e98f800682170ba4003410982a2001a083c995000d0226044800681b303640034105a99e001a07fc7d7000d03e63d6800681ef0e7c00340f589ee001a076c745000d03ae26c800680ab0154003405380a6001a072c29d000d037e1d6800681af4c4400340d5920e001a068cf95000d033e7cc8006819b469c00340cba26a001a062d4e3000d030e98780068183249400340bfa51a001a05ed2e1000d02de4c78006816b18f400340b18c7e001a057c621000d02a63208006814f21bc00340a58c86001a04bc54f000d024e2a48006811f21cc003408d8cd6001a043c667000d020e332800680fb198c00340758cc2001a031c65f000d0186312800680bf188c003405d817646ba02cc00709ae18fc31184870d25013e2a08006808f21340034045835e06ac80f4031800e18242fd8603081a1834018403b8aaa001a01ac557000d00c63338a0f00e500a60038625251a001c2a7831308520a3c8ec82c0804302d4587401b941e001a00cc0070c06045c0004007804206a401d8047006a10840038445017e006c0ea80a529d20064062401b823a00c2003c0f9006a001c023803b0062065c0d481c301da030c0108003040a033403a80bd294a26ac4d788fd1182081c4d181e502e205fc05280c5067e10e41d986eb00360e243f687f3018248b412793db07c2048a00cc107057d001e01d8007004211b40ce8030800f00ec01080030f4a00ec01094cd003a06a4076813d0062065c02380450186063c10780190352070c07680210006021c05890b9104a207c86090c30d3a1afc07b8021000642ec01d8031000e51d40b340078042000c01d80a52086077414d8eef1fae25d44bd8029113e0eac04680070209011e1ed8021000600ec00c8d9a807700d401d80210062065c02381530241011e1f08035806a027a01dc035013e00c4061803b03fe079201dc0f902160084001842324a605c40108003035253a410581c30e7203b4057830522b221a421192530062065c00c80c3044e056485f9343008e0f5c6dd803a808f06a40768305051200c40cb812b01060aa420c807480770084a748959092900d60bc8031825200c4010836907ca) (q (ReplayFast.packedGroup 6 0x11c101802c801b000c000808f008e001c02f80cd02b100060498003001a002c00380b101ea0f940c3816503be2c640008055103e032a000c003007600d400080e5011a057a006c0230016001c049800f002a0f94006818700220a3c21482c08023000c0ef803b01c6039c07485170a1a48fc04293ed00220fe402481170e7205c40208051004e324200ac003001e024c07180e70a1a008c005808507ca0c4c00693ed00220fe408b80fe802307a417387ba801f000c049800702f62c62003c3e50006001c0078011002a03940af40158022003c0058023000e50ac0478315012600ec0c3801f02860142008c011011e033c27e8039012100460058023010e00540088081016a018c0414015800e080c0058023001e007c0038029002a061a00fc03b01621c3ca1240158076059c028400f8006002c0118087010a001c007802901264fb4058850d00b2030a008c0a50101003e00383e1012600360748018800f024c011800b000e0f9400680a5010e021428680590016008c0428087000e0f9400680a50a1a05540078015091e15dc09a400f8046002c003803b07ca003428b8107038214340528085001e1234343857f00e620ac01583970275003e282848b026d00360018087010a539ca0d80b10126143424780af26064c740c6813a800f024c001803b07ca002c011800d0162003c008833b07b60f3c136801f000e0082015d31300260bca010d391026e49bc96f92310d6a4c4c1fe8f3708fe07ec0fe400787ca002c0118087010a018406f80072722032409b80ff11e24c4c04c931d00ae054200fc00300760cec04380850032018421487bb1682124434380c511e207bc155801e8033000c0da40118006023ca1580f70059003e1f080030076008c006800b02c6142c09c80b1247e021c0428adb079e03ec03b8010801b00ac1f08003032e00ec0058023010e0034058800f018a06249898081026d003e001800e80234c7409d400d8006002c0118087032e00ec0c48011001a018c40f8081011a013402a853100ae022a008c00300ba0622007c0610311002e008809300060f9400583e1163200440c3855102ca0064000800f026e1a0c0b681a103564efc0339084803302c42a8801790b6032a007c00300161544057858107c22c641f2818702ca00442888509016248fc000802302da409c80e9021001e019c40f80e1002e1c2c0b9401187ca013c00180230096002c2a88187247e02c42c0810b01da006458c8165103e20940708021233e467403781d9213a2c7498e85192335002e044800b07b60f9405a80230096004401e8125006e0184057814e806f202c03e4011806e002c0118089016a0f94029804b003a061c08e8095007252d424680fb000a02ac18993130022077c01f40378006002c011804b01120f6c1f28071030e025423c948f24fa52d400280370042029c03c89790086016a01bcbbb00de00dc1518074812b02bc00c930280e3002c03840898016022203ac00315a100fe0018b128017002c08f8075006200fa03ac023001620ac04983e50d6a04da005c09307b60f941f0885b103e209403a80e10002002c04a80048017002c0974095800602d428489130126061c2888513095a00ec0b6839902764e440a7881b02cd010e2748042806b35b46b5885f1a65008e37f88290045000e01a814d013a041405880b7092a1aac253947f000603f406e810f05d6025204ec10500be006a048c153091d01e60b58079012202748d280bb205902760968111203502460b58079037e409a03cc079016a03ac03e805f24ed01e606a807880570f94015408d81fe02060ea84fd01a2030c21380f30101004638c810500422c748cd808d10520042045c719020a05d480e850d163a0aec0868313036e2b748b3826d02a1015e0828b19020a05d427880e1000a143426f850b247e022c0c38057015a00f41f2815a811700ec0828165163a05a43b6918120420b5c88b400f8f961ad4308926b001d021e7b38dad028e3cc2042c087010a04fc0a38daa810f3d946d781411e650216797812d1b45020e0a9802b02f200f43fd8198804f009c14f8090804f0454013407180be02d4041406d815e034a02dc05b006a2c3a02ec0b101ed016e42d808c80b34c7493e4057808e00cc05980250575014e02f8082808f013c023808f07c620d418881ca808f035c26783e3009e0042004c035011e03dc004404580be021a021c1490232066c7df40338076029c046402d8012057a006c039007a030a004c08b154d0016004802d000a04cc0a09198800b00b4002800922f202ec006402d800a0024805901902620032004c00500120142015c093030d0026004881d0d56008e05880228013087401a800920ba00cc85180b1005620a406180450396068a015c6ab0047032c0ae80868013008c002808502823ce4016802b26ce09dc0048063105d00ae0118141000a00b4038802b006a015458c826b224e05940218829104e014a021d09922c2259c8c68823039604a2019c093014500b6002802302824404038802b006a015458c81651e720214381802d26ce00240548063232220bc1f080da805b160484c802d03b24632016d099006a209c3f4916106b2072c541402b8d56024c2464023806a00148058051203e008c4138821205e01c401587c50a8a12947f5803d0059) (ReplayFast.packedGroup 3 0x2a9c1068abd01be048c15d800c800b000c11780030026003c58980110066000c07c8b1f03aa013c4ac8ae70dea2c640a2813d00d20aec00240138162000c00780171625003e1098003154e000c0078011841a2af2007c0b100c216040cb80bd0062006c046400d80360384002400b800601ec55e40098006105a003c003009e018400d802f013603fa000c0b1011e032c090808f000202c404780448003000493b847910690006011800b02ea024c00180090002008c005803b000e0f940c3816516320074042800d00da015401e881f012100362469313002603fc00c400981620022000c0030002023c00680b101ee))) (q (ReplayFast.packedGroup 2 0x724008888702ae01942d1849702c2025c06040138066000c0278005030e001c0f9800b08b22c74357810915ce01fc58f88a104062c6405082ee80231cac0ad400fa4de041c28b8112801b0184001802500d5001e0278005030e001c0018aa70006082455e40058066000c007804f162602bc0028af10426) (q (ReplayFast.packedGroup 1 0xcc00180131626013c0028187000e228458c856f03e6002c006800908b22c74101800f01422b7403f8b1f05de08fc3a18ad70c6e1fd457383af1356) (ReplayFast.packedGroup 0 0x1013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36821 : (runProg 6 (evenMask 217) (s36821,get4 s36821 0) p36821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h68 h80 h84 h98 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3029 124),(R Z6834 u68 68),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4151,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1492 93),Z5159,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6100,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z244,Z3321,Z7165,Z244⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z4737 u8 8),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u98 Z1751 98),Z5460,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2505 49),Z6276,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z406,Z3578,Z7534,Z406⟩,⟨Z1201,(R Z4859 u8 8),Z1201,Z1201⟩,⟨(R u98 Z1967 98),Z5666,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u124 Z2671 124),Z6484,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z550,Z3813,(R Z7778 u108 108),Z550⟩,⟨Z1369,Z5006,Z1369,Z1369⟩,⟨Z2136,Z5946,Z2136,Z2136⟩,⟨Z2853,Z6662,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3087 124),(R (R Z6865 u68 68) u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4362 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6146,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z285,Z3375,(R Z7272 u108 108),Z285⟩,⟨Z1111,(R Z4758 u8 8),Z1111,Z1111⟩,⟨(R Z1791 u39 39),(R (R Z5519 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2527 49),(R Z6374 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z478,Z3619,Z7567,Z478⟩,⟨Z1235,Z4904,Z1235,Z1235⟩,⟨(R u103 Z2021 103),(R (R Z5715 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2757,Z6520,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z570 16),Z3868,(R Z7802 u108 108),(R u16 Z570 16)⟩,⟨Z1406,(R (R Z5045 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2211,(R Z5988 u68 68),Z2211,Z2211⟩,⟨Z2871,Z6688,Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z88,Z3211,Z6916,Z88⟩,⟨(R u84 Z923 84),(R (R Z4506 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1569 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z6192,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z314,Z3465,Z7340,Z314⟩,⟨Z1143,(R Z4799 u8 8),Z1143,Z1143⟩,⟨Z1835,(R (R Z5557 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2578 49),Z6408,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z501,Z3708,Z7638,Z501⟩,⟨(R u29 Z1266 29),Z4925,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5748 u62 62) u126 126),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2792,Z6592,Z2792,Z2792⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z3995 u8 8),(R Z7831 u108 108),(R (R Z612 u68 68) u80 80)⟩,⟨(R u84 Z1441 84),Z5097,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2240 u108 108),(R Z6024 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2891,(R Z6730 u68 68),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3274,Z7022,(R u65 Z130 65)⟩,⟨(R u84 Z972 84),(R (R Z4615 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1624,Z5418,Z1624,Z1624⟩,⟨Z2475,Z6230,Z2475,Z2475⟩⟩,⟨⟨(R u103 Z341 103),Z3531,Z7493,(R u103 Z341 103)⟩,⟨Z1172,(R Z4828 u8 8),Z1172,Z1172⟩,⟨Z1924,(R (R Z5606 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6446,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z525,Z3758,Z7700,Z525⟩,⟨Z1328,(R (R Z4977 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2071,(R (R Z5812 u62 62) u126 126),Z2071,Z2071⟩,⟨(R u103 Z2829 103),Z6626,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z688,Z4066,Z688,Z688⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5131,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2268 u60 60),Z6066,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z2975 124),(R Z6778 u68 68),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3033 124),(R Z6850 u68 68),(R u1 Z9 1)⟩,⟨(R u16 Z780 16),Z4187,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1496 93),Z5172,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z266,Z3335,Z7203,Z266⟩,⟨(R u29 Z1044 29),(R Z4742 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1756 98),(R (R Z5471 u62 62) u126 126),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2510 113),Z6290,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3586,Z7541,(R u65 Z434 65)⟩,⟨Z1216,(R (R (R Z4866 u8 8) u62 62) u126 126),Z1216,Z1216⟩,⟨(R u103 Z2004 103),(R (R Z5678 u62 62) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2681,Z6492,Z2681,Z2681⟩⟩,⟨⟨Z557,Z3826,Z7782,Z557⟩,⟨Z1381,Z5011,Z1381,Z1381⟩,⟨(R u98 Z2170 98),(R Z5960 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2858,Z6672,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3096 124),(R Z6869 u68 68),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4382,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5238,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6156,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z289,Z3413,Z7285,Z289⟩,⟨Z1119,(R Z4767 u8 8),Z1119,Z1119⟩,⟨Z1800,Z5526,Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6382,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z485,Z3647,Z7604,Z485⟩,⟨(R u84 Z1239 84),Z4909,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2025 103),(R (R Z5723 u62 62) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2770,Z6532,Z2770,Z2770⟩⟩,⟨⟨Z575,Z3882,Z7811,Z575⟩,⟨Z1410,(R (R Z5056 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2215,(R Z6000 u68 68),Z2215,Z2215⟩,⟨Z2875,Z6696,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3235,Z6947,(R u1 Z92 1)⟩,⟨Z927,Z4534,Z927,Z927⟩,⟨(R u93 Z1583 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6204,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3491,(R Z7346 u108 108),(R (R Z323 u8 8) u39 39)⟩,⟨Z1147,(R Z4803 u8 8),Z1147,Z1147⟩,⟨(R u98 Z1845 98),(R (R Z5575 u62 62) u126 126),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3719,Z7654,Z505⟩,⟨(R u93 Z1287 93),Z4932,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2058 103),(R (R Z5772 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2808 u39 39),Z6600,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4007 u8 8),Z7844,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1445,Z5103,Z1445,Z1445⟩,⟨Z2246,(R Z6028 u68 68),Z2246,Z2246⟩,⟨(R u113 Z2921 113),(R Z6753 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u124 Z3297 124),Z7083,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1017 84),(R (R Z4687 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1650,(R (R Z5429 u62 62) u126 126),Z1650,Z1650⟩,⟨(R Z2485 u80 80),Z6242,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z346 103),Z3538,(R Z7505 u108 108),(R u103 Z346 103)⟩,⟨Z1181,(R Z4838 u8 8),Z1181,Z1181⟩,⟨Z1940,(R (R Z5623 u62 62) u126 126),Z1940,Z1940⟩,⟨(R Z2649 u60 60),Z6460,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z535,Z3763,(R Z7717 u108 108),Z535⟩,⟨Z1349,Z4984,Z1349,Z1349⟩,⟨Z2075,(R (R Z5845 u62 62) u126 126),Z2075,Z2075⟩,⟨Z2835,(R Z6634 u108 108),Z2835,Z2835⟩⟩,⟨⟨(R Z718 u80 80),Z4079,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),Z5138,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),(R Z6074 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z2988 124),(R (R Z6799 u68 68) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3038,(R Z6854 u68 68),(R u65 Z19 65)⟩,⟨(R u16 Z787 16),Z4215,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1500,(R (R Z5181 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6126,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3352,Z7243,(R Z270 u8 8)⟩,⟨(R u93 Z1076 93),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5490,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z6354,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3594,Z7545,(R u65 Z447 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4885 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2009 103),(R (R Z5696 u62 62) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2714 113),Z6504,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z562,Z3843,Z7790,Z562⟩,⟨Z1386,(R (R Z5019 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u98 Z2182 98),(R Z5968 u68 68),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2862,Z6679,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 (R Z3102 u108 108) 124),(R Z6876 u68 68),(R u1 Z41 1)⟩,⟨Z901,Z4422,Z901,Z901⟩,⟨(R u29 Z1555 29),Z5249,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6164,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z293,Z3430,Z7319,Z293⟩,⟨Z1132,(R Z4774 u8 8),Z1132,Z1132⟩,⟨(R Z1815 u97 97),Z5531,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6388,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z491,Z3672,(R Z7617 u108 108),Z491⟩,⟨Z1243,Z4914,Z1243,Z1243⟩,⟨(R u103 Z2029 103),Z5734,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,(R Z6576 u108 108),Z2779,Z2779⟩⟩,⟨⟨Z579,Z3886,(R Z7819 u108 108),Z579⟩,⟨Z1414,Z5068,Z1414,Z1414⟩,⟨Z2232,(R Z6008 u68 68),Z2232,Z2232⟩,⟨Z2880,Z6708,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3258,Z6991,(R u1 Z102 1)⟩,⟨Z954,Z4551,Z954,Z954⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6212,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z330 103),Z3500,(R Z7370 u108 108),(R u103 Z330 103)⟩,⟨Z1155,(R (R (R Z4811 u8 8) u62 62) u126 126),Z1155,Z1155⟩,⟨(R (R Z1869 u68 68) u108 108),Z5588,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z509,Z3729,(R Z7668 u108 108),Z509⟩,⟨Z1304,Z4955,Z1304,Z1304⟩,⟨(R u103 Z2062 103),(R (R Z5781 u62 62) u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2815,Z6608,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4030 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1449 124),Z5111,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2253,Z6038,Z2253,Z2253⟩,⟨(R u113 Z2939 113),(R Z6759 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z194,(R u124 Z3308 124),Z7127,Z194⟩,⟨(R u84 Z1024 84),(R (R Z4703 u62 62) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1656 u80 80),(R (R Z5441 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),Z6258,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z389,Z3547,Z7509,Z389⟩,⟨Z1192,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1192,Z1192⟩,⟨(R u98 Z1951 98),(R (R Z5652 u62 62) u126 126),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6468 u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z541,Z3771,Z7729,Z541⟩,⟨Z1355,(R (R Z4989 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u45 Z2090 45),Z5856,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2844,(R Z6644 u108 108),Z2844,Z2844⟩⟩,⟨⟨Z722,Z4106,Z722,Z722⟩,⟨(R u93 Z1484 93),Z5143,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2309 45),Z6084,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3012,(R Z6813 u68 68),Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3080 124),(R Z6858 u68 68),(R u65 Z24 65)⟩,⟨(R u16 Z796 16),Z4314,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),Z5189,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6138,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3359,Z7260,Z281⟩,⟨Z1091,(R Z4754 u8 8),Z1091,Z1091⟩,⟨(R Z1786 u39 39),(R (R Z5501 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z6366,Z2522,Z2522⟩⟩,⟨⟨Z466,Z3614,(R Z7551 u108 108),Z466⟩,⟨Z1231,(R (R (R Z4892 u8 8) u62 62) u126 126),Z1231,Z1231⟩,⟨(R u103 Z2015 103),(R (R Z5707 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2734,Z6512,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z566 16),Z3855,(R Z7798 u108 108),(R u16 Z566 16)⟩,⟨Z1400,Z5038,Z1400,Z1400⟩,⟨Z2198,(R Z5980 u68 68),Z2198,Z2198⟩,⟨Z2867,Z6683,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u45 (R u29 Z3121 29) 45),Z6900,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z907 u20 20),Z4471,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z5259,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6180,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z297,Z3455,Z7332,Z297⟩,⟨Z1136,(R Z4779 u8 8),Z1136,Z1136⟩,⟨Z1825,Z5537,Z1825,Z1825⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6398,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z497,Z3689,Z7628,Z497⟩,⟨Z1247,(R (R Z4919 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨(R Z2784 u126 126),Z6584,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z583 16),(R Z3982 u8 8),(R Z7823 u108 108),(R u16 Z583 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5091,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2236 u108 108),(R Z6016 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2884,(R Z6717 u68 68),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3263,Z7010,(R u65 Z126 65)⟩,⟨(R u84 Z967 84),(R (R Z4583 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,(R (R Z5305 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u16 Z2454 16),Z6218,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z334,Z3506,Z7383,Z334⟩,⟨Z1165,(R Z4819 u8 8),Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z5601,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z518,Z3737,Z7681,Z518⟩,⟨Z1321,(R (R Z4964 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u103 Z2066 103),(R (R Z5788 u62 62) u126 126),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2821 103),Z6616,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4047 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z5122,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2264,Z6052,Z2264,Z2264⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6768 u68 68),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3317,(R Z7152 u108 108),(R u65 Z226 65)⟩,⟨(R u84 Z1033 84),(R (R Z4731 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5452 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6268 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z402 u68 68),Z3572,Z7517,(R Z402 u68 68)⟩,⟨Z1197,(R Z4854 u8 8),Z1197,Z1197⟩,⟨(R u98 Z1961 98),Z5658,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6476,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z545,Z3797,Z7771,Z545⟩,⟨Z1359,(R (R Z5000 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R (R Z5868 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2849,Z6654,Z2849,Z2849⟩⟩,⟨⟨Z767,Z4123,Z767,Z767⟩,⟨(R u93 Z1488 93),Z5151,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3021 u60 60),(R (R Z6822 u68 68) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3030 124),(R Z6838 u68 68),(R u1 Z4 1)⟩,⟨(R Z774 u80 80),Z4170,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z5161,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6104,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z247,Z3323,Z7166,Z247⟩,⟨(R u84 (R Z1040 u68 68) 84),(R Z4738 u8 8),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u98 Z1752 98),(R (R Z5462 u62 62) u126 126),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2506 113),Z6280,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3581,Z7538,(R u1 Z408 1)⟩,⟨Z1203,(R Z4862 u8 8),Z1203,Z1203⟩,⟨(R u98 Z1968 98),Z5667,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6486,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z551,Z3818,(R Z7779 u108 108),Z551⟩,⟨Z1370,Z5007,Z1370,Z1370⟩,⟨Z2152,(R Z5954 u68 68),Z2152,Z2152⟩,⟨Z2855,Z6664,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3089 124),(R (R Z6866 u68 68) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4363 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5229,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6148,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z286,Z3382,(R Z7273 u108 108),Z286⟩,⟨Z1114,(R Z4761 u8 8),Z1114,Z1114⟩,⟨(R u103 Z1796 103),Z5521,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2529 49),(R Z6376 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z480,Z3620,Z7576,Z480⟩,⟨Z1236,Z4906,Z1236,Z1236⟩,⟨(R u103 Z2022 103),Z5718,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2760 u62 62),Z6524,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u16 Z572 16),Z3875,Z7803,(R u16 Z572 16)⟩,⟨Z1407,(R (R Z5049 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2212,(R Z5994 u68 68),Z2212,Z2212⟩,⟨Z2872,Z6690,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3216,Z6920,(R u1 Z89 1)⟩,⟨(R u84 Z924 84),(R (R Z4507 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6198,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z317,Z3471,Z7341,Z317⟩,⟨Z1144,(R Z4800 u8 8),Z1144,Z1144⟩,⟨Z1836,Z5566,Z1836,Z1836⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z502,Z3710,Z7641,Z502⟩,⟨Z1278,Z4926,Z1278,Z1278⟩,⟨(R (R Z2055 u8 8) u39 39),Z5749,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2796,Z6594,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z3998 u8 8),Z7833,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1442,Z5098,Z1442,Z1442⟩,⟨Z2241,(R Z6025 u68 68),Z2241,Z2241⟩,⟨Z2893,(R (R Z6741 u68 68) u108 108),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3284,Z7029,(R Z139 u68 68)⟩,⟨Z979,Z4619,Z979,Z979⟩,⟨(R u16 Z1625 16),Z5419,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2482 u108 108),Z6232,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u103 Z342 103),Z3533,Z7500,(R u103 Z342 103)⟩,⟨Z1175,(R Z4829 u8 8),Z1175,Z1175⟩,⟨Z1928,Z5611,Z1928,Z1928⟩,⟨(R u113 Z2617 113),Z6448,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z531,Z3759,Z7704,Z531⟩,⟨Z1342,Z4978,Z1342,Z1342⟩,⟨Z2072,(R (R Z5816 u62 62) u126 126),Z2072,Z2072⟩,⟨(R u103 Z2830 103),Z6628,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z696,Z4071,Z696,Z696⟩,⟨(R u124 Z1458 124),Z5133,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2297 45),Z6068,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2976 124),(R Z6794 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3034 124),(R Z6851 u68 68),(R u1 Z11 1)⟩,⟨(R u16 Z781 16),Z4203,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1497 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z267,Z3337,Z7207,Z267⟩,⟨(R u29 Z1057 29),(R Z4744 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u98 Z1758 98),Z5472,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2511 113),Z6292,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3589,Z7542,(R u65 Z440 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4867 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2006 103),(R (R Z5691 u62 62) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2682 49),Z6498,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,Z3827,Z7783,Z559⟩,⟨Z1383,Z5015,Z1383,Z1383⟩,⟨(R u98 Z2171 98),(R Z5962 u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2859,Z6674,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 (R Z3099 u108 108) 124),(R Z6870 u68 68),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1552 u126 126),Z5243,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2364 109),Z6158,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z290,Z3417,Z7291,Z290⟩,⟨Z1124,(R Z4769 u8 8),Z1124,Z1124⟩,⟨(R u103 Z1808 103),Z5527,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6383,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z486,Z3649,Z7611,Z486⟩,⟨(R u84 Z1240 84),Z4910,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2026 103),Z5724,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2772,Z6570,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z576 16),Z3883,Z7814,(R u16 Z576 16)⟩,⟨Z1411,Z5058,Z1411,Z1411⟩,⟨Z2229,(R (R Z6002 u68 68) u108 108),Z2229,Z2229⟩,⟨Z2876,Z6700,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3237,Z6951,(R u1 Z99 1)⟩,⟨Z928,Z4539,Z928,Z928⟩,⟨(R u93 Z1590 93),Z5292,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6206 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3493,Z7348,(R (R Z325 u8 8) u39 39)⟩,⟨Z1148,(R Z4804 u8 8),Z1148,Z1148⟩,⟨(R u98 Z1847 98),(R (R Z5579 u62 62) u126 126),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2589 49),(R Z6422 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z506,Z3722,Z7659,Z506⟩,⟨(R u93 Z1292 93),Z4933,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2059 103),Z5774,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2810 u39 39),(R Z6602 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4010 u8 8),Z7845,(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5106,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2247,Z6030,Z2247,Z2247⟩,⟨(R u113 Z2927 113),(R Z6755 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3299,Z7087,(R Z165 u20 20)⟩,⟨(R u84 Z1019 84),Z4694,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1653 u80 80),Z5434,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6244,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z347,Z3540,Z7506,Z347⟩,⟨Z1186,(R Z4839 u8 8),Z1186,Z1186⟩,⟨(R Z1945 u34 34),(R (R Z5641 u62 62) u126 126),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6462,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z536,Z3764,Z7725,Z536⟩,⟨Z1351,Z4985,Z1351,Z1351⟩,⟨Z2076,(R (R Z5848 u62 62) u126 126),Z2076,Z2076⟩,⟨Z2840,(R Z6636 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z719 u80 80),Z4082,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),Z5139,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),Z6078,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2997 u126 126),(R Z6801 u68 68),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3044,(R Z6855 u68 68),(R u65 Z20 65)⟩,⟨(R u16 Z789 16),Z4234,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1501 29),Z5182,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6128,Z2329,Z2329⟩⟩,⟨⟨Z275,Z3353,Z7247,Z275⟩,⟨(R u93 Z1077 93),(R Z4750 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5492 u62 62) u126 126),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2517 113),Z6356,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z455,Z3595,(R Z7546 u108 108),Z455⟩,⟨(R u84 Z1228 84),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2010 103),(R (R Z5700 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2719 113),(R Z6506 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z563,Z3847,Z7793,Z563⟩,⟨Z1394,Z5022,Z1394,Z1394⟩,⟨(R Z2185 u108 108),(R Z5974 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2863,Z6680,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R Z3103 u108 108) 124),(R Z6877 u68 68),(R u1 Z43 1)⟩,⟨(R Z904 u20 20),Z4430,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5253,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6166,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z294,Z3451,Z7320,Z294⟩,⟨Z1133,(R Z4775 u8 8),Z1133,Z1133⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z492,Z3674,Z7618,Z492⟩,⟨(R u84 Z1244 84),Z4915,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2030,(R (R Z5736 u62 62) u126 126),Z2030,Z2030⟩,⟨(R Z2781 u126 126),Z6578,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z580,(R Z3975 u8 8),(R Z7820 u108 108),Z580⟩,⟨Z1416,(R (R Z5071 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2233,(R Z6010 u68 68),Z2233,Z2233⟩,⟨Z2881,Z6712,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3259,Z7001,(R u1 Z103 1)⟩,⟨(R Z957 u20 20),Z4570,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),Z5299,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2444 16),Z6214,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z331,Z3501,Z7376,Z331⟩,⟨Z1157,(R Z4814 u8 8),Z1157,Z1157⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6430,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z510,Z3732,(R Z7669 u108 108),Z510⟩,⟨Z1307,Z4957,Z1307,Z1307⟩,⟨(R u103 Z2063 103),Z5782,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2816 103),Z6610,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4035 u8 8),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1450 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2255,Z6046,Z2255,Z2255⟩,⟨Z2942,(R Z6763 u68 68),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u124 Z3309 124),(R Z7138 u108 108),(R u1 Z195 1)⟩,⟨(R u84 Z1026 84),(R (R Z4714 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1657 u80 80),Z5442,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2492 49),Z6260,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z395,Z3550,Z7510,Z395⟩,⟨Z1193,(R Z4849 u8 8),Z1193,Z1193⟩,⟨Z1954,Z5654,Z1954,Z1954⟩,⟨(R (R Z2654 u20 20) u60 60),Z6470,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z542,Z3793,Z7731,Z542⟩,⟨Z1356,Z4990,Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R Z5858 u62 62) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2845,(R Z6648 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z724,(R (R Z4114 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1485 93),Z5144,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6086,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3017,(R Z6817 u68 68),Z3017,Z3017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3082 124),(R Z6862 u68 68),(R u65 Z25 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4319,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1506 29),(R (R Z5192 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6140,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3370,Z7264,Z282⟩,⟨Z1095,(R Z4755 u8 8),Z1095,Z1095⟩,⟨(R Z1787 u39 39),(R (R Z5504 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z469,Z3615,Z7552,Z469⟩,⟨(R u84 Z1232 84),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2016 103),Z5708,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2738,Z6514,Z2738,Z2738⟩⟩,⟨⟨Z567,Z3857,(R Z7799 u108 108),Z567⟩,⟨Z1402,(R (R Z5040 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2199,(R Z5982 u68 68),Z2199,Z2199⟩,⟨Z2868,Z6684,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3147 93) 109),Z6901,(R u65 Z69 65)⟩,⟨(R u84 Z920 84),Z4474,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1566 29),Z5262,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6184,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z298,Z3456,(R Z7336 u108 108),Z298⟩,⟨Z1137,(R Z4780 u8 8),Z1137,Z1137⟩,⟨Z1826,(R (R Z5540 u62 62) u126 126),Z1826,Z1826⟩,⟨Z2575,Z6400,Z2575,Z2575⟩⟩,⟨⟨Z498,Z3691,Z7631,Z498⟩,⟨Z1251,Z4920,Z1251,Z1251⟩,⟨Z2047,(R (R Z5741 u62 62) u126 126),Z2047,Z2047⟩,⟨(R Z2785 u126 126),Z6586,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z584 16),(R Z3983 u8 8),(R Z7824 u108 108),(R u16 Z584 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5093,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),(R Z6018 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2886,(R Z6719 u68 68),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3264,(R Z7016 u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z968 84),Z4587,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1617,Z5306,Z1617,Z1617⟩,⟨(R u16 Z2455 16),Z6220,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u103 Z335 103),Z3517,Z7390,(R u103 Z335 103)⟩,⟨Z1167,(R Z4822 u8 8),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5602,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z3739,Z7684,Z519⟩,⟨Z1322,Z4966,Z1322,Z1322⟩,⟨Z2067,(R (R Z5800 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2822,Z6618,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4050,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5125 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2265 u60 60),Z6054,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z2970 u60 60),(R Z6770 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3318,(R Z7153 u108 108),(R u65 Z227 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R Z4733 u8 8),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5457,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6270,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3574,Z7521,(R Z403 u80 80)⟩,⟨Z1198,(R Z4855 u8 8),Z1198,Z1198⟩,⟨(R u98 Z1962 98),Z5659,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u124 Z2665 124),Z6478,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z546,Z3799,Z7775,Z546⟩,⟨Z1360,Z5002,Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R (R Z5871 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,Z6656,Z2850,Z2850⟩⟩,⟨⟨Z768,Z4134,Z768,Z768⟩,⟨(R u93 Z1489 93),(R (R Z5155 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6094,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),(R Z6823 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3031 124),(R Z6848 u68 68),(R u1 Z5 1)⟩,⟨Z776,(R (R Z4182 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1494 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6106,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z256,Z3324,(R Z7181 u108 108),Z256⟩,⟨(R u84 (R Z1041 u68 68) 84),(R Z4740 u8 8),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u98 Z1753 98),Z5463,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2507 113),Z6284,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3582,(R Z7539 u108 108),(R u1 Z415 1)⟩,⟨Z1205,(R Z4863 u8 8),Z1205,Z1205⟩,⟨(R u98 Z1969 98),Z5668,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u84 Z2673 84),Z6488,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z555,Z3823,(R Z7780 u108 108),Z555⟩,⟨Z1375,Z5008,Z1375,Z1375⟩,⟨(R Z2157 u34 34),(R Z5956 u68 68),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2856,Z6666,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u124 Z3091 124),(R (R Z6867 u68 68) u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4374,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6150,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z287,Z3385,(R Z7277 u108 108),Z287⟩,⟨Z1116,(R Z4763 u8 8),Z1116,Z1116⟩,⟨(R u103 Z1797 103),Z5522,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2531 49),Z6378,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z482,Z3642,Z7587,Z482⟩,⟨Z1237,Z4907,Z1237,Z1237⟩,⟨(R u103 Z2023 103),Z5719,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2763,Z6528,Z2763,Z2763⟩⟩,⟨⟨Z573,Z3880,Z7807,Z573⟩,⟨Z1408,(R (R Z5052 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2213,(R Z5996 u68 68),Z2213,Z2213⟩,⟨Z2873,Z6692,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3233,(R Z6925 u108 108),(R u1 Z90 1)⟩,⟨(R u84 Z925 84),Z4514,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),Z5278,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6200,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3488,Z7342,(R Z321 u8 8)⟩,⟨Z1145,(R Z4801 u8 8),Z1145,Z1145⟩,⟨Z1837,(R (R Z5570 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z503,Z3716,Z7642,Z503⟩,⟨(R u93 Z1281 93),Z4927,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2056 u8 8),(R (R Z5752 u62 62) u126 126),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2802,Z6596,Z2802,Z2802⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4002 u8 8),Z7834,(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),(R (R Z5100 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2243,(R Z6026 u68 68),Z2243,Z2243⟩,⟨(R u49 Z2895 49),(R Z6747 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R u124 Z3295 124),Z7035,(R (R Z162 u8 8) u20 20)⟩,⟨Z988,(R (R Z4667 u62 62) u126 126),Z988,Z988⟩,⟨(R u16 Z1626 16),Z5424,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6238,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z344 103),Z3534,Z7503,(R u103 Z344 103)⟩,⟨Z1177,(R Z4831 u8 8),Z1177,Z1177⟩,⟨Z1934,(R (R Z5615 u62 62) u126 126),Z1934,Z1934⟩,⟨Z2626,Z6450,Z2626,Z2626⟩⟩,⟨⟨Z533,Z3761,Z7711,Z533⟩,⟨Z1347,Z4979,Z1347,Z1347⟩,⟨Z2073,Z5838,Z2073,Z2073⟩,⟨(R u103 Z2832 103),(R Z6630 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z714,Z4075,Z714,Z714⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5136 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2299 45),Z6070,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2986 124),(R Z6797 u68 68),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3035 124),(R Z6852 u68 68),(R u1 Z12 1)⟩,⟨(R u16 Z783 16),Z4207,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1498 93),Z5177,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3339,Z7226,(R Z268 u8 8)⟩,⟨Z1065,(R Z4746 u8 8),Z1065,Z1065⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5477,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3591,Z7543,(R u65 Z441 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4872 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2007 103),Z5693,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z560,Z3829,Z7788,Z560⟩,⟨Z1384,Z5016,Z1384,Z1384⟩,⟨(R u98 Z2179 98),(R Z5964 u68 68),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2860,Z6676,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3100 124),(R Z6873 u68 68),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4414 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R (R Z5245 u62 62) u126 126),Z1553,Z1553⟩,⟨(R Z2381 u126 126),Z6160,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z291,Z3422,Z7308,Z291⟩,⟨Z1125,(R Z4770 u8 8),Z1125,Z1125⟩,⟨(R u103 Z1809 103),Z5528,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),Z6384,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z3651,(R Z7612 u108 108),Z488⟩,⟨Z1241,Z4911,Z1241,Z1241⟩,⟨(R u103 Z2027 103),Z5732,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2773,Z6572,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z577 16),Z3884,Z7816,(R u16 Z577 16)⟩,⟨Z1412,Z5062,Z1412,Z1412⟩,⟨Z2230,(R (R Z6004 u68 68) u108 108),Z2230,Z2230⟩,⟨Z2877,Z6704,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3242,Z6958,(R u1 Z100 1)⟩,⟨Z934,(R (R Z4546 u62 62) u126 126),Z934,Z934⟩,⟨(R u93 Z1591 93),Z5294,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6208 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z328,Z3495,Z7352,Z328⟩,⟨Z1152,(R Z4806 u8 8),Z1152,Z1152⟩,⟨Z1850,(R (R Z5582 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z6424 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z507,Z3725,Z7666,Z507⟩,⟨(R u93 Z1293 93),(R (R Z4935 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2060 103),Z5775,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2811 u39 39),(R Z6604 u108 108),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z618,(R Z4011 u8 8),Z7846,Z618⟩,⟨(R u84 Z1447 84),Z5108,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2249,Z6034,Z2249,Z2249⟩,⟨(R u113 Z2933 113),(R (R Z6757 u68 68) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3300,Z7094,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z4701 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1654,Z5436,Z1654,Z1654⟩,⟨(R (R Z2487 u80 80) u108 108),Z6246,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z382,Z3545,Z7507,Z382⟩,⟨Z1187,(R Z4840 u8 8),Z1187,Z1187⟩,⟨(R Z1946 u34 34),(R (R Z5645 u62 62) u126 126),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2651 u20 20),Z6464,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z537,Z3765,Z7726,Z537⟩,⟨Z1353,Z4986,Z1353,Z1353⟩,⟨Z2082,(R (R Z5852 u62 62) u126 126),Z2082,Z2082⟩,⟨Z2841,(R Z6638 u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z720 u80 80),Z4083,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),Z5141,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R Z6805 u68 68),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3051,(R (R Z6856 u68 68) u108 108),(R u65 Z21 65)⟩,⟨(R u16 Z790 16),(R (R Z4246 u62 62) u126 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1502 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6134,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3355,(R Z7258 u108 108),Z276⟩,⟨(R u93 Z1082 93),(R Z4751 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5497 u62 62) u126 126),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3596,(R Z7547 u108 108),Z459⟩,⟨Z1229,(R Z4888 u8 8),Z1229,Z1229⟩,⟨(R u103 Z2012 103),(R (R Z5703 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2720 113),(R Z6508 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z564,Z3850,Z7795,Z564⟩,⟨Z1395,Z5025,Z1395,Z1395⟩,⟨Z2189,(R Z5976 u68 68),Z2189,Z2189⟩,⟨Z2864,Z6681,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 (R Z3104 u108 108) 124),(R Z6880 u68 68),(R u65 Z66 65)⟩,⟨(R Z905 u20 20),(R (R Z4462 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1557 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6168,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z295,Z3452,Z7323,Z295⟩,⟨Z1134,(R Z4777 u8 8),Z1134,Z1134⟩,⟨Z1823,Z5535,Z1823,Z1823⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6392,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z495,Z3677,Z7625,Z495⟩,⟨(R u84 Z1245 84),Z4916,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2041,Z5737,Z2041,Z2041⟩,⟨(R Z2782 u126 126),Z6580,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z581,(R Z3978 u8 8),(R Z7821 u108 108),Z581⟩,⟨Z1419,Z5089,Z1419,Z1419⟩,⟨Z2234,(R Z6012 u68 68),Z2234,Z2234⟩,⟨Z2882,(R Z6714 u68 68),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3260,Z7008,(R u1 Z104 1)⟩,⟨(R Z959 u20 20),Z4574,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2452,Z6215,Z2452,Z2452⟩⟩,⟨⟨Z332,Z3503,(R Z7378 u108 108),Z332⟩,⟨Z1158,(R Z4815 u8 8),Z1158,Z1158⟩,⟨(R u45 Z1880 45),Z5598,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z511,Z3733,(R Z7672 u108 108),Z511⟩,⟨Z1309,Z4961,Z1309,Z1309⟩,⟨(R u103 Z2064 103),(R (R Z5784 u62 62) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2818,Z6612,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z5114,Z1451,Z1451⟩,⟨Z2257,Z6048,Z2257,Z2257⟩,⟨Z2946,(R Z6766 u68 68),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z218,Z3310,Z7144,Z218⟩,⟨(R u84 Z1028 84),(R (R Z4715 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1658 u80 80),Z5443,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2493 49),Z6262,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3555,Z7511,(R (R Z400 u68 68) u80 80)⟩,⟨Z1195,(R Z4850 u8 8),Z1195,Z1195⟩,⟨(R u98 Z1956 98),Z5656,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u124 Z2659 124),Z6472,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z543,Z3794,(R Z7769 u108 108),Z543⟩,⟨Z1357,Z4997,Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R (R Z5862 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,(R Z6650 u108 108),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4115 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1486 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6088,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,(R Z6818 u68 68),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3083 124),(R (R Z6863 u68 68) u108 108),(R u65 Z26 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4334,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1508 29),Z5216,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R Z6142 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z283,Z3372,(R Z7265 u108 108),Z283⟩,⟨Z1107,(R Z4756 u8 8),Z1107,Z1107⟩,⟨(R Z1788 u39 39),Z5505,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6370,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3617,Z7553,Z472⟩,⟨(R u84 Z1233 84),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2019 103),Z5710,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2750,Z6515,Z2750,Z2750⟩⟩,⟨⟨Z568,Z3861,(R Z7800 u108 108),Z568⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨Z2209,(R Z5984 u68 68),Z2209,Z2209⟩,⟨Z2869,Z6685,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u109 (R u93 Z3150 93) 109),(R Z6910 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z921 84),Z4475,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5263,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6186,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z299,Z3460,Z7337,Z299⟩,⟨Z1140,(R (R (R Z4782 u8 8) u62 62) u126 126),Z1140,Z1140⟩,⟨Z1827,Z5541,Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6402,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z499,Z3694,Z7634,Z499⟩,⟨Z1254,Z4922,Z1254,Z1254⟩,⟨(R Z2051 u39 39),Z5742,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2786 u126 126),Z6588,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z585,(R Z3990 u8 8),(R Z7825 u108 108),Z585⟩,⟨(R (R Z1439 u20 20) u60 60),Z5095,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2238 u108 108),(R Z6020 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2887,(R Z6723 u68 68),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3272,(R Z7017 u108 108),(R u65 Z128 65)⟩,⟨(R u84 Z970 84),Z4595,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1618 16),(R (R Z5308 u62 62) u126 126),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2456,Z6224,Z2456,Z2456⟩⟩,⟨⟨(R u103 Z336 103),Z3527,Z7391,(R u103 Z336 103)⟩,⟨Z1169,(R (R (R Z4824 u8 8) u62 62) u126 126),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5603,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),Z6442,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z522,Z3741,Z7687,Z522⟩,⟨Z1323,Z4967,Z1323,Z1323⟩,⟨Z2068,(R (R Z5805 u62 62) u126 126),Z2068,Z2068⟩,⟨(R u103 Z2823 103),Z6620,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z671,Z4051,Z671,Z671⟩,⟨(R u124 Z1455 124),Z5127,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2266 u60 60),Z6058,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2971 u62 62),(R (R Z6772 u68 68) u108 108),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3319,(R Z7157 u108 108),(R u65 Z232 65)⟩,⟨(R u84 Z1037 84),(R Z4734 u8 8),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1749 98),Z5458,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2497 49),Z6272,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3575,Z7531,(R (R Z404 u68 68) u80 80)⟩,⟨Z1199,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1199,Z1199⟩,⟨(R u98 Z1963 98),(R (R Z5661 u62 62) u126 126),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u124 Z2668 124),Z6480,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z547,Z3800,(R Z7776 u108 108),Z547⟩,⟨Z1362,Z5003,Z1362,Z1362⟩,⟨(R u109 Z2128 109),Z5935,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2851,Z6658,Z2851,Z2851⟩⟩,⟨⟨(R Z771 u80 80),Z4146,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5156,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6096,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3026 124),(R Z6828 u68 68),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3032 124),(R (R Z6849 u68 68) u108 108),(R u1 Z8 1)⟩,⟨(R u16 Z778 16),(R (R Z4183 u62 62) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1495 93),Z5164,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z257,Z3333,Z7183,Z257⟩,⟨Z1042,(R Z4741 u8 8),Z1042,Z1042⟩,⟨(R u98 Z1755 98),Z5469,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2508 113),Z6288,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z429,Z3585,Z7540,Z429⟩,⟨Z1210,(R Z4864 u8 8),Z1210,Z1210⟩,⟨Z1974,(R (R Z5670 u62 62) u126 126),Z1974,Z1974⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6490,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z556,Z3824,(R Z7781 u108 108),Z556⟩,⟨Z1380,(R (R Z5010 u62 62) u126 126),Z1380,Z1380⟩,⟨(R Z2158 u34 34),(R Z5958 u68 68),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2857,Z6668,Z2857,Z2857⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3093 124),(R (R Z6868 u68 68) u108 108),Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4378,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6154,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z288,Z3405,Z7278,Z288⟩,⟨Z1117,(R (R (R Z4766 u8 8) u62 62) u126 126),Z1117,Z1117⟩,⟨(R u103 Z1798 103),Z5525,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z6380,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z483,Z3645,Z7600,Z483⟩,⟨(R u84 Z1238 84),Z4908,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2024 103),Z5721,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2764,Z6530,Z2764,Z2764⟩⟩,⟨⟨Z574,Z3881,Z7810,Z574⟩,⟨Z1409,Z5053,Z1409,Z1409⟩,⟨Z2214,(R Z5998 u68 68),Z2214,Z2214⟩,⟨Z2874,Z6694,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3234,Z6931,(R u1 Z91 1)⟩,⟨Z926,Z4531,Z926,Z926⟩,⟨(R u93 Z1582 93),Z5279,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6202,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3489,Z7344,(R (R Z322 u8 8) u39 39)⟩,⟨Z1146,(R Z4802 u8 8),Z1146,Z1146⟩,⟨Z1838,Z5571,Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z6418,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z504,Z3718,(R Z7653 u108 108),Z504⟩,⟨(R u93 Z1286 93),Z4931,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2057 103),(R (R Z5759 u62 62) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2805,Z6598,Z2805,Z2805⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4006 u8 8),Z7835,(R (R Z615 u68 68) u108 108)⟩,⟨(R u84 Z1444 84),Z5101,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2244,(R Z6027 u68 68),Z2244,Z2244⟩,⟨(R u49 Z2908 49),(R Z6748 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u124 Z3296 124),Z7067,(R Z163 u8 8)⟩,⟨(R u84 Z1016 84),(R (R Z4686 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1628,Z5426,Z1628,Z1628⟩,⟨(R (R Z2484 u80 80) u108 108),Z6240,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z345 103),Z3536,Z7504,(R u103 Z345 103)⟩,⟨Z1180,(R (R (R Z4836 u8 8) u62 62) u126 126),Z1180,Z1180⟩,⟨Z1939,Z5616,Z1939,Z1939⟩,⟨Z2628,Z6458,Z2628,Z2628⟩⟩,⟨⟨Z534,Z3762,(R Z7712 u108 108),Z534⟩,⟨Z1348,Z4981,Z1348,Z1348⟩,⟨Z2074,(R (R Z5841 u62 62) u126 126),Z2074,Z2074⟩,⟨(R u103 Z2833 103),(R Z6632 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z715,Z4078,Z715,Z715⟩,⟨(R u29 Z1469 29),Z5137,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z6072,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2987 124),(R Z6798 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3037,(R Z6853 u68 68),(R u1 Z18 1)⟩,⟨(R u16 Z784 16),Z4210,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1499 93),Z5179,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6122,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3351,(R Z7241 u108 108),(R Z269 u8 8)⟩,⟨(R u93 Z1070 93),(R Z4747 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5479 u62 62) u126 126),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3593,Z7544,(R u65 Z446 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z4874 u8 8) u62 62) u126 126),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2008 103),Z5694,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2713 113),Z6502,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z561,Z3830,Z7789,Z561⟩,⟨Z1385,Z5017,Z1385,Z1385⟩,⟨(R u98 Z2180 98),(R Z5966 u68 68),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2861,Z6678,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 (R Z3101 u108 108) 124),(R Z6875 u68 68),(R u1 Z40 1)⟩,⟨Z883,(R (R Z4415 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1554 29),Z5247,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6162,Z2382,Z2382⟩⟩,⟨⟨Z292,Z3427,Z7312,Z292⟩,⟨Z1127,(R Z4773 u8 8),Z1127,Z1127⟩,⟨(R u103 Z1810 103),(R (R Z5530 u62 62) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2553 113),Z6386,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3671,(R Z7613 u108 108),Z489⟩,⟨Z1242,Z4912,Z1242,Z1242⟩,⟨(R u103 Z2028 103),Z5733,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2776,(R Z6574 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z578 16),Z3885,(R Z7818 u108 108),(R u16 Z578 16)⟩,⟨Z1413,Z5063,Z1413,Z1413⟩,⟨Z2231,(R Z6006 u68 68),Z2231,Z2231⟩,⟨Z2878,Z6706,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3246,Z6970,(R u1 Z101 1)⟩,⟨Z936,(R (R Z4547 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1592 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6210,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z329,Z3498,Z7364,Z329⟩,⟨Z1154,(R Z4809 u8 8),Z1154,Z1154⟩,⟨(R u98 Z1856 98),(R (R Z5586 u62 62) u126 126),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z508,Z3726,(R Z7667 u108 108),Z508⟩,⟨(R u93 Z1299 93),Z4953,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2061 103),(R (R Z5777 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2812 u39 39),Z6606,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4023 u8 8),Z7848,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5109,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2251,Z6036,Z2251,Z2251⟩,⟨(R u113 Z2934 113),(R Z6758 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R u124 Z3307 124),Z7106,(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1022 84),(R (R Z4702 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1655 u80 80),Z5439,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6252,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z383,Z3546,Z7508,Z383⟩,⟨Z1190,(R Z4842 u8 8),Z1190,Z1190⟩,⟨Z1948,(R (R Z5648 u62 62) u126 126),Z1948,Z1948⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6466 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z539,Z3767,Z7728,Z539⟩,⟨Z1354,Z4987,Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R (R Z5855 u62 62) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R Z6640 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R Z721 u80 80),Z4102,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1483 29),Z5142,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2308 45),Z6082,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3011,(R Z6809 u68 68),Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3079 124),(R Z6857 u68 68),(R u65 Z22 65)⟩,⟨(R u16 Z793 16),(R (R Z4247 u62 62) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1503 29),(R (R Z5188 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6136,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3357,Z7259,Z277⟩,⟨(R u93 Z1083 93),(R Z4753 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6360,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z460,Z3613,(R Z7548 u108 108),Z460⟩,⟨Z1230,(R Z4890 u8 8),Z1230,Z1230⟩,⟨(R u103 Z2013 103),Z5704,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2731,Z6510,Z2731,Z2731⟩⟩,⟨⟨Z565,Z3854,(R Z7797 u108 108),Z565⟩,⟨Z1396,(R (R Z5027 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2197,(R Z5978 u68 68),Z2197,Z2197⟩,⟨Z2865,Z6682,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3105,(R Z6882 u68 68),(R u65 Z67 65)⟩,⟨(R Z906 u20 20),(R (R Z4463 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5258,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6178,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z296,Z3454,Z7331,Z296⟩,⟨Z1135,(R Z4778 u8 8),Z1135,Z1135⟩,⟨Z1824,Z5536,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6396,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z496,Z3679,Z7626,Z496⟩,⟨(R u84 Z1246 84),Z4917,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2042,Z5738,Z2042,Z2042⟩,⟨Z2783,Z6582,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z582 16),(R Z3979 u8 8),(R Z7822 u108 108),(R u16 Z582 16)⟩,⟨Z1425,Z5090,Z1425,Z1425⟩,⟨Z2235,(R Z6014 u68 68),Z2235,Z2235⟩,⟨Z2883,(R Z6715 u68 68),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3261,(R Z7009 u108 108),(R u65 Z125 65)⟩,⟨(R Z960 u20 20),(R (R Z4582 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1604,Z5302,Z1604,Z1604⟩,⟨(R u16 Z2453 16),Z6216,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u103 Z333 103),Z3505,(R Z7382 u108 108),(R u103 Z333 103)⟩,⟨Z1160,(R Z4816 u8 8),Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5599,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2605 113),Z6434,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,Z3735,Z7680,Z512⟩,⟨Z1316,Z4962,Z1316,Z1316⟩,⟨(R u103 Z2065 103),Z5785,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2819 103),Z6614,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4043 u8 8) u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z5120,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2260,Z6050,Z2260,Z2260⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6767 u68 68),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3314 u126 126),Z7151,(R u65 Z221 65)⟩,⟨(R u84 Z1030 84),(R (R Z4730 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5450,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z6264,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3564,Z7514,(R (R Z401 u68 68) u80 80)⟩,⟨Z1196,(R Z4852 u8 8),Z1196,Z1196⟩,⟨(R u98 Z1957 98),Z5657,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u124 Z2662 124),Z6474,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z544,Z3795,Z7770,Z544⟩,⟨Z1358,Z4998,Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R (R Z5864 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,(R Z6652 u108 108),Z2847,Z2847⟩⟩,⟨⟨Z750,Z4122,Z750,Z750⟩,⟨(R u93 Z1487 93),Z5147,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6090,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3020 u60 60),(R Z6820 u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3085 124),(R (R Z6864 u68 68) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4354,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R Z6144 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z284,Z3373,Z7271,Z284⟩,⟨Z1108,(R Z4757 u8 8),Z1108,Z1108⟩,⟨Z1789,(R (R Z5508 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6372,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3618,Z7559,Z475⟩,⟨(R u84 Z1234 84),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2020 103),Z5713,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2756 u62 62),Z6516,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z569,Z3866,(R Z7801 u108 108),Z569⟩,⟨Z1404,Z5043,Z1404,Z1404⟩,⟨Z2210,(R Z5986 u68 68),Z2210,Z2210⟩,⟨Z2870,Z6687,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u109 (R u93 Z3151 93) 109),Z6912,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z922 84),Z4499,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1568 29),Z5264,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6188,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z300,Z3462,Z7338,Z300⟩,⟨Z1142,(R Z4783 u8 8),Z1142,Z1142⟩,⟨Z1828,(R (R Z5549 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6404,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z500,Z3707,(R Z7636 u108 108),Z500⟩,⟨(R u29 Z1255 29),Z4924,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5745 u62 62) u126 126),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2787,Z6590,Z2787,Z2787⟩⟩,⟨⟨Z594,(R Z3991 u8 8),(R Z7829 u108 108),Z594⟩,⟨Z1440,Z5096,Z1440,Z1440⟩,⟨(R Z2239 u108 108),(R Z6022 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2889,(R (R Z6724 u68 68) u108 108),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3273,(R Z7021 u108 108),(R u65 Z129 65)⟩,⟨(R u84 Z971 84),(R (R Z4614 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u16 Z1623 16),(R (R Z5312 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2469,Z6228,Z2469,Z2469⟩⟩,⟨⟨Z340,Z3528,Z7489,Z340⟩,⟨Z1170,(R Z4827 u8 8),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5604,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z524,Z3756,Z7699,Z524⟩,⟨Z1327,Z4972,Z1327,Z1327⟩,⟨Z2069,(R (R Z5809 u62 62) u126 126),Z2069,Z2069⟩,⟨(R u103 Z2827 103),Z6624,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4054,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1456 84),Z5129,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2267 u60 60),Z6060,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6774 u68 68),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3320,Z7158,(R u65 Z233 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R Z4736 u8 8),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u98 Z1750 98),Z5459,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2499 49),Z6274,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3577,(R Z7532 u108 108),(R (R Z405 u68 68) u80 80)⟩,⟨Z1200,(R Z4858 u8 8),Z1200,Z1200⟩,⟨Z1966,Z5662,Z1966,Z1966⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6482,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z548,Z3811,(R Z7777 u108 108),Z548⟩,⟨Z1368,Z5005,Z1368,Z1368⟩,⟨(R Z2133 u97 97),Z5938,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2852,Z6660,Z2852,Z2852⟩⟩,⟨⟨(R Z772 u80 80),Z4147,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),Z5158,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6098,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3028 124),(R (R Z6832 u68 68) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36821 ok36821)
