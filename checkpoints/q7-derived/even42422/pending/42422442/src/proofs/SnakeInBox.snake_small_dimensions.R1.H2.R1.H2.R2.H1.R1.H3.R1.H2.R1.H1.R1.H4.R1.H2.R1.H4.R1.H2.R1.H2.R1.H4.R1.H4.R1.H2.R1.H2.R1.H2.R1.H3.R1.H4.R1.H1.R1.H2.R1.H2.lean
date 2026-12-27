import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s20544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033679902) (lf 57349) (lf 57349)) (node (lf 12416491657) (lf 936856485035114564) (lf 12416491657) (lf 12416491657)) (lf 130306155323589) (lf 3178761)) (node (node (lf 9739988966106397196292) (lf 738675560167014408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369129474381414416) (lf 7305658325498614562824) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 1745049) (lf 3318163)) (node (node (lf 114910844559503) (lf 1130531059349127182) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622745) (lf 135249997512726) (lf 12416622745) (lf 12416622745)) (lf 16443547813) (lf 139648916750462)) (node (node (lf 10268893321) (lf 16375832692) (lf 10268893321) (lf 10268893321)) (node (lf 106115691389105) (lf 134156257230956) (lf 106115691389105) (lf 106115691389105)) (lf 9224480056519836713138) (lf 1835203))) (node (node (node (lf 1335435) (lf 1008911881324724270) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 1130533262130511942) (lf 15772000427) (lf 15772000427)) (lf 16040681671) (lf 3473695)) (node (node (lf 7453250302387237781643) (lf 1130538755527983112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 90169349013516) (lf 64325255864357) (lf 64325255864357)) (lf 1827031) (lf 3309935)) (node (node (lf 10182836929063844724740) (lf 1130512368053829652) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564843) (lf 129753378816036) (lf 1564843) (lf 1564843)) (lf 15638257831) (lf 864785697394393132)) (node (node (lf 157234323775510) (lf 1071946881670430756) (lf 157234323775510) (lf 157234323775510)) (node (lf 1459221259480481796) (lf 1153029268558086192) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577781943) (lf 13691387920))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1130533264412213352) (lf 130303739076749) (lf 130303739076749)) (lf 14430150867) (lf 3457327)) (node (node (lf 7527046280383705464964) (lf 1130511268005314572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508519) (lf 101164599672846) (lf 65424767508519) (lf 65424767508519)) (lf 1925349) (lf 3383707)) (node (node (lf 1237015) (lf 1130504671606538262) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 108863462883376) (lf 499757) (lf 499757)) (lf 1908965) (lf 819754099167117364)) (node (node (lf 10773348927599370608674) (lf 1062940781927301158) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 57729259987013) (lf 2007225) (lf 954863186761662488))) (node (node (node (lf 4764917767) (lf 1736908) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 7674512142180183867400) (lf 131403519221927) (lf 131403519221927)) (lf 14430134423) (lf 3350935)) (node (node (lf 9346855575561) (lf 1130485979371716622) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 135249863294996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852597349) (lf 810737553325326360)) (node (node (lf 7896026205551489900690) (lf 11812429872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341855) (lf 135253084520516) (lf 8523341855) (lf 8523341855)) (lf 130307430383788) (lf 12886237248)) (node (node (lf 11745419399) (lf 1130538758212337712) (lf 11745419399) (lf 11745419399)) (lf 13490512009) (lf 9445881521099734106334) (lf 13423050824)))) (node (node (node (node (lf 548871) (lf 1008901985585709100) (lf 548871) (lf 548871)) (node (lf 15637881009) (lf 1062957274601717828) (lf 15637881009) (lf 15637881009)) (lf 1062963875027697860) (lf 3326217)) (node (node (lf 9740205143287027277828) (lf 882790748243132424) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12953460909) (lf 8560117987306438590472) (lf 12953460909) (lf 12953460909)) (lf 1008923978503880856) (lf 3178857)) (node (node (lf 114910844559497) (lf 1130537656418992142) (lf 114910844559497) (lf 114910844559497)) (node (lf 1581241) (lf 6789194535126662774806) (lf 1581241) (lf 1581241)) (lf 7449944167) (lf 819744752982736926)) (node (node (lf 828746454143238280) (lf 2097307) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151792) (lf 17181818990) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443547829) (lf 774704907478728720))) (node (node (node (lf 872488965) (lf 13691633710) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 1130538759688732742) (lf 26941055082509) (lf 26941055082509)) (lf 1071978771065159878) (lf 3227941)) (node (node (lf 9887652990688889487364) (lf 1130484879725854732) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973625493) (lf 108861046964236) (lf 101716973625493) (lf 101716973625493)) (lf 1826975) (lf 3342709)) (node (node (lf 99516339658901) (lf 1130531059751780372) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466523) (lf 96768163708966) (lf 1466523) (lf 1466523)) (lf 16577781959) (lf 112163273670700)) (node (node (lf 999903581552459926) (lf 140748495478820) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172896167502018) (lf 8560172056890246201400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9372058511608756486326) (lf 10470227992))) (node (node (node (lf 13221601413) (lf 15033876534) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1130537662458789992) (lf 1433647) (lf 1433647)) (lf 14295916741) (lf 3244337)) (node (node (lf 25840603766799) (lf 1130517865075179532) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 127552879132686) (lf 65424633159703) (lf 65424633159703)) (lf 1925351) (lf 89620667826192)) (node (node (lf 47832447000599) (lf 1130512368188047382) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 134152230699056) (lf 12685058205) (lf 12685058205)) (lf 16040960235) (lf 12080930868)) (node (node (lf 11611185285) (lf 1130537658029604902) (lf 11611185285) (lf 11611185285)) (lf 57729259986953) (lf 1908921) (lf 13691453464))) (node (node (node (lf 11208302727) (lf 14363033686) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 7231799291609604079624) (lf 131403384938639) (lf 131403384938639)) (lf 16577650839) (lf 3522881)) (node (node (lf 44531361898505) (lf 747682759824424974) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558553) (lf 7674737328758622568468) (lf 35737953558553) (lf 35737953558553)) (lf 7315693605) (lf 123156242300952)) (node (node (lf 1253401) (lf 13154607172) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 129755660517446) (lf 17114341567) (lf 17114341567)) (lf 17114718443) (lf 13423108168)) (node (node (lf 12416508069) (lf 1130512370469748792) (lf 12416508069) (lf 12416508069)) (lf 114912455598217) (lf 17249067233) (lf 6420241643651337650206)))) (node (node (node (node (lf 1138821) (lf 9371756731943835041836) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230564) (lf 1098986071620747332) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1062963875027648652) (lf 3457297)) (node (node (lf 10268844169) (lf 936833943771676680) (lf 10268844169) (lf 10268844169)) (node (lf 1466419) (lf 8560172030501967134728) (lf 1466419) (lf 1466419)) (lf 2056403) (lf 3309929)) (node (node (lf 1543675923) (lf 16845537300) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 7674674279463350894614) (lf 417835) (lf 417835)) (lf 7986864231) (lf 123156242350110)) (node (node (lf 1269899) (lf 1130500274499485732) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 1153018272636338212) (lf 581699) (lf 581699)) (lf 69826975260759) (lf 6420241635954756255760))) (node (node (node (lf 1409392645) (lf 7896026217641687826484) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 1130531063778312272) (lf 59926403915789) (lf 59926403915789)) (lf 1071978771065127054) (lf 3162407)) (node (node (lf 86321394720901) (lf 738675560435449868) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857885867424759972) (lf 134149814779916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17248821457) (lf 3449251)) (node (node (lf 117108525670533) (lf 1098963531162615828) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 114360350015526) (lf 2056347) (lf 2056347)) (lf 1908841) (lf 810743601377476654)) (node (node (lf 303139) (lf 882796796832153638) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 7674737355146901635140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2105591) (lf 918828892184477720))) (node (node (node (lf 1105927) (lf 123159530963008) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 1099008061853302892) (lf 61026184060967) (lf 61026184060967)) (lf 16443416773) (lf 3424567)) (node (node (lf 96217938927759) (lf 1071941932861472780) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669463) (lf 17181032462) (lf 135802102669463) (lf 135802102669463)) (lf 1990891) (lf 783715955024183312)) (node (node (lf 87421443301523) (lf 1071941933532561430) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592303) (lf 114361557975096) (lf 4362592303) (lf 4362592303)) (lf 1639370194860933164) (lf 963877534855512118)) (node (node (lf 125906229502117) (lf 1130511270421233712) (lf 125906229502117) (lf 125906229502117)) (lf 57729796874249) (lf 2056427) (lf 1144037460855996440))) (node (node (node (lf 13355835527) (lf 17047486590) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 90169080578056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9076798001593970114710) (lf 3293509)) (node (node (lf 44533509398541) (lf 1130504671069667342) (lf 44533509398541) (lf 44533509398541)) (node (lf 12416639157) (lf 91269531746326) (lf 12416639157) (lf 12416639157)) (lf 15906709733) (lf 95668451639342)) (node (node (lf 31337759285257) (lf 13959913552) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 17181491270) (lf 12819226783) (lf 12819226783)) (lf 17114718383) (lf 15034056867)) (node (node (lf 11879637129) (lf 1071957876786708536) (lf 11879637129) (lf 11879637129)) (lf 128107132035209) (lf 3162371) (lf 1008901984646184990)))) (node (node (node (node (lf 1138823) (lf 9371909854331165917228) (lf 1138823) (lf 1138823)) (node (lf 1044936280432214152) (lf 1130517868967493702) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 16040730823) (lf 3424537)) (node (node (lf 1006739467) (lf 1130533257969762312) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 8560226073697495678984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1126021966727823514) (lf 3244397)) (node (node (lf 14161207443) (lf 1130500273425743892) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 96768029491236) (lf 1548459) (lf 1548459)) (lf 6912794663) (lf 878297596391964716)) (node (node (lf 103364630364300) (lf 891802896575283236) (lf 103364630364300) (lf 103364630364300)) (node (lf 1728707) (lf 1153018272770555942) (lf 1728707) (lf 1728707)) (lf 16577880247) (lf 7379481334988652527632))) (node (node (node (lf 4630683653) (lf 14228553780) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1098992668690514000) (lf 97318390243469) (lf 97318390243469)) (lf 15101206733) (lf 3309863)) (node (node (lf 112710479093893) (lf 1130500272888872972) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 82472901722126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 876647) (lf 3416479)) (node (node (lf 7822230220957885309074) (lf 16845553686) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 135251071254566) (lf 4362575917) (lf 4362575917)) (lf 1621353597059760200) (lf 112161864310830)) (node (node (lf 1400995) (lf 936839992360697894) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 9076843027138708570180) (lf 15503909063) (lf 15503909063)) (lf 17248985321) (lf 95667712540696))) (node (node (node (lf 4764803079) (lf 139650862661696) (lf 4764803079) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 1130538762775740532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1098995421161226388) (lf 3359035)) (node (node (lf 10671480967) (lf 1107970729880502284) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 101165002326036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990819) (lf 112163273441296)) (node (node (lf 100615985488019) (lf 11007123492) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 135252279214136) (lf 4228309023) (lf 4228309023)) (lf 130307833233580) (lf 13087719478)) (node (node (lf 10847144912193109418018) (lf 1130531061630828592) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 110514274869385) (lf 210015244632126) (lf 11678220334))) (node (node (node (lf 1122313) (lf 1130484879457419272) (lf 1122313) (lf 1122313)) (node (lf 26941189365777) (lf 114358336749576) (lf 26941189365777) (lf 26941189365777)) (lf 1761433) (lf 3342663)) (node (node (lf 97316511015053) (lf 1130512367651176462) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 114359276273686) (lf 12416639129) (lf 12416639129)) (lf 16443613413) (lf 13691543708)) (node (node (lf 84122774184073) (lf 15838961772) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806208975238779568176) (lf 17181573200) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577896691) (lf 15034122403)) (node (node (lf 15637733513) (lf 1130538758749208632) (lf 15637733513) (lf 15637733513)) (lf 1925323) (lf 3293443) (lf 14228373534))))) (node (node (node (node (node (lf 155653) (lf 1144037461258649630) (lf 155653) (lf 155653)) (node (lf 15637880997) (lf 1130517868833275972) (lf 15637880997) (lf 15637880997)) (lf 114912724033677) (lf 3211529)) (node (node (lf 9740205138888510980100) (lf 1130493675550572552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702701) (lf 7231952413996934955016) (lf 11879702701) (lf 11879702701)) (lf 1843401) (lf 3514795)) (node (node (lf 97316510998665) (lf 1062934733740933134) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515701) (lf 17181098006) (lf 1515701) (lf 1515701)) (lf 15369543845) (lf 774708756708950046)) (node (node (lf 10268876937) (lf 16846323828) (lf 10268876937) (lf 10268876937)) (node (lf 141300197744817) (lf 135255768875116) (lf 141300197744817) (lf 141300197744817)) (lf 2007157) (lf 139653010448510))) (node (node (node (lf 1335443) (lf 1008916279371300910) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1071965573368102982) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13624729743) (lf 3490079)) (node (node (lf 1155085) (lf 140754333794312) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 91268860657676) (lf 64325255864341) (lf 64325255864341)) (lf 17114587351) (lf 3342703)) (node (node (lf 99516339626131) (lf 936833944576983060) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 134151425392676) (lf 1564827) (lf 1564827)) (lf 16577847527) (lf 900814494413422636)) (node (node (lf 157234323775502) (lf 1130534359360454692) (lf 157234323775502) (lf 157234323775502)) (node (lf 117111747322053) (lf 1153055656837546032) (lf 117111747322053) (lf 117111747322053)) (lf 16577650871) (lf 14228258832))) (node (node (node (lf 13221568645) (lf 123158994010166) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1071984265065775208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16309199059) (lf 3506479)) (node (node (lf 7527046286980775231620) (lf 891797947766325260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508503) (lf 107761669537806) (lf 65424767508503) (lf 65424767508503)) (lf 1990885) (lf 3441023)) (node (node (lf 17044108140563) (lf 882790749182656534) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953559221) (lf 114361021104176) (lf 12953559221) (lf 12953559221)) (lf 1908937) (lf 864790095440904244)) (node (node (lf 10773348923200854310916) (lf 1130533259983028262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 40136939708425) (lf 2105577) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 14362968150) (lf 4765048839) (lf 4765048839)) (node (lf 131404458762415) (lf 8559955857719852957704) (lf 131404458762415) (lf 131404458762415)) (lf 14967038151) (lf 3375425)) (node (node (lf 26939175854093) (lf 10403037198) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 17181081620) (lf 1515577) (lf 1515577)) (lf 7047258181) (lf 819744752580083736)) (node (node (lf 7896026202252887867526) (lf 16845766704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575607) (lf 17181474884) (lf 12953575607) (lf 12953575607)) (lf 1957999) (lf 1144019869408149568)) (node (node (lf 127005875364007) (lf 882806692436803640) (lf 127005875364007) (lf 127005875364007)) (lf 128106595147913) (lf 9445881521099733975230) (lf 1736860)))) (node (node (node (node (lf 155659) (lf 954862088592195628) (lf 155659) (lf 155659)) (node (lf 15637815433) (lf 1130533261996294212) (lf 15637815433) (lf 15637815433)) (lf 936861435992506508) (lf 3195149)) (node (node (lf 9731907717) (lf 1130511267736879112) (lf 9731907717) (lf 9731907717)) (node (lf 11879686289) (lf 1153022668803866632) (lf 11879686289) (lf 11879686289)) (lf 1827019) (lf 3211625)) (node (node (lf 7674638247921714299016) (lf 1130538755930636302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953526425) (lf 9076590800270807924758) (lf 12953526425) (lf 12953526425)) (lf 7986815079) (lf 864780749256523806)) (node (node (lf 1286299) (lf 2097403) (lf 1286299) (lf 1286299)) (node (lf 1153027620231119024) (lf 135256305746036) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16443416757) (lf 6346391609265000529936))) (node (node (node (lf 1409359877) (lf 117659421818926) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 140750777180230) (lf 59926672416805) (lf 59926672416805)) (lf 999913480043151502) (lf 3260709)) (node (node (lf 86321394720907) (lf 698140415009931276) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025317) (lf 114358605185036) (lf 134702591025317) (lf 134702591025317)) (lf 17114587295) (lf 3252619)) (node (node (lf 117108525703317) (lf 1130533258775068692) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056371) (lf 101166210285606) (lf 2056371) (lf 2056371)) (lf 16577781927) (lf 123156846370860)) (node (node (lf 999903581552459918) (lf 792724804284579878) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7822338331541218279556) (lf 1153030368606601272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577896681) (lf 6641539518842936737816))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 1130538761970434152) (lf 26941189349415) (lf 26941189349415)) (lf 14295916693) (lf 3309873)) (node (node (lf 9961448974183116652550) (lf 1044920335097200652) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 130851414065166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990887) (lf 107212853870608)) (node (node (lf 47830836371475) (lf 936833944711200790) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992669) (lf 135251742343216) (lf 12684992669) (lf 12684992669)) (lf 16040943787) (lf 1144013272338382900)) (node (node (lf 15369347237) (lf 1130538757541249062) (lf 15369347237) (lf 15369347237)) (lf 57729796874309) (lf 1153056760913526968) (lf 1008923974476415000))) (node (node (node (lf 13355786375) (lf 1835220) (lf 13355786375) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 7305586267904576503816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 118211661586583) (lf 3178821)) (node (node (lf 44533509398543) (lf 1130494775464869902) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953542169) (lf 8560181044298291658772) (lf 35737953542169) (lf 35737953542169)) (lf 7852564549) (lf 10939990040)) (node (node (lf 13745439023113) (lf 16845930564) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 130855172161606) (lf 12819292335) (lf 12819292335)) (lf 140203773485231) (lf 13423370312)) (node (node (lf 11208532105) (lf 1130517868027969592) (lf 11208532105) (lf 11208532105)) (lf 15638012101) (lf 17249067201) (lf 7084324430306089467934)))) (node (node (node (node (lf 1204357) (lf 7896026213243641315372) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 1130537660042870852) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14027415751) (lf 3277077)) (node (node (lf 13490069641) (lf 1130517864806744072) (lf 13490069641) (lf 13490069641)) (node (lf 3691421747) (lf 9076680864566774104072) (lf 3691421747) (lf 3691421747)) (lf 1728667) (lf 3342697)) (node (node (lf 10134659219) (lf 738675560972320788) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371881738282) (lf 7674728322658879438870) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7449927751) (lf 10940039198)) (node (node (lf 103914386137229) (lf 828752501791981604) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 1153022670682914852) (lf 1614019) (lf 1614019)) (lf 69826975031351) (lf 7379472327789397770256))) (node (node (node (lf 2483134469) (lf 100067638165556) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 1062963871671484496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1071978770662473870) (lf 3211559)) (node (node (lf 112710479126669) (lf 747682759690207244) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759956) (lf 135249326424076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 140752589668560) (lf 3187075)) (node (node (lf 117110136348821) (lf 1130537656821645332) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 129753513033766) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1621353597059760200) (lf 819750800632234030)) (node (node (lf 319523) (lf 1130511269750145062) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 8560181070686570725444) (lf 1630279) (lf 1630279)) (lf 17249001657) (lf 1008900884731887640))) (node (node (node (lf 1006706695) (lf 117660629778496) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 1130537662727225452) (lf 61026184060943) (lf 61026184060943)) (lf 14295802005) (lf 3178809)) (node (node (lf 10671497359) (lf 1130534357749841932) (lf 10671497359) (lf 10671497359)) (node (lf 135801968418967) (lf 82473304375316) (lf 135801968418967) (lf 135801968418967)) (lf 1925315) (lf 819744752043212816)) (node (node (lf 87421443301511) (lf 1130534358420930582) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592287) (lf 129754720993336) (lf 4362592287) (lf 4362592287)) (lf 130307900154029) (lf 123157517459510)) (node (node (lf 8412526040113556504708) (lf 891809493645049904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912455614661) (lf 208914994790460) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 698134917183275016) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 101164197019656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1761493) (lf 3342661)) (node (node (lf 44533509398537) (lf 882790748645785614) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 96767089967126) (lf 12416639157) (lf 12416639157)) (lf 16443580645) (lf 98966986522676)) (node (node (lf 1261021641035644936) (lf 16846028880) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114325167) (lf 127557308317776) (lf 17114325167) (lf 17114325167)) (lf 1144045712696983726) (lf 15034056899)) (node (node (lf 15637815463) (lf 1130534360702631992) (lf 15637815463) (lf 15637815463)) (lf 8560226109437932765320) (lf 3187075) (lf 1008906382692761630)))) (node (node (node (node (lf 1204359) (lf 15033794604) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 1044943975603830854) (lf 3154485291) (lf 3154485291)) (lf 14027382927) (lf 3359007)) (node (node (lf 9597722763) (lf 1071941932593037320) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 9076734907762302648328) (lf 1482805) (lf 1482805)) (lf 1843423) (lf 3162479)) (node (node (lf 7748434236364146507923) (lf 1130504671472320532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 101166076067876) (lf 1548443) (lf 1548443)) (lf 16040927463) (lf 810742501865848876)) (node (node (lf 846763051944411276) (lf 1130512369127571492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1153022670817132582) (lf 1613893) (lf 1613893)) (lf 17114783975) (lf 7379517363785671557136))) (node (node (node (lf 4630814725) (lf 15033860148) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 1130537660848177232) (lf 130304007577765) (lf 130304007577765)) (lf 14027432081) (lf 3326247)) (node (node (lf 112711552966797) (lf 828747552983023628) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 90169483231246) (lf 1499191) (lf 1499191)) (lf 942183) (lf 3441021)) (node (node (lf 7822230218758660702340) (lf 738675561106538518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532541) (lf 17181229094) (lf 532541) (lf 532541)) (lf 197919140266056) (lf 963865988708352046)) (node (node (lf 1466531) (lf 1130517866820010022) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 8560226107782356140102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2105589) (lf 6715425574329711493144))) (node (node (node (lf 2617368583) (lf 14228717640) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 78074452492296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1761367) (lf 3391803)) (node (node (lf 11745353871) (lf 1130538755796418572) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925142) (lf 108861583835156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8929278100447367282850) (lf 116559172468752)) (node (node (lf 100615985488007) (lf 16845668388) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 17181376568) (lf 8523341879) (lf 8523341879)) (lf 1067481769849749676) (lf 900827140743299136)) (node (node (lf 10847144907794593103878) (lf 1062946279485440048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027399367) (lf 141304358953151) (lf 963870386285101110))) (node (node (node (lf 13745036271623) (lf 1130485978969063432) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416622097) (lf 127552476479496) (lf 35737416622097) (lf 35737416622097)) (lf 1843413) (lf 3244369)) (node (node (lf 114908697059469) (lf 936833944174329870) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515703) (lf 127553416003606) (lf 1515703) (lf 1515703)) (lf 15906676933) (lf 13691805852)) (node (node (lf 101715094462613) (lf 16846258284) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806208975238779568176) (lf 130857453863016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443662547) (lf 1736867)) (node (node (lf 12416589989) (lf 140749837656120) (lf 12416589989) (lf 12416589989)) (lf 114912724082885) (lf 3318163) (lf 1008923974879068190))))) (node (node (node (node (node (lf 90119) (lf 6641611587432091074604) (lf 90119) (lf 90119)) (node (lf 15637717129) (lf 1044942876092203076) (lf 15637717129) (lf 15637717129)) (lf 130306155323533) (lf 3227913)) (node (node (lf 9740205143286557491204) (lf 1130494775062216712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953460911) (lf 7305739390291907379208) (lf 12953460911) (lf 12953460911)) (lf 1843353) (lf 3162467)) (node (node (lf 114908697043081) (lf 1071941932995690510) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 6494001593950499291158) (lf 12416622745) (lf 12416622745)) (lf 9003074085041038983332) (lf 783715955963707422)) (node (node (lf 12416393365) (lf 16510050422) (lf 12416393365) (lf 12416393365)) (node (lf 869299194305118384) (lf 17181802604) (lf 869299194305118384) (lf 869299194305118384)) (lf 7852679221) (lf 17046986878))) (node (node (node (lf 7158066364012550996100) (lf 109962840309806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1130534361642156102) (lf 1417261) (lf 1417261)) (lf 14966907023) (lf 3178789)) (node (node (lf 24740152582149) (lf 698136016963354636) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987297813) (lf 96766418878476) (lf 64324987297813) (lf 64324987297813)) (lf 14967038111) (lf 3482023)) (node (node (lf 117108525670547) (lf 1130517865612050452) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 135250937036836) (lf 2056383) (lf 2056383)) (lf 16040911047) (lf 900827139401121836)) (node (node (lf 855771350710796430) (lf 1098968479434702884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377247941) (lf 1153056756349190192) (lf 125908377247941) (lf 125908377247941)) (lf 140204310421687) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 14228570166) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 1130534363923857512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295916691) (lf 3178801)) (node (node (lf 1171471) (lf 1130512367516958732) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 108861181181966) (lf 30239992635415) (lf 30239992635415)) (lf 1876163) (lf 3506559)) (node (node (lf 30238650343447) (lf 1130511268676403222) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559197) (lf 127555160834096) (lf 12953559197) (lf 12953559197)) (lf 1925227) (lf 112162266964020)) (node (node (lf 10773348927598900822020) (lf 1071947981182058534) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 57729796874311) (lf 17248886969) (lf 105563317338136))) (node (node (node (lf 9597689991) (lf 1835212) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 82472499068936) (lf 131403519221903) (lf 131403519221903)) (lf 16577650887) (lf 3408193)) (node (node (lf 44531361898509) (lf 16845488142) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558581) (lf 1153018271562596372) (lf 35737953558581) (lf 35737953558581)) (lf 7047258149) (lf 864780748853870616)) (node (node (lf 7896026205551489900678) (lf 12349300792) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575599) (lf 114362497499206) (lf 12953575599) (lf 12953575599)) (lf 69826438291503) (lf 112163609403464)) (node (node (lf 8486322024707295297670) (lf 1130511270958104632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027399365) (lf 9445881521099197104318) (lf 14362574934)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896017206044386557996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 1071964473856475204) (lf 15637880969) (lf 15637880969)) (lf 1062963875027697804) (lf 3244301)) (node (node (lf 10268778629) (lf 891797947497889800) (lf 10268778629) (lf 10268778629)) (node (lf 12953460881) (lf 7305793433487435923464) (lf 12953460881) (lf 12953460881)) (lf 2056415) (lf 3228009)) (node (node (lf 936845489248256140) (lf 1130485979774369812) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1515673) (lf 1153018271696814102) (lf 1515673) (lf 1515673)) (lf 7047274567) (lf 112161126072350)) (node (node (lf 1302683) (lf 747687708499165220) (lf 1302683) (lf 1302683)) (node (lf 1153027620096901296) (lf 17181868148) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1103514964915290292) (lf 6420178585559972954128))) (node (node (node (lf 2483101701) (lf 15033810990) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 140754334302278) (lf 59926672416781) (lf 59926672416781)) (lf 1071971074081079438) (lf 3309861)) (node (node (lf 112710479093899) (lf 10403020812) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 127552744914956) (lf 134702322458773) (lf 134702322458773)) (lf 15101321425) (lf 3277175)) (node (node (lf 117110136316053) (lf 1071941933398343700) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400987) (lf 107763280150566) (lf 1400987) (lf 1400987)) (lf 15503777959) (lf 11544059948)) (node (node (lf 8191210140077751713934) (lf 1130500274633703462) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 8560226100085774745656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023669) (lf 1008893188150378520))) (node (node (node (lf 13221666949) (lf 7896107289032050409536) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 140754334580840) (lf 26941189349391) (lf 26941189349391)) (lf 134704470319301) (lf 3359031)) (node (node (lf 87420906365067) (lf 1130531059214909452) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 134149948997646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892547) (lf 774708755769425936)) (node (node (lf 47832447049751) (lf 1130517865746268182) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 17181311024) (lf 1564735) (lf 1564735)) (lf 9224444023324234301610) (lf 864791194952532022)) (node (node (lf 12148056197) (lf 140754334040102) (lf 12148056197) (lf 12148056197)) (lf 44535120437257) (lf 2089211) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 15034138710) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 7674521149379438624776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135804116164759) (lf 3195205)) (node (node (lf 26939175837705) (lf 792718756098211854) (lf 26939175837705) (lf 26939175837705)) (node (lf 1405154423445291032) (lf 8560226080294565445652) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 7852564517) (lf 89620802142238)) (node (node (lf 31337759301653) (lf 13288824902) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292319) (lf 134153707094086) (lf 12819292319) (lf 12819292319)) (lf 16040943791) (lf 1144024269602144328)) (node (node (lf 15637733541) (lf 1130531062167699512) (lf 15637733541) (lf 15637733541)) (lf 13490495625) (lf 17248821441) (lf 7895981169550786134046)))) (node (node (node (node (lf 1335429) (lf 1008906383632285740) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 1130538759554515012) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14027415695) (lf 3162391)) (node (node (lf 7379382255801213173892) (lf 1130531058946473992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282405043) (lf 7674737322161552801800) (lf 12282405043) (lf 12282405043)) (lf 2056395) (lf 3178861)) (node (node (lf 14161191059) (lf 1130493676355878932) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 8560172038198548529174) (lf 1564861) (lf 1564861)) (lf 7449927719) (lf 1144003926154002462)) (node (node (lf 86321998758028) (lf 1130504672546062372) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630403) (lf 6789194543922755797030) (lf 1630403) (lf 1630403)) (lf 13798700558169410289718) (lf 918828891647606800))) (node (node (node (lf 4630618117) (lf 1008911881727377460) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1071971070926241872) (lf 97318390292621) (lf 97318390292621)) (lf 184723389874192) (lf 3227943)) (node (node (lf 112711552868493) (lf 1130494775330652172) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002839869819446395028) (lf 17181016076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 843877) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 1130538756333289492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 130853024677926) (lf 1548349) (lf 1548349)) (lf 197919140266084) (lf 864786796906020910)) (node (node (lf 1351843) (lf 891803996086911014) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 8560226106682844512324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2023657) (lf 94568200896536))) (node (node (node (lf 1543577607) (lf 15033958464) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 1130537662861443182) (lf 25841409253391) (lf 25841409253391)) (lf 16443416725) (lf 3211577)) (node (node (lf 11745239183) (lf 1098963530625744908) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 7674521155976508391444) (lf 135801968320663) (lf 135801968320663)) (lf 1925283) (lf 900809545336029200)) (node (node (lf 100615985504407) (lf 1130537656955863062) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523358271) (lf 130854232637496) (lf 8523358271) (lf 8523358271)) (lf 130307497500845) (lf 12215148598)) (node (node (lf 1368103) (lf 1130512369932877872) (lf 1368103) (lf 1368103)) (lf 13490512069) (lf 2089087) (lf 810742501396086828))) (node (node (node (lf 13355901063) (lf 698136016694919176) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 107761266884616) (lf 1450033) (lf 1450033)) (lf 1843415) (lf 3162439)) (node (node (lf 10035244958226898321416) (lf 1130511268139532302) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953526455) (lf 101165136543766) (lf 12953526455) (lf 12953526455)) (lf 15638241477) (lf 105564056289344)) (node (node (lf 1261038683667218440) (lf 15570526312) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114325151) (lf 130855843250256) (lf 17114325151) (lf 17114325151)) (lf 1990771) (lf 1671331)) (node (node (lf 12416508041) (lf 1098979474550980664) (lf 12416508041) (lf 12416508041)) (lf 1679563) (lf 3219847) (lf 1008911880250982430)))) (node (node (node (node (lf 1335431) (lf 7379517380278345973806) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1130531063107223622) (lf 11745468587) (lf 11745468587)) (lf 14966988943) (lf 3408159)) (node (node (lf 13624254603) (lf 1130534357481406472) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 9076842994153359736840) (lf 64324987412517) (lf 64324987412517)) (lf 17114603743) (lf 3244399)) (node (node (lf 1220629) (lf 882790749048438804) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 108862657576996) (lf 2056381) (lf 2056381)) (lf 16577798375) (lf 810742495423397932)) (node (node (lf 1302559) (lf 1044925283906158628) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 9076626843361478115376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17114783959) (lf 7379562399781945344016))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 1130538760359821392) (lf 103915728511117) (lf 103915728511117)) (lf 15101206673) (lf 3391789)) (node (node (lf 6346382602072256233604) (lf 1130504670935449612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339772796967) (lf 91268994875406) (lf 31339772796967) (lf 31339772796967)) (lf 106994141370981130044981282) (lf 3539325)) (node (node (lf 7822230220957683957892) (lf 1130494776001740822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 101166881374256) (lf 4094074925) (lf 4094074925)) (lf 197919140249672) (lf 123156980588590)) (node (node (lf 1351717) (lf 1044926383417786406) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9076843033735778336848) (lf 1646665) (lf 1646665)) (lf 17248985273) (lf 7379508360984463310872))) (node (node (node (lf 4764852231) (lf 15034024008) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 81372987424776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 65426780905495) (lf 3440955)) (node (node (lf 6420178585566483398790) (lf 698139315632504846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076626847213796245654) (lf 127553281785876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1876069) (lf 10939924496)) (node (node (lf 6715326495144419672198) (lf 11141341222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243487) (lf 108864805060676) (lf 4228243487) (lf 4228243487)) (lf 130307833036972) (lf 112163072270400)) (node (node (lf 10847144912192639614982) (lf 1071953478740197424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 114912455614601) (lf 141304358887615) (lf 12886179904))) (node (node (node (lf 40133315338247) (lf 10402988040) (lf 40133315338247) (lf 40133315338247)) (node (lf 35737416605713) (lf 135249057988616) (lf 35737416605713) (lf 35737416605713)) (lf 15101239449) (lf 3293521)) (node (node (lf 97316511015049) (lf 1130517865209397262) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953526453) (lf 130851950936086) (lf 12953526453) (lf 12953526453)) (lf 15906676901) (lf 14228414620)) (node (node (lf 10268893333) (lf 15973179502) (lf 10268893333) (lf 10268893333)) (node (lf 1441187619047702584) (lf 135255500439656) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577880275) (lf 123159664943190)) (node (node (lf 11879620745) (lf 891820488761327684) (lf 11879620745) (lf 11879620745)) (lf 114912724082829) (lf 3350935) (lf 117658348077086))))) (node (node (node (node (node (lf 286727) (lf 918829993038299180) (lf 286727) (lf 286727)) (node (lf 12416589961) (lf 1130531062973005892) (lf 12416589961) (lf 12416589961)) (lf 130305886822541) (lf 3293449)) (node (node (lf 9740205143287027277830) (lf 1130504670667014152) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702673) (lf 7674674271766769500168) (lf 11879702673) (lf 11879702673)) (lf 1646745) (lf 3195235)) (node (node (lf 114910844559501) (lf 1130534357884059662) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953526425) (lf 7305658333195195957270) (lf 12953526425) (lf 12953526425)) (lf 1892455) (lf 810737553727979550)) (node (node (lf 12416393353) (lf 16846340214) (lf 12416393353) (lf 12416393353)) (node (lf 1153027620231151800) (lf 135255903092846) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1675403390463279156) (lf 83572547584016))) (node (node (node (lf 1089541) (lf 123158993944622) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 1130537660177088582) (lf 59926403964965) (lf 59926403964965)) (lf 16040648847) (lf 3195173)) (node (node (lf 9887652990688889487364) (lf 698139315498287116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447573) (lf 101164465455116) (lf 103916265447573) (lf 103916265447573)) (lf 2089183) (lf 3309941)) (node (node (lf 86321931657349) (lf 1044920335634071572) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466539) (lf 17181212708) (lf 1466539) (lf 1466539)) (lf 16040911015) (lf 112161730093100)) (node (node (lf 999886538786652302) (lf 1130537657895387172) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747289221) (lf 7674728341350577111096) (lf 117111747289221) (lf 117111747289221)) (lf 140204310192311) (lf 15033565200))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 1099005862830047336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8929188018558074372242) (lf 3211569)) (node (node (lf 17043571204107) (lf 936833944040112140) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258023) (lf 114358739402766) (lf 65424633258023) (lf 65424633258023)) (lf 1876131) (lf 3539327)) (node (node (lf 47830836387863) (lf 891797948437413910) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 129754184122416) (lf 12685058221) (lf 12685058221)) (lf 7449976939) (lf 123157383241780)) (node (node (lf 12148121765) (lf 1130534359494672422) (lf 12148121765) (lf 12148121765)) (lf 44535120453641) (lf 2105529) (lf 109961363914776))) (node (node (node (lf 10134560903) (lf 17047322750) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 6124994647185017716744) (lf 131403384971407) (lf 131403384971407)) (lf 14430036119) (lf 3440961)) (node (node (lf 26939175854089) (lf 738675560569667598) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772813337) (lf 7674674278363839266836) (lf 31339772813337) (lf 31339772813337)) (lf 7315693637) (lf 112161126023192)) (node (node (lf 7896026205551422750854) (lf 16845832248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 127556637229126) (lf 12953575583) (lf 12953575583)) (lf 1648378493627318318) (lf 963880284506996808)) (node (node (lf 11879637157) (lf 891813891691561016) (lf 11879637157) (lf 11879637157)) (lf 128107132035269) (lf 9408965512754617893054) (lf 1835164)))) (node (node (node (node (lf 1106053) (lf 98967589650476) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 1130534361507938372) (lf 828759099600830600) (lf 828759099600830600)) (lf 1062962225558880396) (lf 3244303)) (node (node (lf 13490004101) (lf 1130512367248523272) (lf 13490004101) (lf 13490004101)) (node (lf 864788446912544912) (lf 7674728314962298044424) (lf 864788446912544912) (lf 864788446912544912)) (lf 1826971) (lf 3260777)) (node (node (lf 936845489248239752) (lf 10403086356) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 516147) (lf 7305739397988488773654) (lf 516147) (lf 516147)) (lf 7047274535) (lf 116559172583454)) (node (node (lf 1269907) (lf 792723704772952100) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 17181884534) (lf 565315) (lf 565315)) (lf 2023543) (lf 7084261372214724771856))) (node (node (node (lf 4630585349) (lf 1144037462332391470) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 1044949473161969744) (lf 59927477723173) (lf 59927477723173)) (lf 1071978771065159822) (lf 3326245)) (node (node (lf 112711552835723) (lf 16845471756) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 129751768203276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 17248821471) (lf 3342711)) (node (node (lf 99516339626117) (lf 1130534358286712852) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 108862791794726) (lf 2056363) (lf 2056363)) (lf 9076870068535266164902) (lf 13087637548)) (node (node (lf 1335331) (lf 1130504672680280102) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1153049060304551992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17249001705) (lf 86871619387416))) (node (node (node (lf 13221798021) (lf 123158994092096) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 1130534364192292972) (lf 26941189316623) (lf 26941189316623)) (lf 117112149942421) (lf 3408183)) (node (node (lf 87420906365063) (lf 1062934733606715404) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107859607) (lf 135249460641806) (lf 101717107859607) (lf 101717107859607)) (lf 1892515) (lf 774698305241579536)) (node (node (lf 84023517546404981246148614) (lf 1130531059885998102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592311) (lf 108863999754296) (lf 4362592311) (lf 4362592311)) (lf 1941613) (lf 900827140072210486)) (node (node (lf 15369281669) (lf 1130504673351368752) (lf 15369281669) (lf 15369281669)) (lf 57729259970569) (lf 2056435) (lf 15033630744))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 8559964864919107715080) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 135804116066455) (lf 3227973)) (node (node (lf 44531361882121) (lf 1130500273023090702) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405158271937331224) (lf 90170020102166) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 6778560549) (lf 94568940011564)) (node (node (lf 31337759301641) (lf 16845946950) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325175) (lf 135253218738246) (lf 17114325175) (lf 17114325175)) (lf 17114718439) (lf 14228750499)) (node (node (lf 12416589991) (lf 1130533261190987832) (lf 12416589991) (lf 12416589991)) (lf 128106595131529) (lf 141304291655872) (lf 7084333437505344225310)))) (node (node (node (node (lf 1597573) (lf 1008911881190506540) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230536) (lf 936857584546742342) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 14966988999) (lf 3277079)) (node (node (lf 1138699) (lf 1062934733338279944) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 8560181037701221892104) (lf 12148170899) (lf 12148170899)) (lf 1663131) (lf 3195245)) (node (node (lf 12013723795) (lf 1130494775867523092) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 8560226081394077073430) (lf 1548467) (lf 1548467)) (lf 7986798631) (lf 783720904101576748)) (node (node (lf 103364630364308) (lf 882795697320525860) (lf 103364630364308) (lf 103364630364308)) (node (lf 1663171) (lf 9076590809066900946982) (lf 1663171) (lf 1663171)) (lf 17114783987) (lf 6715398548333900709904))) (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1130534362313244752) (lf 95119232770189) (lf 95119232770189)) (lf 14027432137) (lf 3260711)) (node (node (lf 95118293049477) (lf 792718755963994124) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 7674584201973245181964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 876645) (lf 3391869)) (node (node (lf 7822122132367603810436) (lf 10403102742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 134151559610406) (lf 4362575925) (lf 4362575925)) (lf 1621353597059760200) (lf 900827139535339566)) (node (node (lf 1368227) (lf 1130512369261789222) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 9076734940747651481668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023609) (lf 1008901984243531800))) (node (node (node (lf 2617319431) (lf 1144037463540351040) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 1130538762373087342) (lf 61026049777679) (lf 61026049777679)) (lf 134704470204565) (lf 3277113)) (node (node (lf 10671480971) (lf 1130537656284774412) (lf 10671480971) (lf 10671480971)) (node (lf 7010591510958326464662) (lf 96766955749396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990851) (lf 900827137522073616)) (node (node (lf 118209782161559) (lf 1130538756467507222) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 134152767569976) (lf 4228309039) (lf 4228309039)) (lf 130307833233612) (lf 12214362166)) (node (node (lf 10846928735012479320070) (lf 1130517867491098672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 128106595147973) (lf 210015244697662) (lf 112161730035756))) (node (node (node (lf 13356032135) (lf 1130481580922486792) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 108860778528776) (lf 35737416622125) (lf 35737416622125)) (lf 15101255833) (lf 3293511)) (node (node (lf 79724190736521) (lf 891797947900542990) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 108861718052886) (lf 12953526455) (lf 12953526455)) (lf 15638241445) (lf 109964250284104)) (node (node (lf 1261038683667202056) (lf 16846225512) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1581121) (lf 135253889826896) (lf 1581121) (lf 1581121)) (lf 7986913395) (lf 1671363)) (node (node (lf 15637880999) (lf 1130537659237564472) (lf 15637880999) (lf 15637880999)) (lf 13758980235) (lf 3285391) (lf 13691502622)))) (node (node (node (node (lf 1204363) (lf 1008906383766503470) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1062958374113345606) (lf 11611234443) (lf 11611234443)) (lf 16040730767) (lf 3440927)) (node (node (lf 11476787339) (lf 1130537656016338952) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 78074720927756) (lf 31339638464533) (lf 31339638464533)) (lf 15101321375) (lf 3285391)) (node (node (lf 10182836929063844724740) (lf 891797948303196180) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564851) (lf 114360215797796) (lf 1564851) (lf 1564851)) (lf 15638257863) (lf 819749701120606252)) (node (node (lf 1288063580368977934) (lf 1062939682415673380) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11953940559313576148996) (lf 1153022671488221232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17114783927) (lf 918844284810625040))) (node (node (node (lf 10000343173) (lf 1008911881861595190) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 1062977065811017832) (lf 130304007577741) (lf 130304007577741)) (lf 123709085556881) (lf 3359023)) (node (node (lf 7526974222789667537028) (lf 882790748511567884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772698647) (lf 96766553096206) (lf 31339772698647) (lf 31339772698647)) (lf 1892581) (lf 3359103)) (node (node (lf 7822230220957885309060) (lf 1130500273559961622) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499765) (lf 107763951239216) (lf 499765) (lf 499765)) (lf 1908967) (lf 11678277678)) (node (node (lf 29140078338053) (lf 1130531060959739942) (lf 29140078338053) (lf 29140078338053)) (lf 44535120453701) (lf 2007273) (lf 7896017195049270280216))) (node (node (node (lf 2617434119) (lf 15034122444) (lf 2617434119) (lf 2617434119)) (node (lf 97318524477583) (lf 7305577260705321746440) (lf 97318524477583) (lf 97318524477583)) (lf 14430134471) (lf 3473723)) (node (node (lf 1187857) (lf 698140415144149006) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 134150351650836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315726437) (lf 774708756306296856)) (node (node (lf 7895918115861830975622) (lf 16845684774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 127556503011396) (lf 8523341871) (lf 8523341871)) (lf 1067481769849749676) (lf 123158188548160)) (node (node (lf 12282355879) (lf 1130537658700693552) (lf 12282355879) (lf 12282355879)) (lf 15638012103) (lf 140204310388927) (lf 112163609083976))) (node (node (node (lf 40133852274697) (lf 16845438984) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369121227842879504) (lf 17180983304) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1745097) (lf 3342673)) (node (node (lf 114908697059465) (lf 1044920335231418382) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526453) (lf 134150485868566) (lf 12953526453) (lf 12953526453)) (lf 16443547845) (lf 1335452)) (node (node (lf 101715094462601) (lf 16846274670) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702576) (lf 17181769832) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577880243) (lf 1835171)) (node (node (lf 15637815461) (lf 1130512371275055172) (lf 15637815461) (lf 15637815461)) (lf 112713566560397) (lf 3547567) (lf 9371909846634584522782))))))
set_option maxRecDepth 524288 in
private def p20544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31be33b8c6f03b531de3048c758cc219e46134c7386ea31c6255813e8d271a4c31d4c51857e0a8c30c8c50847b114c09b4235847a08d41994c6798ce18ea637c6810c7113462688572847f08fc20380c098db137c29c4c6b95861a22634c25103b5319e330867907692b2e1ca83d91595319627f845115f12f361c98bcc800701540a780030109318e1648c508d2719843498534956f00b40148ab698c3313402c8c5f8d220214303c6810c0d0b7e294806b07750b7616e831f05bd317601e80f71861194e0d8865298a306cc6284c5b82c6058400980d3012931660d982c103ba2dcc29d460f8c6a1aac3074c5789ae132c5f84c558026003c0ae4c53801e057a628c50f00be0772627c1b3022205b415f81dd029e18dc30bc69f0c2d0ae62ce859f02c10ad615c831705692fde24d84b282cb0dcc5fb416182ca006c0b0456187ea10aa2aec01f015a2f4a260c56109821572626c50d0a71312e10d825c9893140c0e9444f889e1262623c0d7004907961b6837103c931161b582d6988713640124c418226057a61fc4bf098215ca61ec6610d2530ee27d8be49873018c61bc5390be717cc34441c3836200cc11881c2986b026c06e4c3389421262618c09b01812f6e0c68bdb093130be0db86c38a5607920d4c4a903511ac616686c30ca31ac432841ab86e206aa0ccc18b033130b61b28572843f06e410f8024966301645984c2b85820772614c6010be717cc33a83b4984f14641dac391076930961c88063076d302e0db852709b5300e334860088c30464230844697f7112457c4bf98106189e3138bcf8d6a180a346c68d0c931aac3244b758a6e076c5b9c6690d1119f6340867c8c8b1acc3224b3187220ed40418b2f8cea1acc3004b2d93ee0a7c4994af987260fb4565c043075d2b1e26d85cf0afa12621bdc35106f52b1619d85d2873b0e3c1ce4ac38d6619d255cc1b103852aae033809483c3084410c81e1012915ee2e7857a953f0e3c27183cb07391a3e1fa840a8af715ec24c4653853e139401b81c48c330bb431886b30ca517de2fb80f101c62b1a2fbca9f01d62aaa2fac113026d11ae25583750bc90ff61b68bce871b0d640a281a087170d44601413f831a06a209cc139002604fa177c38d062a0e2a04ec04d075501f604e83fd018101ee358861880a30dcc2f3400780aa015c02c805301be01f403d80ed08d617dc5628af716822cbc12f80510a0e001a0f9c4e50385001e0f98b67000e00040f381ef163a17d45a7405180a207cc5b381b7000e00040f781e5169e079c16a8b1d16de139428582ee8bef03bc02a80530bee2be420d8ab88caf0e5460545f781de016402985f70cae2b1c5fd8b748caf17dc029841b08322b2a2fbc46b01da03bc03d807d01be015c0298051000e00045618b43158e2cc412f81f317ea2dcc16781e70a122d4458f85f589ca0bbe29c868b0d1e17d42fb86270cae070c177822506ee0a3a561c05700a62fe45618b2d03e6106c5644ac380fa015c0298b2d072a0144296841b15862fc623383ba95870f4c5f88ac2984711941dd4c218a1214ea60fc29505b1306e026813a98070cec1bf4655981a19525b5c6b30d112d9608981628bcf17342f3446b81da015402b805300a20aec5b2846b15722bc4579825f17e92d9615d80ed01de01f402b805900a60144003800116ca2b145a08b2f04be06dc0f284bf0992141c293852103ce2dac5b38b1d09ca2fc429c8c030d1617d431381c3044a08c460d8b6888d703bc02b805308d62cc4596c41b157911ae15d80ed01de014c0288bf508d62d0c12f8ac688d7014415d8bf50a5a0e54076805700a6307c59683d3077612842358413083623944718498983f0aec0288bf500fa014c5fc826104be07cc5658bf115912fe607680ef00b2014c5fc4c1d872606d40278024983710042ad4c19899a12fc1d88437075d1a9e60985388d371acc34d45fb8bf61a9a60bc413082e11ac24c4c15920e241424c4c13981a1a2a608c503009e0eb2607c6810ce1303635a86269817119c1ed83ba8c5f044c02582ad027517f62fe862e814306440504c0987ea10e42054c07883610641384b2d95862cfc12f8b2c980b17340f285270a56179a601cb5d17ea2cb2600c1b703c92ffe089815c97fb0d2c0cb4125826204940124bfb883e109c5b24bf996862afc20d8b40835712a40c680db03552fde2e684a70ae217925fac1b70a5a07925f9c66f0c1b1aac3064bf18a122fa25f6c18b17d9184e34f86128d331aac34c4bef8d6a19b2004c0090002139c2a8839d0d321aac337463d8d7218f25f6c34503312fae33886810c592fa6004800109c60e7429c8be78cda1ad43454be58a921562183c285060d2f8e10e826c860f0c1c1c24be1817206625efc1b903760cca5e8c34f17a12f760e3834704852f6e08c81a88daf0e5c1cc84988dab1b5c36a802497b30a545ebc21d068e0cca5eac34902522efa5e9c199032a0d2409d4bd185260b325e7c18d02aa06a25e6c4ff075d2f2e31286698d6618c22ffc5ff0cd11a162f986850979190635286408c7f1b0431f4bc9822600925e3c18d03551ade35c86b68d8b198c30dc6c10c351a0e36286238d06188a35fc6c10d7d2f1617e834307092f0e35f86c10cc52f060c580bb069606620cbc18b0256065a5dfc18b032d15362a6832d0931) (ReplayFast.packedGroup 6 0x31626abc04f075d3556014850901de354e61e808288c7118c22f8498824304840e24d5187a61a926a7c16b01093536229809c883b107424c4d4b8a1230da1f3c4f507ce1a92672c04d19c91a9602486a4884b13b469f442388461092634c51518d1352615084ed0389351e277839c9a4b144c01480ef166119560e282ed8caa0bb2090cd25024135161e28536955706045554d4380b634e26a0c06501ee060404a4d3f806608a455c4d3d80720a7c0e24d3b80be0afc65a4d398132038c0654d3780c6143c27183c1186d34d601d83c11a660712694cd290d151a3613f868d0a7534ce606868b189930ce2208c329a63341431241438d4e07ca006c143001934be27286a69a5b13943298d2b981a1a2c29a4d29981a0712693c4a9027d3496309862a99f70afc67d4d2386922efa690c03b09ca347e66a85369a3b139429c4d1b8a1e333a68cc03b073933662878cd89a230b3c6888bf49a2f146403182510c7534561348d138a4e3002688c1df01b6058266dccdb19ed343e0898c1a8a8b15142b345338d1614ca686c457076114f629e8cf69a170da41c44d0986ce0e225f9c4e7013200d411680a917e60e7229ec53d08690c6618c8198991b017c6464cd999b232ba683c6891a0b2b0c6134d03877a14ea680c4ab178d33fe5f7868b0a7533f6348853a99f7138c0ee4cf989c214e267bc035153d13ae275839c99eb05241db4cf388a60eba678c04309ea0eb2065c24f019533be34981da99db197421a4ceb868a2efa674c367034931d615f8c748a7b1974337453b8a7a12d429d4ce789f63312672c4571799338e0358c0487ef0fdc0504ce19332266c24c4cdf8952069a66ec187042117e62fc863899b72f9c6674cd996e6333a66bcccf09c600e466ac68b19a72fbc1ce4caf80b632ba668c50f03b5333e2718536999b14941dd4ccb8d1214d2664c05d0cf118ee31d8c26998f13ec1d645818a8216d42df858109b533061b582d8815702ac012460f893e2f1a065c0cb0c1e076a33ccc270a32093c31dc6790c76076a651c4df0a69328624d8560992f12a41ba8bc698df057c0b1836d18c312a45e34c5b8b720bba62cc52d0775301628f83ba8af71b5c2bd444d87b211325e9c06d18b52f462878c5896eb0f246304b6b83162f4a360c50f16e91ae6287853a8d6b143c66046b38a2631ba356c0570c311aae0db8c048a9b17442a646a587262daa34fc053195d19c616086708d03015c650467b80c6325a0f9c1b103e507060d881c0838b06c40e243a1871e0e82330c2e517a1075e0d981d6876f0e441db41db8366076a0ecc1b303b1182633086088bf31a042fc46778d0219da308c6a50c2117c635c85f08c9b1b04326465f8d3e1ab232ec6ab0cf5182e35a860a801b1acc00643138cba0c4a32dc65f062517c632d8312801b17c400645f98bf2003263fc05d18fd315e03a8c5698fb018c63e41e5836e0792624c1b51891070e27481c288c30e642304c2780c6309a04ec3930139195e03a86568237063c08d45818b9e1602111c1b9044517862e685e08bc717342f145e58b9a17920cac18b0329066e0c5819a83a706d40e943ab87260eaa1d8c39307610eee1ca83ba853306ec14c44478732111a0d3c18d034d06b60c681ac834b06340d243ad87260eb21d4c393075101462538050990b14a4651446b8b9a11aa5fac07717e930461c98c1096d7100c1d6415182a200920eec50f036632fc0ee444d80860e5427f8acb075a113421844b78ace12dc29a42df87c20e5423282de8c6314343188b6b18992f6627d8c848ceb0dac5ec463b8cc218ea318c1b3072218c433a81dd076e0aec22d8162998b0fd42064b75836609445ba4c678a1a319a661c50d0be533065b28cbf96e614e265ec4e30a1a30da65dc3f5085132e62708534996f06dc10a457b8af6126408c8446996b06cc0ee4c8d8366143c6464c6f836631fc12b8c6e985314346144cb381c2020a361c073036e0b543614cb18a1a0ed2634c1b318d132be2878c78995b138c655c5090a6d32a60768082994f15242ab4c3d8c1230f429b4ca5987a1822028c57100a10f7e03a83de8897112c24c4425884a1262651c39500ea11bc1dd4c4f80be313a338c0570ce132860b882a30c311a5e35a869688630fd424c442d885a122c218458789d6161a30cc2c10c322d9234ec6ab0d39327e11684e719113276322827e8d47159c31d86610d450fae27a83ea8d5318ec2c386610d51326e11680a887d7114c1f546598d8219641894c79836631e264cc4f10111325e15f8c7c992b060c01f80949927150c04a4c7580c631d463e46718a2e2d942bb85950ce218ea648c5a305b9323e0318b6518eb31d431d43af87260eba322c6450c6118563598614991b0afc0ee4c85872601246424c7780b231dc0424c8b87ea10ba5b2c1b316c932262a38550835306a461a4bf18222053a1efc51f072a0f7c5f84c87899a133c0124c85880e0eb2641c3ff0931308e1ca851d07be308a640c5130acd31fe28983b48d5f01641da46878b2e136a338c6610d5d12f635a8687097917ee2fd8670985706cc02b8b658a2e30aa044c5490ab5021e043800101110e7e1c7802f073d05ee0bd8b6487d70e4c1f54bcf8a322cc2336cbcf0cd90fae02683ea98fb06cc28c81dc87d70fac1d74c7b88a617d263cc24f03b5)) (q (ReplayFast.packedGroup 6 0x2684076827f0c8e192c34b860b0c0e327c4cb804d122615340408005015115360c7818d02d205c40b5899312760b3c0ae44f38d4613cc4ac452181da009c24b848f09261484041805900aa33841ef893a8a4303b43bb8027092e123c24983bd0a42361c04088e700b20154670893b083631640ab840d0f6114860b8816f122624ec02683df132e0f0c4cc44f389e61a8c4be85470eee23a2279c80706360cb412386790d4625f43bb848f092e124c2a68027116221cc2748ab90c4a19a427988b30a23015c63444f38a8e22c427480271572303434586250c2a06c400a801706360ca44c788cb0a4207dc60088bb0aca22fc1c785110d0a15d426d84f311aa0ac42d2c2a1101d1446288851311b2308c4614565917622c40d88015002e0c6c194804d09ea229c15784db053e15d438e88050d0a14442b288d90b4a20424c7c5090a6e0ef41e783c9117e230c0268d5918b22fd445388ab08b60aec02a816b17e1201e40388ac91db06440c68dc8900f125c33c8043081e0c6c19682470d4625f42a38777100e23a627481c30c521a642a848b784a6038c13f48078322063440382530116037447346a392fa125c0c8818f183a103c33c831b065a091c45b86a2919f0c8c19483bd07920f444fe8a0117ea3164296865708ca0b6a45bc22d112f062c3eb46a38a8e01040c8818f183a009c45f887309ce1a8c45981ed11960f3c2848dbf18da231c37dc68b17de2a7a351c2510a2a015c35181da8cf31bec33c472f81063294667467986360cb412386790eee063c0c8872f14111dde3bb8dc1119d1dde114822d133d1c9e3938253049e2712393c497091e124c4748251182919e633c831b065a091c24b818f064606440c689db116e27744c78727046210342078393004a06dc13689ab0e32095c476843b01b919e618d832d048e125c0c781910cf2276c45b86fb131e08c4393840d081e0e4c01281b7098e26ac4e081c313a6189428c80630cd2076c0c68703083e10ec47680c90d991c9e4c782310e4d1bee24b818f031606440da8c1d004a103c37d467986360cb41238497031e06446e188970eee28cc0da8c1d004a103c1ca8a1f1166229445f88c300b619e41e083c3119608144394a3386460c6c19682471b861ddc1358897092e063c0c88a3f045a28cc0128393081e1c9a528c9b1049e23ca51fc8b3114a22c4127822b0e3128ce18d832d048e225c116872c8eef225c18d832d048e125c20f840d0eee287e11687268eef1ddc458822b0e4d282639680248eef063c0c881b50eee0092394c35306f91c9e0c781910e4e1ca4012489786360cb4123818f0322225c01288cf036a267c114818b0ddd270624b89031ae60eb2481c3d907ae084a44bc31b065a091c6e188cf092e0e4c20788971b8a267a44bc9c1072a287c28c8393141200d426281d3120628fc102889701da0f0c598490393820e5450f80630a320e4c50483c109c6294448186770769240e03185190322063431c8691195e076c6a28903049228cc6e4c0ff01b929461c98a09072a287c1e085311382018c01a8897042e03b4155808314a2180c5f784ea9b87125c0c78191036e00941c98395081e370c4678a09143e00d46e2899f03d607b444b8a3f01da0f3c6e3c50d1661371611487289b87370c115872e9b870e541c98dc3045a1cba6e1c8bf118622c427381eb03da21cc465802f079e143468f4719831e064438c87170049370611588b09b7f06440c78c1d117e009c020804b10e6229c1e785370d22181c6de817103d222ea6dec0851b0e0164452841b118536ee32886669b730ab42514bbb86da056c0d24bb587ea103a54ccbb515320f0c5dd4db78b3e0dbc25385e29b6b10ec34744a38a02074a139c59d0946178a137c273064209ba095c12b032904a61a481289b6716740284dad8b4e36b25e1cbc30bad36c605981949b5f18fc12c430786ca0c1a6d3c3651b5d0c2e1858da69b5f0a141c24dad82ae0b6a6d5c3610bb104a6094819a89a3132c2684da98afa111a327c59f0bc5190e2f8864f0595188e31186429b4f0d141c34da581662fb21c4c2850711368e1fa84089b3b17a424e8d9c9b430d542eb4d9f81aa09aa6cec43d0965366e27d83ae9b33194430f4d97888a046a6cac1c70561364e21e8bf69b230a241774d8f80de00926c6c3690bd60e2217bc36305ee0e1a6c5c3610bae1a0c0d14cc782662efa583c5930bad2a060268cc68c2318443104a67960e2a04031806114cd2a065838a8100be29aa583c05500ae01645834d8989de34fa671c3e319c50bb66a482a105d9361e02980e701012f260368bc89b0b03cc0434d83822630726c0c51903b52fe669f80ed17f104e60e980bb027135fe0378d149afb139401686030c02303433481f3038a334419e821b04b9196e01680ed17f2358a003c085000e021a12ec50f00ae334465a829306ae0974320865a9af7143c68e4d79805e2dd26bbc50307ca1a926bac50f0a7135ce20c840c9ae30f4429d4d578a06355a6b7c4ed054a020431381c49adb13bc68c4d6b894a2f1a6b4c049075533ce1ea8cf29acf13846b2c02b02e22dd26b1c4e51a7d3586281804f0761152e28683c9005a13946a942238a96088a6afc02f010933f63038cfc995713946554d5d89ca14243538d3e9ab730f4659c02900a632ca6acc46707aa) (q (ReplayFast.packedGroup 6 0x6440c78c1d0a7a1a6c271841f083223dc6598cd30c0514f643e8961004e15e41cd80ed0f290e6e0c8818f183a258445f853d0736234229ec191031e307445f802f09c61424656853d0d12230c56186ae873700bc20c88c30736371a34bc4fb0d2d0e6e1cd871c8af3009c4b0887d000a15e401480ed0eee1ec40c583db0fc11dde28680590a96020c30386910a6e333c26e84e1132e2694397c3e508021a5622883a88af322c4272802d0a7a230c2868059186d14f64b0841911a21ddc28480df0a6e32942bc402792c221f400287990a7a231c3978027116200b42bc8ced0c0914f634a879d092e06440c78695183a102c00284fd194e258443e87990a7a1a564b0887d0f321e543d8869512b11ec62988497091e124c670865b1aba015c0298055144626d447b89471a2a0b3e16782188f3b14c424b818f0322307420583f303161f7a29ec695072a063c0c881b5183a0094025853d141a247461080290d161a445f78607000e005c0b486790f3914f61ca80290a7a1a2c3488bef0c0e1ec467b8007002e05a433c894a8a7b32b429e8a348f63063c0c881b5183a0094025892319ee24723cec18f032224ec4a58c1d19ee250a34ac0291ac6196c6ae862d00a60154303800702d219e44a8842711bd15e634a808302d201543c940278e5e0e540c78191036a13f460e8025117e009c02588a70af21a5400b81690f2719e445545798c06181c5f7869109d632b466788d511a2142c287854911b222cc2bc8c0a8e5f063c0c888c30f26143402c8c1d117e00bc397479981e603b446347958052371a3c9c8b11186152e02c854a8eef106c1ed8961065a0c6c191832904e21c743cc87270a5a300462c865708ca0b6c0f482f504861e7413b87928e3b039c07688a48d47125c24784288d43018c360469b883227f234bc40101111a566de8087000e03cc463413d855a04f2346c1b5036e0842342c4fb0b0119e60c7818d08ce057a325c6070d2214e6285853889af063c0c884d71885169627d83e50b0310041d6456585420b043a0454d831e064464345218a42070a002c00512c113ce0788794800b00144bc401780aa05ac04040098132038c054400586360cb41238679000a005c43e8009008608b427944e792da0f044ba445981161e5407889708013009c4398043008200fc45f87771162139c46585bf114e22c418d83290926235415b84590011139e27381f30c5a3034607868b153e231c20c88c30782313200bc01711590e6e079841f118d005e0028679004e0c6c196824701da005c1cd854d0aca159c20f88fe8acf016426f83c90a1a354a2b2c0ed045a009c04c85650ace2814027899d038615b6314860d014d159e07683c317e5159626f83c90a1a356a2a6c027083203b41168a1b0a9a180c319864704fe0924279804d123e107c47b8caf1b0e26d40b581710a4e30044a382cf13cd153626f8497031e123c249819117de30340e18ce1183a27f41e7839c8a4318b430380068737125c20680ed045a01e418d832d048e043c3ca4017845a001433c802706360cb4123818b0652005c0de84e90b7e14841cd805917f20f0c1e38a011472013415b8923054a1f521cdc497081a03b4116807906360cb412387950216109c1cd4521802e13a469f862d0c0e001433c8027083214845fc8cb300b2107c47b4521863616fc2748d3f0c5a181c076822d004e0cb4123839b00b20f0c04085211422013449885c902e227d2290c5c9063606f419482b10b4a170c4fd439b8b8628aa00bc22d06360cb4123818f0322005c1cd8c1d09e7125c2078896873701e410785c5135107de1ce866d0105005e0fb80050a3619e400a801706360cb41238329092607b4279839b0b0113ce0768d7f0a42181420f84270cba2c7c4cc83c708690e6e0fb80050a3619e418d832d048e239c04c839b0ada30021cdc0ed045a009c29085650c0507de0f681f713250026152880a800b13cc33c8027000a00242a6822b09d22ae431486990736226c0218a0c87371534274822b1911002618d832d048e09240048323092e0e6c20785670c96151c342887301e2327c4488695180e1a6c640888c8d0b01044ac464b913601044d04567831608ac3eb4009804e00242b388730086010445f87771162139c13f8ab90aeb30343234567845a09fc3238697181a327c0e1854d8a9a013c02188808a9b222402089968013125c468889b045a010c207808b0f290016196832309e609b41248679004e00143bb854d09d22ae431286290d36192413f832d0646092407980ed118e234460385470ace144c4614005865a0c8c279826d04e2092433c818f0322307400280f301da231c4688685180e151c461851300b2159c1da86770d4100160258191031e30741248027031a001400485750d0a08b413f86470c961a5c3038c9f010224740b4816b02e2250c4f182cf18a91a1645f83c30d0915d60c8818f183a15d4041400984922344506822d03da290c1e7868c800b06440c78c1d000a002404385758c0618145f7864904fe08b445f84e70739002602a80590322063c60e818d02d215d4004815f02ba1a8c167891f02e2279a351c05508ce00262a388ab128608b40044575925a05c40f489f0800b016400285750d0b22fc46183cd0836231a2bac22d04fe191c2b2c60b0151153601387771162) (ReplayFast.packedGroup 6 0x9ac1d9895d049e209201ac005001a022c22c896912c20034045800508b222b4273832d064600d44ac82291b1218a430680090925139e4ac8969092f00ec27785fd1b11124e47188ed083e106c13681f909cd0436002831b065a003408680410a7904360c78191021a123e26284c700490436002800d065a063c18d819109260094269810d040a168a086c191031e124c01284d3000a156c4568191031e124c0128395000a0034045845912c2125c196831b091e0c8c112824303d6160427989fd13621434031810d08b226c420f8d3911e516061ca89bd143614640318581083e34e447f4581872a125c196848f06460432279c395065a0c8c279826d11da1c9c39b83c1136a23dc5118caf0c8a22da279c395083e1dac1e089b511ee143c6a14493800a0cb418d81b509aa168a22cc4fb00860fa42c043b389ce25a2086c26d11da10ca045c00d021a022c1d981f9145d0ece006810d036e1b3c0458a0109c6231c24b840b12c20cb40c7831b032207ac12183b3163e34fc606868b08b200941ca8a1703630f042868cce8117125c006810d036e1b3c2058961065a063c18d818b032222b407881f903d6090c2498395004a022c047879f09e60f2c0d8878889e7267411484f28927124c502899d143600d411484ef15720efc2fecbeb0739124e24b848f09261a5434b8cf719b619cc28685fd1ac6338234bc9fd132e14346978d628d2b0f141e589fc8767231c1148b1e83631a5c45f410d801a2584196831b064606440c686950486043435181b104da037406f83b30db31d9445643b38db21c620d8c10d03620eca351c10d036225841d9895d04a225f21d9c42712d9043618d832d0d2a090c4b88961000a04341d987270af21a8c38e8d630c5a303c61d8cf714a11c7647f824f13791a8e4c6824f11cd0ece196831b0d2a090c00283b30c8f131c26a8558876725c44b0810d01e20c8c196826b03620c6c34a8243001a001424b818f03221b3c20586a30c8e00941d986d90452265c1e5899c8db3022c3c843b3892e123c1d946cf831e06441c9804300491a8e4b88961021a03c40d8800d092e063c0c8840b0c8e1ddc01243b3993210ba086c32d03620c6c34a824312e200344b08005092e063c2478191118622cc4528395085e04340128043081622fc1d98c9919b2232a086c97106460cb4135896111662294075824f021a1b421d9c497081622fc64c83cb119506c60d883b306360cb434a824312e200344b08005092e1b3c35186d90e3a102c39183c5077e2812391c0f10e461dde047808b0f3d1c8e0c781910e46009238ec18f0322010c012871d0e471c8c07880930db91c8e39187658452256238ec31b06520ef41e28d9b133a11442298229148e249c15b82a50e351b66002854906360cb434a824300951b3e1d98497091e22cc45886cf119615e421446cf878a1a7e6838d7a8d3713542af41b189a60c6c1968695048600142628497072606c234bc229132d1a564b88191031e307424b840b036a003402080250c8e25844568191031e06d40208025183a25a407883bf0db2024c3b24647872a25b22d1c2430ab515e62788be48a7b090c260451397ea168c16d41b18816156a006c00d036225d21cdc3e50d2906c62e189888217144c59840cb80b6032a053c2f30565012e2788558804f012c6dc400d800a0cb40c7831b0322009c053800d0216307412186968217106408583cf07921a6a085c88d07822222006c0a7004e25840c781910a7a307400688731102224411480331ac60f14314888d0c1a109c0048874801b0c6c1968191031e009c29e8c1d0486029c1de8961031a0f441e48799118e2adc58f8a17036208a46b18427199a1894316810b11f6119c30386cf0f160264029894b001a361a053c027031e0644053839b183a14f629e83cf07a2280229ec891079622221cdc0a7004e25840c8818d073621cc44d8881112208a46b180f10c52192445b827f10ea092408780dc8737063c0c883cf07a20f243cc8a01118e2adc51a8b1f142e0e4c1148d630c5218b4324860704fe09444dc81b71ab200944a5804d002e248a053c027077a2584002839b0af20f3c1e480a7116222fc461802d09f6100454083a90836229c228871d114a23540298d6f02d205ac3c940a78a7a25f420d80a7132e191c47940a78836169402680a712262374323c2291ac615d445b40a7865a0c8c20d82710316029c11488e704a61f62053c0ed0052191c3058c0d1ac6239c04c80a68c8f03b401486030c8e005c45b827f11be3564393453d892e123c2498ce10a7a288a2bcc39b12c221cc44d88810a7b14242728d2b1ac50e6e0138961065a063c1918191183a0e6c44d88890782223420d887504e2094c0c587d8873706440c78c1d12c20cb419183cf079222fc50689fd01da142420d827111e6026402980cb136207a4467402792c221f40138579073600a4076853d0d3e371c3bb469f8a7a21f44b080270af20e6c0c8818f183a06d41ca8025009603b419683230836301c3ca86010c0e19a430a869107b61ec448280530d3e27142968c590cae116c3ce47b1995a209412988f28f3b241449689510d3e04440b589c5029e0aec60047958052001c659808302d2015433c88de8eef00a40c8818f183a288c4fe8cad0d5f138c66a453d90fa009c2bc839b0052)))) (q (q (ReplayFast.packedGroup 6 0x4741938347070a21522e9c03d0129166e2f583868b13129c2cd87890bc90c9e08e828910a9088614a859f05b1078e033816283c30da41c34153843a09ac5f180c50ac6054c0d141778026058a0b9c0691a25054e3418daa823b0ddc08e41338b3e1e7a08ec30302e60d5408e833b0fce062c4c981330d7a17fc1be877f0f02054c49341338506071c10e83470b1204cc0f141738606037c4c988ed023a08743f3818b068e071c141824517ba02ec05b81e109e2155c2e884d309aa15241938bd706e621c208ec3030fce0d1c0e3811d052a0abc099886a823b264c08e85d50bde1f3c49381c7125a089414d8b9302e619d45cf8a8b041607c45d78b9b09ca143c69581c082e72e4c1de854302e608545d78bf509ca2eac69981c082e70ef45cf820b03e22ebc5cd84e50a1e1a9c0e0411d8fce0d1c4c988ed038e05dc14a82f111620abc08e8133125a0cec2e986bb0d7a01ec2ff88dd06fe1edc4178823069a01fc2cf822102e5174e2c185d30a9e217c05d882482ef264c4938303103e24b419d83790cce01ec4c988ed0f9e05dc33ac07f10b905de3e781c7102a0ad408e817683c7090c05d885e82a70a540a986750b9e078a355c4ab06ea1aaa0f1c2950cea0dac2e881e28f33128443a412d8b1604b415a46c791aa1b1a193c31f064e1e622ebc5d712c31a0c0d0429783760a5a2c4c34705062582110c14105b507462e882210665054e1a381d10b120ac20a8c15302a125860e38960858b207c19d837f0cc6186c41688491002206c0cf821b058a252a4c9cbd50fcd263e40080c91059263605d819a92fb167c46f42c5858a196206cc0d9188d258615782b50f3a160c2a785d29287250c1bc495d81920d740d1495189560ff24a5c3510716086c6d78662928f048c097802492871b140cf493b8d8a0dfa498c14d15e91fc61a883530fe11aae355806f1a0124b613d882c902b162c43547cb8f9605343d645758aea13aa3d9c81505d21eca493c84905d21f3a491c77f0f02136a14bc2970049247e0918024923b0d4c1a787f2901309ec13e8808903f0d4440f491383322efc0228c308bef17dc5528b4301ca2afa40fc34f103d241606481a2871b124c1c648ff8d8a0de247dc049076123de00f816291e7129c2f048ed88fe21aa474c0bb0fcd239e13e881a91bf12ac1ba85e691bb09ec1c548d98b3e014246ac5ff06f9234621b8cc48b4303145e345998692331a0f1c4db0b32078c16c45998b32168426d48cf894210ba09cc04502711c661e287188a7b015c29e48cb8a1e31b2290c0330a41231e1e28d4a918713bc69a48bf8a1a351245dc3cb19b115761e08cbc802300442ae40a78b16029a3efc3f50fbd14e627085388e4713b439143b580b20ed2459c36f1b59005e0158016800f00a400348b1868e3652455c0331a8d08fe024823e914f016c63c48a582da314244dc35b160d201e24d88068b37129c2cd4191808e064244bc0631b0119e603a867889d700e42754891809a33ca446c0751ab122261b3860e9103062c5f04197868a065a0d6c4a90359090627e82408e6f13fc39b487580ee3162439c04f189120960cd8ce5176920465df819901360492098c1310335029e14a8133014d175e1b085d6901f077c622480b893a0dbc2f1480787ea10e42174805867209f41bc47e18c361afc0d082c30bad06b61b880db03591f7e673840a8f330a5c3cc47d9816604aa3ebc14703411f5625487b181a62f1a3cfc4ab06ea178a0aac15506da0b5a3cec327062e071c122479984da09c404d8d8e8b3715bc2cd85e08f2b0fd421c840c8f2701bc6174791809a113c6cd47898ad2136a343c59b0d0d0af615e82588483011c12081d28eef00b42728b748ecb015c668475b97de35b239bc04d1a19110667184a107c613d45658cf1088210c2397c3f518651c9e033811302f2058a392c8ad01c2238a391c2a503891c7627d872e8e33018c6a546d989ca313236ac1fb05651b2e65f81da8d670afc0ee46a38802155a0b3c06d02cd001603280048ce713bc339469799ba02520c8c18b0322090405e463b80c618ea339c03b0ce51a5603186b28d0b00ec2778ab88ce70e745f58ab88c77146431d464589de34f230ac5c9041d053e3128615029d189e07380828bfb03cc2a545fb89c60e722d1c3d30d09161e1e985818802304211ec04d047915d62fd85868a9b097c219400581ee03f4002448f831e064424744578992156209ec4570279048627682a5024114f6127816f057e361c60181d689e7189c329439b89fe0e6a1dac3c30769139e0b7808689af015c04144938d8a0df21d9c3d109ca355211ec18f031608f2196cd63039315d413f410d994a31b2047c3c71a49022e1288c9d18d100d62708c38801b00144b088ad01c603b4471806510f900160028961001a022c22c810d077a0fc41ee808f006a07ac456896912ea25b44ae80e309c61a84471841f12f9023e006810d0126023c4b0832d031e0c6c0c881c9004a06d412186d90d990726006810d0126062c365410d800a0034045845906360cb42498243039215340e581b509ae04342a984db072a08141d9876a89270014006808b08b225840c78323032200d40da84fd008207ac10281d3004a0e542498bc507661d6c13e872489270e5422c818f0322124c1d986d489270cb419180ff11c6) (ReplayFast.packedGroup 6 0x4cc59582c915e904ce1ac8802825f0a44479809f811a0474148858f0b3a027a093c7e705220d141b48386822f0b143e5409f8f9e20ec424880110da0a4c17382b8811b0a441ba84ab027e325c3f3809f0a3a11ac3cf818b0b9a02343b9851b0ad6099c1a58bc117be0ccc14c8117025e1e7406c84c50aad023614885cd0fce12ac235809f0f02325c0998d7f06ea04fc0c58127011a04a41a481cd01362f7c0a8408d824e0c3404f8291026612ac2358c971afe0dd409f80df011a15040e887d105221f9c3cf8597013e14743c083750ebe16220e8c09f173d049e148837504e617343f384ab08d6027c28e8781192e04cc6bf813f0bfe1e7c0c581630046045c089823506960744199819b0d0e08dc2a082110606049a11ac1330fce027c28e82910bca0d2419a8375095604fc0a0879f0b1e0dca099c1330521049e0a0858f0afd02de26487ce813f027c148837509561f9c0c585cd01be0b4c1328c97027e0d2c11a8bdf0f02036405b812703350b4e148837509561f9c2e682d30bfe04fc11a8375026609cc0b142358696062c08b8113046a066a327c58f0f9e212443681490aff21240bdc855067605ea169c09f0522037c132429985a60a62264c64f124e20d21b9c84902f7215441d834f06e5027e14887e7068a132417f879f068a13241ba84ab027e0b442ff8c9708d6062c2e682990666027c11a819b04e605ea1acc01f00360372170c1bb004600740af82e0811b0c3410b8487011a2aaa132c265051d0a6608b8298860336dc14841cd86020734046820e853315fc14c42b986b20ae236ac1270da919061a5898c82630d2c05b813086bf0d9c693431186be2412148c311052204743e882910622047441d8849066e0c9c33186bf0c811b5605c819486230bec1488b5b06ee04741c483108c831b5431ec47310d5092e12582ca8c4314a456345f984360cf42f8451d868a34221b2c2fb101d0a463f387e1052221520e3c36b03be0d8440781c705b108ce31e85f1053a08ca1a0cbe50a9217e2148c3091b220d0212cc61d0c4217c43208291104a09621a0c8010fce0d141b2882d0a3a206c10d8341023a20ec482861d0be20a4c17b88488fc321541a28367070f0c241c347d190920b9441d437385ca0dca2cdc7730b351ece010801d01b90e361728378859b0b9c166428386c20e320a9c28303be0dac0a947ad9926083a3b9c92d10a90e26240886a86230e2441d425b86220a4412d45f9897e15ca1adc14906b515c62b8866287230e442fc46d590e2226c436459b861a2cf21c4c59b10a909962358265192d0d961b283888d63147c26d45f980c617e444b464f85ce0bac41f45e5831a17341ba84ab192e11ac139813f0bfe058c08b8333013f099c04f459b85d61f3a12dc2d903aa096a1adc35b0b261ac444d45718c36048a1b9c6611b760de2193c34f06f90ae60a682cd1b32068215bc3b90a5d088636a82b682ef068c0bb80c0835b003c09b41a38032003c060412386c2068a08ec123035604741788123023a2364438811d02460dac0ef8327100104761818849035a264c08e81231002215449380511b660ae4498886c835b048c08e83730686166a08ec993035a04743f987f50f5a0ba42f78b5a823b06b44c985ef16b6212408e82210a3615c442b82e90fa115c61ac83410fc2198c40f8854835b048c1a18da681b712ac06d81ad07ea15c402885d7885e179421b8c848a37239c42a42c5829205143fd42bd89fa1562111c15b02b20092091c3030245027e04f822284431ecc40b41e186720dfa091c1230b9a1f9c1a4818b03c212ac1ba8bdf0bfe146c15e886483c3078408e882d0bae048c40d898f10aa252c11082c4857b16641a4818b17aa220400882bc83c3048c2f581e0857b247c691412390ca1f9c0f082bd0bde0d9c1a484a9178e035c2ff88811a46048c40a8781004a06d40dd82b08c231dc43b980248a37062c36b42c7812a085215ec1e1023a17bc40d882d058e0d8c43882c70436147413c82bd10010b1e424851d10e20d0410d8279100203244828d8b0c3a18842f88641058e096215ec0c90a35078608e81e1057a1844410899301be0a3c59e84a7124e0dbc327482183c22152404c36d05b119d603a81628c2304740f082bd01be19d215ec809105e20820f0c7e7069207843f3834909922004308811d0fce0d2440d882d070e132428e8363120a032410d827902d2037c1a08849028a0af45608af500da30d45ff819a8c23264c3e740f58c2203d2417c27b04f2205a110c36f03aa0882412c1d505b1208e27e8be4903f0d541bf480380da0572341c5eb026519d614785ef1699188e1b38bc68baf09e440d451b864e24140ea851a857b187431085f10c820af228ec35d06be200a28dc62304b113e628d851c89930d9c1c343478a4e15ca193c361052a0b6434181c78b1e05042eb411d86060c9c0e38365023a0c7c458858b10a10c8633a861e838f047442a82ff064e0d8c190831f068e0a2440f81c717ba22c412284f905de16e410c8069180213244748556903f0a24193831f038e22c462d82108f6f0b04594478986c225846d546bd96760b045ad46bb87822a520a9c36102a51a0e14a82d68ceb01ec0ba432786060c9a2ffc13f00da2f1a097c347025e02dc0cd45e781b206922f2c3f50865147628e85e6864f)) (q (ReplayFast.packedGroup 6 0xb0c22e82a310610ade16082b712aa24344a484e1054615dc3548c7c856f323431b865f056e11742c2ca27114a248215bc2c1189e20c42ca85851265046e23581d7012608040f5811b056d18c62818890856f25cc4b389871272257c1e5850b191a25ac3348c650d1232e44c1411b80d60e5423581d701260ef40fe81eb00820cbc24a832b092206d415b8c950236009420d80a11aee261c318896b0a16115633484e319950ade0358419072a0cac192820108d6024c1de81fd040a01041978495063a12440da809101fe04141c280a1004a046c22a831d03fa0c94100838503d608142e885cf0b9a06d415b843d09b617bc28085ca88ab173421e84890bde11542e5446b81260ef410081eb00820c9419580670c8a321416c818108ce2aac3918ccd02c21b44235464583fa07ac100809303ae0ef4020869b0e4e355c555846908a61912393c96b078225ba34dc3bd00820c94195869b05b21c9c0c08aab02c21914368875f078a0f2c4ff475f94320f0450146d1891a0c9407f8bc68c8b193c1de8041065e0c741958503075a319415981d3016a091c2a784590da20f1451e826d0c8a1d7c4dd892514760b042bb8cb505461aa2368c31d06560acc19282d913d226dc5148921144e0b0415188328d9b16c4516469b8b62262a136c4df09c2178c51d845914a5075e1028976812708040fe81eb040a0c9419586cd0cd2024c4f689bf13b2075c4a7869b143a0b7c1f08a4b05b209b4214469b8126081436681eb1a0a26fa0ebc05f0cf60afc6348a1d03ae1a6c52240938d9a2b0c334820103fa07ac36880930f1a32bc287878b128223843c78957058231f40ec894904a2109c4a9478f85be309c4a4478b8a1e34ec63189f905be309c4f4409383d614ec3458bef0126141c287878b0c9d024e0f581fd04021b3436886690b9e1734049878d195e32d415d878f0f2e1e76294846f0b511e5e561866918d232d415d85cf0b9a1e5c2d48523184e28923cbc45b076e25ba3c7c6cd0cd231a4100878f11e227cc2138d0513d11e3e366866918d22b0c5b2890b14ae109c6138a288f1b07ac4af478b86560c940f5820105be0b641ca85d10b9e06d436584db136614044e484eb122e119c393409381260b7c0f5878a812707ac049878b92de018c4af477393d2018c4d7475f9376018c50c409383d60804049895f12ce0b044c3409386560c940f5820105b207f436686d10cd20cbc3af826b01261dcc6578251120e14943658be911e91dce4758253138e14943658be91365024e0ec881d11d60f7404989bb01d61e5a3afc1eb04020cac19282d90e451b463348325065626b44e78c8d127e1b4416c89e105822d9463e805b13aa23bc391c3e108ce06045e946d195860b7c61389d48d9b1a24102853b12ed1b2e2e885cf036a0e4c28184da8d37093c213890084db26fc160832f064a14941368a4504a20f8440e465998da33e4529464f8a1a143c4db464593de11644f5463192be258c65788e48bcb287450383c31129178e27184e11425166e1158ab88b2f016c127857e8b130a8c2ba457f8a1e1b2a2b5c353066e0a4c1bc81170cc5127e24f8367027d047e0b681110072047a004c8a70012183431a455d805232a22a0c02d0105147602a80848a371464612442d86aa2f0c16541ad803606b21adc29306b50d661ac842c8023062c00840a78692029a265c0370e4512de031863088f3142425b442988ce10a2182c48708f20eea096c3050259132622882b2898b0d4c3eb446b891a1254217442980ea0eea208c019001e02f21c3c52d09b50dce43a8d5704290d6646783ba846b101c11a4335897e0eea18fc31f062a0ac2180c115026d09160da824485df123424a842882eb01fc0ba42d39aae08e4208424583720912165c33b103d0b1602c855c857313d41d7429786920a5c15982b1036a251a14cc33b0e510a460da8cb684ab06d412a427384e61b4413b86cc84e709f413d871684cf131c34d426586a60dfa12ac1b7041d08de58d823116a508d627d88fa81cb2b045a880e5154d073602f86b282cf059c0e641d18776132c22341cd8fd61fbc13c878e82f702cc0cc416782ce1fa413d878a82cf09dc13e878c8287006447b411786ba045a099c36d0fa904be0698c96816f0c2405b412789520d9c3d840b7816e0bba08bc61b0c9a19640cf8255059502de14687a7011b023413a87e7052205943b983451a15027e5f58644811b0a440b2809f011a263c55f8291011a027c3f380b7131e045c1808849024e129c2f08d7f16961edc2cd412781be2d2c55f84a7026617845798d7f05922ca208bc08d0522027c4c780df0b3e16744248117061a2afc59e8793025e2ca415f8af2822f058408b8af2816f0d146c6409f852205940a18291024e023425380b70bc2178c1a6809f061a0474180884910aa20043e8833b16b20de456086631afe186c59582c9033d050e046898e825f0d640b340b785221674180808d109221b405b814d100102de09383011092163c08e817a813f049c180808d052204bc04f81ef03f6082410380df051e047411288490f9e263c05b8143084e04cc0e68145100107365778afb14ca2c045788af70a16139403f8c3882872b3c55e8abb1592296c28b802d09ca01fc0a140b78b3a193a04fc08d013e037c08e80b710922d644c78ac11afe) (q (ReplayFast.packedGroup 6 0x7fc110887304720af416f838f02d205c401a808f11510e3e1e48c7685bf00a401588a8857b29546b3892e806b0f2401a8a3b12660f940b887c683ff0f2436585070a06013c089817d08a60ec46ab83e503fe28dc51d869509c223f403684b683ff0f24682868919f2295404788cb11ae101c52941b3810204f41e480590d96141c4b381b303fe00d452c41ff8a06173c228858d055a24d40e9c02b02e2317c29d41b38792323a09ec081008214c410b8967110a018c09e84511aae0ef42d68bd1114104f603186cb00820c74195889f09c204f46ab845310f208841518873051206cc4508b650aee1aa20d9c2750b9a163c41b842d107904f603183bd07ca1ad444988a10e32148c44e4093809e04f2040c6cb0a0e140c1c980410a62085c4b385d1092a0cc424683250b9a0cac0da8081110a223c0d986210a4a0b64450889d0582046c42587571132137c2a38ca30d1612f42c883b9108d02060208531042e024c040811b144102060498967008214c410b848d0a0606d41c985d1092a0cc4310831d065618c41ea8d5708a20884439823b138602045c14093808214c410b8503009e0e4c2e8849506620c7424685cd065606d42a780930c4218c41ea8d57075a11441108873051208e43ca85ef0b95024e26f89670d96141c4db80930d9a28a2049c69318550206495868114a5011e01480ef0105001e2e885cd0ae6092431d40038082173c19285cd06560b5c04981ff0006221c4d789ed1282143c02389f90102074c4f28ccf057a001c4f442bd8a1e015c34486910cd22b0c3038c7d076e05240eb41d38082221c0ff89ed0102015c2e88495066212340da83930a0618844f48cc30082221c0ff89ed0102074c2d689f683a7143c67c4081879e0f244f289e90a521b2a023c0410006221c4d780571282024c0ff89ed063a0cac63186390cd2181c344804701020ef41e783c913ca27a431888730992355a040c53913ee009c48d802b1a9d011e04981ff000627b44d7894118c619a4344850f0476328c4f74003812607fc02085d10b9e06d4001858f057a0b7c4df894f00ae30ac0b786330c72181c2388a07071e00bc04280810bca0f341ca8a310d5a0a6c02381d3039611ac26d41d38a2e06cc25181d31492137427e8577148212f42a384191489011e02388cd01c2106c480447183fe26fc61586390c0e05bc2c786cb08d621cc14d86ac88d707fc4df805704722334014808101c203bc4808a310836107c29742df8126000c15e832b064a0b5c08d846b127a270c161816f09be0b7c3e183bd079e26cc2408d5688d7142c15e8c2b0cd21a24651811b12f50b7e16f80570d690b7e49e82c302de210424387c28237174408d42bd83fe010444a888510f6318c334868900be143c0208bd10a6a0ef427184e11116227c136c4511aad046e11d82bc8007024c0ff832b064a0b5c02085cf0b9a000c08d80071141046e2e785cd0236272c003c529000d046e02b811b0a0e14a45258957191a05bc31c86690c0e1a240eb8a1505be0ef46ab845308a216520ebc3cf1abd046e02b83950ba2173c2e681b50d96136c26e811b03ae001c359895683af173c2e681d68237173c2e6811b03af001c525411b8b9e17341e78a15000f11942d44003812607fc195832505ae01042e785cd000e1b2c00181d7023617942d4864f08b609b41e483cf13fd09b6020846b111d000e5338471000622544428cfb1115000e238800304d911c62e785cd129e255c4a489450c9e16a422d83b718d606c2001c2bf02de000c33d8c8d1439000e2e785cd0c6e18e430b86070006021422d802f0b522852136c9bf127a26dc4d9816f09c635e2003c04114ce024c0ff850704da26fc442893d136e272c1e48523138e001c303869119f216b44e4400782de0f240038085116a00bc01582391366245c01389c909c2231c6bb89ba84db141c0208a67012607fc1368523149622844ab8a29079232340b786390cd2181c34482df800e021467c88db0056296411c8027126909b60208a67012607fc195832505ae14bc13682bf10f6253c4a483c919860b7a235c3bd0082225443d83c1189e222c43c845588a6355a136c6cd0a0e32d4334868903fe010413682df90f6253c4a983c9184109b613683bd18e909b642085b1149a0f2445140938082085c29f81b506560c9416b8041042e13dc2da85d10b9e123424886cb09b60e5423885bf0b86150c049811b03ae28b413683c3128a2794509845d0ce109b6443887b058211743a841d7914228a41e18a14823722144db83c31365024e2468491072a11c4195832505ae17343a787670eda164c4fc89cb057e255a020c1eb03fa080404981d708d601041de82df02361b2c6ab8c6508a609b44f489b70b0a2522136c2df023631941e2826d0a46193c2d885350d1219a422a89cf135e27cc3b98c6888ab2734031867b127e31a44a9411b8c9e046c1e089451366279464686690d1216b4159c5e30a69046e3278454808311ac0eb8093077a08040f5811b0c9e0104159845593d226dc4a489ff08aa3232320c4b1056f0e142f742b3878225aa020c48d092211c4020831d0656140c6ab83ad18ca114c15981d30c820adc4fc89cb12ae165649a88a514b10ade18e832b05660c9416b82b7135e25044f482c908ba1f6a15bc64f056e24f44db89171392) (ReplayFast.packedGroup 6 0xe541c7838705be25b41df82bc870f0e544b783c1070e25da16fc2b305be0af21c7c39312d62d8c4b482b2870f0e541c385c316e10e1e1c383c30b8629fc2da85bf0b922e3c5c68b5b040a07e45938b3b0d7a00ec63e8bcb1a910e1e1c985c316c50b7e1ca839316c60efc5b842d5879e1aea15ec09f12e225cc5bc82b3895e1b5a155c5cd093a1b5a04fc4b1131212c4256898b0dad00e601c84ef013e0e82110c05301d20f4404141ff8cd22b0c67a8cb483db13a42cd41dd8a1e03cc11041cf80ae15fa0e5c2510ec906ce27184eb0aea2fbc25d853280bb0174658411b80b232c2040c059005605c4042406d92de0f2443f4041891a125421940358d2632ba001c32f064a0cac020800303da079c0f48035077a0af429688750d96020408d8895079a01b4518411b877a21d4296832f064a0cac1e783cb00da224a040c3bd10ea14b419783250656222c50383d1140601b660384290a2500d615e811b010201b401a800303d2079c0f681b50a5a0ab427e81cb039e06cc0ff8977055607744f542ab8a761a44303893903af01540b781d683ff037c24a81ff01da039c32b8409119230c447e41ff8cae275a0d9c1b500060ab40e7850100ee14b408d806d006a07a40f681b3055607fc15981dd83ba32b420c89f2856714ec348860709ce24e2155ca3113d6253467e84e68367195c5188a3b05aa249429d8be709d504f667e8086823725ac040c11b000606d4155406d806a046c00181e903ce07b40da806d0a020ab44f48a1d13aa03cc09e89ff010214ea09ec1b5000601b428082ad023607b450e81b300690206348860709ce021c4a4816902e22484228862e80db00d400181e903ce07b40da806d027a0af429682ad0d9613740e7808105be14dc345869117de181c15989e513a2251407984e685bf2764503894f01e600bc02a81f6810301dc16a8203010227b44f28cd71235020616f80f3086a19fc33e86090d22021c636808085bf27444f089df123215dc2c442d5872a044c012848d064a119c0be8c4101ae2f1a15ec11b12dd0ace0178a9e827b046c00181b5027a0aae28182ad12dd04f6155806d006a0acc27e8a0b0cb21a2c5f7813c85670aac03680350236000c0da82ad144e27fc67c802f0df50ab62e885cf072a0e1a155c11b000607b42e885cf036a287452083950a5a13f426d406d800607b40f381e9023600d428386cb0556279450389d113fe142c0798a150a761a4430384e7128a11bc03642ab896a00bc1ce866f17de1974345853b13b2091e07984348237010408d887e840711a4036411b823607fe00181ed12ed077601786ae83a72fbc2fd406d8b9e173429582d50b51000e4af8003006b010443f4003806a01b400183c900ae319a001c06d0cd21a2431c8607006a143c00181fb0b82074c29a805709be13840ee89df144e294c1e8855d07aa2f6446b41d38006170403686690d1200d428782b280db015c01a800303f601b41e883cf07920c0c0ff89d103a6275a0ffccaf18d207fc0e989ff0832283a0e9c1d310e507fe51b8a19084e23f20e9c04f065e0c740e941dd89be13845298a3b0b0e289a036c03503ba01b435c41dd805e0772036c057000607ec01a806d12c61a246348caf141e23d42138d0513fd0776271839d17ce35d2036c00303f6258c02b80350a1e000c1018c6903ba07fc51b80f300da0aac1548a55125e138401582218a6e329426b406d80ae31a465789070a060e4c2878cb50ba21254198848d036a091c52b8621144a33f42ae808711a6090452788cb0d122b0c28d814912a601b4110424780ae31a465789070d96163c631852f12a601c411088d319fa1572110c0570482026c5278c1d1196044c348892f0c0e00ac04141ff806a14ec01a805703ba330c36585230a4a32bc47c8a291432318c079894919fa01b402b855d01062314015809b1b0624820eec05718d200d465786cb03ba1a2434886070aba07fc2928221083e23e2110c03500ae330c0ee41ff8a06234c6a88d051449077602b8c690d96013c01a80030406232c0ee85230b4a293a0eec8cb00ae31a465786cb0a0617440ff852503ba1a8c5c141ff8d9614bc2c38a4e83bb14e4365804f0a5e306420f84511211074e6bb85a5048d00d6001820312ed000e01a800312ed02060b88928806b14fc0da84f7006a074c4b385d10b9e0c9419586cb09b602044db85b505b228a41608758810302041e185430ed5020604085b51429020604089b283a7000c4b38041036a225427b853f0ba2173c26d81d30b6a22820e9c88501030c94195858f05820b643ac40358ba2173c1ca86b08007259c0018041006a0204442888b0a1e138c69b888f03a6000402d88770a6a1a2c5f78041153e106c44941d3808234dc447850f0b9e17340e986890cd22d9465a88a105761e720e9c4e30a1e14d2040c08102370f2429d83c900b2330a040c035008214c410b8967000606d40e989b300ae143c0408c2b0cd21a24651811b141502064ff85cf0b9a2854040846f0a52321426e85a9077a0aec0ee41d3879e06ce67f813d879e138c1cf40818ba21254198848d142a27fc1ca8620806b020409e83c900b2140c4b385cf006a06cc4e484510b1a0ab40e9891683671b2c28385f319f100d609e80810d960104298821712ce000c0d985230b5a1b2c283831d0656))))) (q (q (q (ReplayFast.packedGroup 6 0x31f43198c0d1a922e042df8290883b06e420e81bb036a148c28d8332845b08b45908229168d08b6118822d1631148e4ac823112f1146e05188d10a35147600a802316d5146e37c86e706920d143a282eb0eb9107626a84c7036a256c2ac823112f50fc605180df036e005400e81b506c60db41b587b3051e083c34685f707e202520abc28f157d04a637f8129014604ac0c582e3036e06ec0b480a5004613640da82bb05da256c3b78517033229c418a80e101de0b5c55d8b1f02ae111c1fa841c8a2f06dc0dd8195033205e418a82d68253028c09484c709b204ac2c684d5036a2c8c11885591701142e1b1834517bd0b3614982cc817f02fc5368b1102e22b5205fc0bf14c205bc57340bf82da05ac54340198032003c05f449389260682282c35304f624ec4ae450186e2183a24ec84908f621121cec49d07390dee13b837a89fb126c21c84b2893f0d140cc849f177d13de2548bc70bfe0a8a275c01f00360a5a0f1c1e300262aaa24fc49f008a222226dc3f50bad13362b78569040513261e684ea897b0b0c15f8b9689772c2c1608b04892b0a7c27b41f7805e0f3402b81f6808b026c0228006891b2f1c18a819888cb019407b8c948857167c405440b80a6189a1a3c16b0a350cc66578c031b0d0cbe2a4852504050cae5bb8acf01d229f2179c43903160fd424d848308ea121401f840b0932183c2b08cdf02320db433a412386c2186c35f81230bb203142b1880681f703ec61842ef878e3612003c00717910a5e00382968447001c1114151800e054215bc0070bcd036600380d88547001c4084271800e1a1a092c0070249087e003821e8407001c26d4025800e00920efc50f00ae139401681df196a080c04282e71a5235d2101c4e51879077e287818989ca32fa09ec0571afa137208dc04300d60f641dd8acb0e5e0eb203bc0e916610186089817d08ce19d403a8c4106da223403082f3183d01b6079813c80c3114c0be8d0e8083114c60d403f931616c425d803f13160cac19282d900060c742dd82b112be256c4b389870a020b04419403f8a1614c425d80030236086408d806d03be262c25d850b00ee14c4198832500d200fc0c080910312080c0d48040807f01a408d806d03be262c25d850b00ee14c401f818900c2080e264896280c3000c251896f12b625fc4b9893909ca0184463418983be17442e68346807f17442e6834700d201dc0db8003031209c401f88b91322275401984e5189a1a2c60681c50b7613f201fc189040614ec34584bd181a09c418e8d5d117a194c454803f0eb623040cc8c7a84e300f46a04203800628944d189f309ca31343458c0d1ac6194c469892f007a145a0c4c97f0a7625bc3448ac318fe239208dc1f1097609c4036898b0a1601dc2dd82a30312080c08d418980060cac18e82af031224e43de887f02d6244208dc003023627a44cd8a27145224842898538823713340018c4d0d161a246068ac30236220c443865310f109c64c584bb00060c7419581f104e20ab62dd82b084e3262c25d850b03be09c42dd8077000625bc4ad896b0a02230a138c077064a0cac0268453075e12fc1388c1b0036044c60085b105b509c6001816912de256c3bb887e80db262c25d850b00ee09c40f8806c84e3262c25d850b00ee0ab42588270855b0c7425d8325070a262c2e685ee84e325bc1e2897283bf262c25d850b00ee125424681df04c215320efc98b0976077c138898b0976142c03b82ee84e30c7419285cd0c81077e28584bb03be262c03b8d7f0976262c24a831d091a0c942e68641085501de18e83250b9a0cac29688750852119416d8bf500ee098423a82b68367010c1d540778a6216ec195887508ca0c94296842905b62fd403b81b7055a141427d853100060cbc19285cd08ea147410c8c0704e2035464a82a3122225cc4c1896b079606ca282c003065e0c942e68505060a11d428e821904e2010c06a80948a3b0a142f7451b805a147228bc00706620c9404d80f7179206a2289cc130ca5140628089668a1725dc2e1898a8a0f0ba414145018542260a27ec003139e264415089de8547000c27e8995134e0a8c48a44fd965a0a84152891a89ef05b43dd87ab029a1efa275c8ab0cda011a26ec0570a810a7614e84d38bf21992266c00309ca13844d344c98006256c4bf89771aba22ba25ec00312b512ee2e3898a896b2fbc68c44a3820a174a248c0e30659102e003849b01ae102c192831d027e22045e48bbe8817001c21c83f50316126c24c840b01720364206c11517b60c545df440b8316103420587910329121e1758392890323743628310865b08a419640ab800e02c4055447195ea29cc0b58ad888df004c6294007800e1e021bec33705d60df2235c4a5013d11a603c8218886b12742f0443396722e1c12b8ace87732aa458e823116d10ede1e283d115190e7e47f84c4813f034404f439d8bd212ca1cccd7516e60762183c345060d0e5e1a28384872b034464b4393898a1b14394430b86d20c2a1c7c3c9151d0c2e2f5830a85bf0d9c6b542bd844a1562159c50d0a690aae2848ca284d331d45ac409f86e22f1a003c2bd05be027c1c78007072a25bc1594007857a0aac26984cd072a0e5c1cc849b09320bbc215857304d2001c4af438f857a0b7c1cb839913160e1e24d849885bf062c24186f6857b) (ReplayFast.packedGroup 6 0x6040ce4039802a0084025803901ba02f4181805101a20294377827d0d9101460da8b27169a031c55a4039809606dc00a8023036a008406f80a3026a01445938b3b169a2b8c3778037045208ac55a8b85018610142038b7916c613bc0fb8039074229fc5ad866b041a03dc3348b7f195e2b42028c0a301a202942e1868d05f60142070c5c70b861a32052c0a5169103462dc85bd0d1902960258023002a04d456b81b516320a94379405182ce0294094819301a20142051c04b036e0c0c051868d062a038459e8b4d0b5e307c3aa82e90dd50386051831502ce06dc0dc8d9f0325012e0b38015003a06d4010804b06060d2434680dd052e05ec2dc85ab04ce2d340c980e116b62c9c5c2822b037d012e0db8015003a008c0da826b0096037411b8b4d16522d2458c85b30b8a13b45a58213168a02541de85390d161a2425a8669167e318c4818af3096e2d02025c129036a1ba4395874705d6045c17d8b3d163608ac025411782521d1c37482eb0e56045c3a980510526034439e822d09a60c9a025c4d50d1a012c5a9422d869e0d4411680d10e6509ae0b385c10d1a16e42d58b4d16b6064c07080a4846f059c072422d86a60d3c38440d1836e06e41b880d0822f0cdc19c871a80a31d1c3a986e9123a1c4419b837d0526121c0a282830cc61df43c1859d022e014439e419d973e06dc0da8b0d17322e44572805f057e0a7c01b861905da2e942d58ba281cb1d8407286dc814b02940ce41bf8e421b7c174871e833b1d043a682eb0dc5064e39f872d04ee1d820b3c1bb036a059c18a819d05fe0ac462d8192835f06bc0df84bb161106fe16484bd172906be5ce84bd1615067609484d5099e131c26c892283270bf4346416786120e141a286fe81a3034413541578796347a094c485002a008c094847b0276055c6d8876e82af11ec09586da82ab06dc00e80230376057c4048162825704ac06f8485036e005400e81b50b8e120c2e182c6829716f42dc82908257037c094849b08ea062c24280150046136423d84b302762dac2238bbf063a0d2c03e8498825311ec37e40f589aa131c5e0834b0aae0912006c1b7036a00345a68b3d16522c642dc85af169215945a540e584fa1cb2070c1b703763302048c09104a903760db8015003a06d43d6868c818f08a437740a5814a0b9c17286e4814b1b8417487428147005401181bb036a0ac4157858b026d003606f84d5098e06dc00a801d037606d401082bb001a0bec0518583014a037416b80c705620a5c15a8343017a05e45508aa3012a13b41de8559155e1cb41158aa504160a3c55682490a1e0e62063c0c70e91037606380a500f2028c2c182fb001a06d41b1836f06da0dac18f87430e961c1c06e87310e3609f407a8310818f037c0da800d05f6028c07080a5018e008400a80c1086e135426383ed0ab2368a070caa105422a9a063c0a501be005455582fb036e06ec05280df002a007404a81550146133c0d781b505ae31141b187b301c2039406480c70e2e1cd4648827d07761cec09482a1037e2cac57a8b4f02960e42094c1b5025103960da82fb0146037c0db81bb188a0b5c1b1834d0e061c2c382816701ca0a84094c28f1631039658d829d1009038656082a11575029617d80df036a06dc107821503760384147836b014903860db81bb06c602962da82d881470bec06f81b7036a02941b1836b01c2039417d80a301be06dc00a85ad15560b72072c0df014a0d8c1b582fb0a860a3c34640e1851e083a052c0a3036e0bec0dd85ad05b1028e17d800d01be00540dc801d037606d40108ab113022d5c4c18b23017a028c14b80e116920294199819315be0a7c38d827d0e8502960db8b3706da0dac3d980a515990386010801505f6007406f800d156202f414b898301462d5c14781b51646260c4c081b903760dac199819315be0a7c3a440dd8e0e032439840a584e6093c39a40a38316142a006c129014a028c01184d9037603942e6800d01ba1ce437884a707ea0ee424c812b05f222cc22340dd81ca028c0528129001a1cb406f827901ba325c07082f505f2055c06486ed0e1a129c1dc415781be055a070cc9706de028c0db801d004606ec16c82d71582169c07080c902be29cc28b86ec81bb135426381b5046e0dbc00e802101ba31c426381b505ea0b4446f828f17ca08b2006c0df031a1ecc00640e58252037c170819d0f6602940518015003a0bec56080e501c2032453986f106ca145c04a4365886e1ce2006c00d12ca1c94103887c85c3028c170831506da066437642e182521cb405280a309aa131c0da82e1031a12a41fe836505ea08de2ac823686cb028c1b286f507721d721b2c72d014a028c13e83f107720d9438043f1836a099c17d823686cb06dc0dd82fb06ca0b621dcc3f509aa131c0ca851d03320c742278559081d0b860db87050dda1c3438a827903162fb40cc870b063a1c3c095872f05c20d962c7842c82531cb405280a3003a008c0dd88d903560ee409486ed0e1a062c0cc831d0e1e04ac397815f06c90ee60da82850c8e08b2094c1290ec606ec17d81c682530ce413e835306f2198c30d8353037606840a08364814b1cb417181b703760aec09483f105b20b5c32381b5014a028c06f8015003a107404a8c850772146c1188a710dd601fc3b4451b85c606dc0da8b211666)) (q (ReplayFast.packedGroup 6 0xcb4559408b807a2d840318a7d00122dbc4c389850882010c1ec806b04ea06f40ea8696806b018c53e898700122dbc4c2803d16c211045be803516ee0f641278caf092203ac31a8ab30c922f6413f822b170500d60318a7d130e00245b78985007a2d842208b7d0a1e13940608035159d00f601e80cb16ed00f60458acf00122dbc090808b159e018c53e800916de14540bf8497156600f407b8d2116fa0f8c078417f81162b3c0048b6f00c629f44c2898707962df4671845f084505762138b6e8243109c5c340cb81162b3c060c009012f106c5b7408b807600245b7806314fa01ac13a81bd03aa093c02d8121156600f404580df01d62ddc1ee8419170e145463486330c6a303434e81ed0d0a2e0c11284050d2e13c42a2855a8117093c01d809716ee22ec5be808b0182072434240c1844a08ac2bc8b82811700245b7806314fa0f8c0358ce30942147c02d80c5170e0d6464583f9011608941158b8309e2157a04bc06314fa0484559803d00b600245b78419020a2e1c28a8c690c6630340f686851706089420280c1012e032a090c4ef015308a407180990145018e0548b6109de00245b78063159e106c5bb80f303ed02a602b800916de02a45be850f024231a46578b8702af109c5674121805a18cc3348c0d02fe358c0f683bd15662f645c140a980122dbc1eb84f50a3e015c0548acf0836109c5bb8b8701e631a431c88910852181c5708017160102a60048b6f07ae147c0168429160214f42e48b5880c7093c054806316f902a628783cf03121d92031c07904ea06f40ea8614803310645bb400b88322e1a004c1bd0012002c2e4827503aa083a005c01900121464031800b16c200ec1df8b77041a2d640548633181a35240ab40a998d2229c5c3841f159d002e004851900c6057406f8c6507d62e2c57080370996189431486690c1a19244538cb5159e03dc55982290152002c090820d16b20ba4140415d801200641de80431556083463283eb16022d645c58ae1006e04440b68120803300640ae8a7c803300b40ce8b7700322acc0768bce833b00b40c9c0f3179d006600483e716c234143358d6c80132df434f8b7d0a3209d40de81d5077a0f241e283c114fa2ddc5b080090032010c34b8d6300ca18945678669114d00665be8275037a0754559869f077a0f241e08a7d16c2002401e84030d2e00640d18d690696114c5df417f89ca1a2429b4177995e2b3a0aec15d0d3e2df20b1cd07117d05760ae8ab31a0a18943358d6d16c20fbc5ec8b83041a13a40f6822b16b200dc0e08ae1054233945c5415d9a6210940ab40098a32041407f8ab3159e08a4019800882af16fc5c540f181e22aac5b7820d04d22c02078c1d5041a2d641ef8b0105ba0afc3cd80f1170e10642138b7701d62b3a078c27503aa158c12880f1103a2ddc20d826e81e3345c5b7815714fa145406f80f1156600f40ae8b611a422df41068b5907be2c0469d875b0c6505760358275037a07544c2898708820f645be809509ca1b04108817f00be2c020abc0f309ba300c288410b8a1203cc1e8810b1aa614dc5b780550d222c04303808702d2119c68841358a120f2c667868b17de138c0ab8d6d000200bc5928a7d03fa07ac5a586c1167104b63ad868a825301145704117888610c2080c3ad075e0fec224849881d3126423184ad09110396229823481c3004c007816281bb0f2c16a40d180ae1572063c2e706b5030e00984ea80bb0f1402e40b58bd210aa052c33d0465012e02b8d7c80470c3c12d4021828605da00ec23b05a500560db8b3b036a2c9c26784c7002a0074010804b04a2095c5a68ad101fa03e40808a7f156a2de402b83b30992023c5bf8b6316e20f5c1d78473077500863ea87130046129c0dc898b131206ec0108332804706dc59d824909aa133c2b987851712094412b85710715008600a801d004600846c986ff0ef218441a580b30fb20ee2025c04b171202941c18166814b012c0db8b35062a007401180a506ea0dbc2ed8b870eaa0b041648b5515fa0c340ae40a58bde04a418181b503760ab2025c315037606d4052804b0bba17bc09485c70559029626a84cf06d230b2025c4d5099e06dc0528b7f016a098c2b9836f0bbe082402540b5836a2c9c18a84d5099e131c00a81b9003a030c1128243048a155c20380b5080a2d8c5bc8673077a0f341df8a7f16e20c1404a40c3836a2c9c5a684d5098e15640b38b850456003439040a5836a2c9c18a84d5098e02945a680c30ab22e14115872c818706d459384d5098e06e41128243048a155c203840516c62de41e58672814b06d459381b71676135426782630ae60da41ba836f0bbe2e3c0638a7f005a029406180df051e1ecc1128ad103e603a43128b791a0a10645b840c7836e081c025c04b0ea9030e0da8b2709ca015c01680a50c96020a052c3c907a22dc420c8b78814700cc2b68ab88123017c6348b8718c62dea028c44908c1012e35e8b8e807304a42f7400d82ce131c00a801d036a00e40b4830d01221a3412a854301ca003414d812d075e012c64a82b4809706dc0da85b90b562e645c88b9f174a2e8416084ef00761952006c16700720c34048868d01ca00342d78b4c801b059c01c830d01221a340728255036e012c0bc82dd035e0034369404b80720c34048868d04aa03840b380e502d2) (q (ReplayFast.packedGroup 6 0x2aac0848b7680fb018c5b7803116b2005c5a5807116fa2b846b281fd14f9018e01b803116b2005c5a5807116fa2b844c2898707aa018c59281e71aae2ce42288449171613844528b01085214942118433159e016c6774063806e00c45ac807116fa34b4570404b83e22ce201bc03116b2005c5a5807116fa2b84286850f0a122dbc59c8b8707aa079c446887503e209845928b0108b629f45fa865300aa05ac08882bb029d00c600b8b4b00e22df401a8017169600c45708089164a022c04d8a7d00ae00dc0248ab30b822e2c26586250c5a181c0238cb316ee2b3c6828096806f0224592807116fa022c04d8a7d00ae2b8401b801701522acc0318b8b09fe11441d783d507ca2dbc5bb808f00ee012c023406380ae2b8426586250c5a181c0238b7707ca01f403140a981122c940388b7d0116026c53e84e515c202a45c586a7099502a60388b7d15c200dc27f845107620ebc20183d516ee2dbc01e8077159d026e00b82071695022e0448b25002e2d2c045820714f9022e1de807116fa075402b83c907a22dbc5bb807d00921064559809b0c4a19a404581da81372b8426581c317161c745c1407d802e2d2c4c289870b462e0c04d822504622acc3528403020e12fc0d1807d08c60eea04dc07116fa2b8401b81d503e6189433481db0832022e20d84328113005c0fd8b4a809f01ac5bb83c516dd00d6287803183de2ce2015cc290101005e01a8b6f005600c4592804f002e2b3c0388b7d15c20fb46328b8b01162ddc1e28088811703fc10081eb15562d6459c88a5160102260388b7d005631945c584e1006a2dbc28685370d1200ac0188b25006a2dbc0f58d05167100d60158031164a005c56789870a06261401a402b80622c9400b8acf00e22b844c2898714fa00ac044808b16de026c1de8d570892108a04dc41b14fa2ce402b8b7d16ee03cc04186010cd2072c090408b94fa022459c807116fa2b8401583c90116064c5bb408b80e22df4570802b00622c940458b830ace03b404d408b809e1692044c07116fa2b840158031164a022c5c1808916de159c07980ed16ee026e6bb8ab2811301c45be80a9170e14240458b8309be00c45928017159e2b8404d841b0a6e2ddc3488607011102a60458b8300e22df40188b25002e2b3c57081e916b205741e4850d021a0202045c07116fa00c4592808b0c0e1a440548d7116ed02a66818580811701c45be8031164a013c57080890b4a2dda044c3d101e6021c0b881e916b100c600b8acf00e22df457080370012139459c803114fa032c5c184fb01161a2c6068d6303e6194c559822516b2012420380fb01122ddc0858b86811729f45be80a901162dba054ca7d16fa026c21380a8819729f40048b3916fa00dc0de827503da18b460686070d16022c5b7809b1a3a0d1c2848b01170e0b3c6bf409b87a2106c5bb408b87921b62018cb7d00623034345808b0136032c5b7409b97062df4213809a8117002459c84e5130a261c27d845916ee22fc5b7852d023500c66b181f303da2acc1128b83080e317200bc07116fa00c459284e50116005c53e83d907d22dbc5bb805d18d622fa00bc08b077a00c4592807116fa2b8401b805301ce102c32d80170c06181c5598b83181a1a4427d840703e6089404480a999562e1a045c031164a002459c807116fa2b8401b808b0492094c5c380a9170607b4606868b01c629f4073801681c72b8401b807116fa26144c381f502e62d6415d80cb16de1e64446844d16022e2c0b682ec81971394159401780e22df40188b2515c200dc0f6862d0c0e002459c80170a962c044468b6e815300c4592807116fa13945ec80a91565030620c8b6e811712445598bd901162e0c5b781ed045618a460686490d1609fc0758b770832026e1558b86811714342728bd9170634ac0f6403180e22df45708503011600c40158ab314fa07ac59c824f195e18d431c86690d3a19dc344809b16de01745bb83e90d49022e0458a7d03d6022c53e850300e22df459c824f195e18cc31a86390cd2182c34e86770d12026c5b7805d16ee0fa422c86a517062acc07180991935026e0388b7d0a0626144c3811b0a4a11e45c3408b8a06013c0388b7d15c226144c380e700da05c45ac81e9167232bc31c86070442135c5bb83bd0792040420b8b6e80db022c1de809b16de0f4c0368b768137022c1de8d870c022b0c0298cb08117361c3008ac306622ce40738985130e355c608808b16de159c02e8b8308022dda045c72f10e901de1e3807680e3170c5c740639a0a2dba01ec0091696022c559804901f201c453e803d077a081c6328aab08ca018c5ac403d80ca00245a580f90092143c27285370d161a2460686691a0a2dbc1ec8095040e2d643298d3b007901c60458ab300122d2c07c809b047e2e0c024850f09ca03144c2898700ae00b41e881df1196073c5ac868b0d121a441248c0d0cd2181c0f981c5196a0214112822f044e0a4c1ab8c31062617c412e83ff0ca2199438c82cd06f22dbc0a0814900e206a41c083d508c62132045c0c50012022c53e805707a203bc1d9813c811700245a5806501fa0fb402180091696081c5ac8c6515563254031cb8b16022294570403d95c205e4580403597f6108a004c985130e00245b7806314fa00f45b0844116fa00d45678427170e094404580df01ee) (ReplayFast.packedGroup 6 0x2acc0aa8128803301c4004800116c229f40178b7d0d5e01c40048019169600b45b08ccf16f900ae01383db00122d840008a7d00e200dc5be401980122d840008a7d005e01c45be802b0d121a44561860708162b3c00c841f08362e1c5b78509076900660008a7d00122d84017802b0d22181c2058acf0d162fbc00c8b39036e009c0388b7d09c62ddc1f980f319ee109c041808715662e1c02a810b16022d6402280348053014c0ab401980122d840008a7d005e01c45be84e300ae07743608b77170e0304683807100322df2000c07116fa00cc59c850f00522d2c013800916c2138c29b85970d161a245678bef1a0a2dbc1ee8b77153e00043608120806701c45be8027006614341f08b6e806700cc0048b6100e22df42718d1e806700245b0803b0065009e0388b7d0a7600245b0802714fa00bc03886af16f900de1628b6e806b05c4570403188362b3a005c07116fa1424005402d80e200d45be402780e22df40168b6f004e2ce40048b6103d62c9409681b0805b009c59c8875130a261c0168b7700622e1c2108462806301c45be8009026a2d82016c0291696009c59c81eb164a00b455981f516b201a40388b7d00122d8420c8105170e3254656851315c100b6004849716c100ae038853b16f900a60258027804e2c940fe8b4b00522dbc0158cc9159d00ae0388b7d00122d842718027164a07f45a5802916de1a845c3802b083e2dda015c07116fa00245b084e302c500a60138b2503fa2d2c0158029159d00ae0048b6100e22df427188bb00b62ddc360800a8053009c59281fd169601c45be850f00122d842718427170e1b04656825100be1a24580866903b20aec391402780e22df4013868b0031009e0048b61007601c40e98b7c8033002468d8b60802306040f14009802229f400c8b7d001207e459c400980322df40088a7d041608145a580091649006600c801107da29f200bc1eb1671004600b801107d62df2008c027167200ac5b78019077a01e40148b77005a2c9400881e900de01cc5ac8acf06562c0402e8b2f09cd00b60138b3900562dbc286802d00ee2b3c03780310bfa2d2a014c3e50031009e00c83e5003200a4302865d004e0ef45bb8037164a07ec1238b4a806f00a430386910a1e00641de8d1c805300641de807900522c9426e83e516ee00f41954029804e00641de80170a060aa40fd8b4b01a22acc01483a3080604e45bb81691b0900a600b84531ac1009e2878019077a005c5ac802903be2d2c5928041006e2acc11c8027171633e43448ac3077a309c1ea8b6e8083143c00c83bd002e180430386690d22323467c8b011716044c39b80271782024a01bc057077a011c020402996b214c403c8275006e2acc10b802900320ef40158b6f00b2196c592801100de01cc5678b0102de01b201bc04f005600da027c2750a6201e410b403796de2d64027801100e600da027c2750a6211a2020c3e516ed00460188b4b00562dbc28681b700320ef40f48b5900222acc01480ed166100465b78011006f2c040b7850d00320ef400b83e501ca2ddc5c1810d05dd004600b804d02260094229817d00223582018c02b16de14340db8019077a005c4c28031170e149c13081e7164a00b41f28b7700ee2b3c01b80df01de2acc02281a903ca30d201bc02d1b8d00c60158b6f00b2006400b845307ca2ddc463808f09be2acc11a8b8280570f5400cc017009a33945c5802b006229f401b8b25005a3524606868b0082366c5c182ab170e14ec1e483d100322dba020c453002d00de22a8016806707ac59240318062005c6728b8b00561384026845303e2355c6cd8b4b164a2e0c11582a1038218a460686990d16154425c85348063005c6728b8b0056138459c84531aae2c9401981cd03be2c0453e8179006100ce00b84531aae2c9459c802b19ca2e2c0198a7d079200b45b78d4900c218945808669191900ce59c801708a600ac0c18031160232343198c0d006500c602683af098e044c0338031004900ce00b81831672114c6ab8b2500122d2c0268d9b170602740158ce51716070c0198ab3012a100c027403383fa040c5928ab300663522015c01700561154592402b96b2005c6728b8b09c2013401b802b167207bc0fa8b4b14fa00b42298d9b170607b41158629181a1a643458551097214da018c04d013a004600885f480572d640048b4b040e29f402b850f006e005c0268985130e0614229809d1b362e0c018802b08060fec08a8113156603a458081c30a422dbc0ff8624806f005c4c28987006e2ce40048b4b040e29f41e483d116de2ddc0c284530056027408a83fb01d100de00b8985130e07d453e83c916de114c3cc887508be10c404e403194fa015c287802d002e33945c584e116ee00f41958d52805701342298041013a04dc15384030331005e0318b6f005600dc580807d00622d6400b8b4b00e22df4570808117163594452804b14f90206015806316de00c45ac807116fa2b84632845114fa355c1e4808109e62c92015c06316de00c45ac807116fa2b841de83ed14fa01640154037806e01f60388b7d09ca1384592826d171500de0318b6f00622d640388b7d15c201f459286530c5a181c01b8b8b18ca29f41e48080806f00c45ac807116fa2b8403e8b250ca63034345806316de00dc00b8b4b1aca33e453e83c50086)))) (q (q (ReplayFast.packedGroup 6 0x15c3d3403b8076011202bc47b0f45015624287c8809717b43e2404786c20c840d04045828a026a012c285004a20b201ec3f50872126c02c804b085d00de25f8456804b0a142f684fd105100862388a6502e22b4a003c045024e005c012803706be050c050803d068a01542548021000e066a01ec037024e005c012834501c222044898ce8806f0d9c693815b02b201b401e8864800f0d9c3118007027d00d641d847b107100965ea848510760094183803510aa00940d58801067e01dc4244035804a1e9c017c8d900bd00962428025107604743d34025890a00bc0128037104d00be012802f06ee00d402f87a6806b0d4401b895118e6325c0a080c50f4e09ec42180830cc618fc32686610b1e237c2b18c4b10d62ff440d402f804a00bc3d3805f032e21aa017c0370616213a012c025090a2002012c485105a0094017833f0a0900be24287a6804b1214435819710a9006603180db0956062c04e805707ea0dd405d800b0262103c3558019006a15542a9802500ea00bc02380608153045409d40a58f0e09f43da406780ce057a041c337010501161a2804481330f940804083869e0e3203bc2e500ed015e0c7844500ad01f613c807c80ef053404c4069835a0ad2019c16d0065018627c852e80af17342538430801b158c006405589520d1444080550c4501166758045033100ee0a28077033e093c126864280730d4c1cf402b851a215441d803910ca00ac3f3403990ca09d414582870fce0cdc3f8837f0cca206c416821b0052153c04140318d8e3682013c06900ae03340188061004e0c5c058803b0072365a051c35106f902060a4808080170db400540a186ce0a241848396809713440254063831a018a04ec5cf022d01761ec805c81370b942b5409986a6124a048c33906f5012e61f804a806705bc52e4019806602440578018812f09ec3dc40258aaa154c012409181220062049ca9901ba0e3c5d84091843e0fda045c095155601940d340858036003c09d40718afa0464223401790da121400b40638b9a12ac2188445022e0dd4031406d80da2fb201bc4a90daa015466f8037091901be05e8088802f1f3443680850f4a005c04b8863012201c403787a504fa024c0f0866310de048c3fe406f8676206404c806f0116198a037c35505960df413e880d00de1fb204cc8130a0e1fb204bc085012221b400b8071067621bc3fe850702a6211a049c35506a61ffa048c1ab002f02444368085002e1e92048c86d10c601043f2401786761ff4415835d0192120413d886f016a005c24e40858f9a02143f2408f889210c2045c7ed02462062044c7951b363022042c08510a602244364079851201e2044c7fd068a17b417b81611606051424e40879ad202740ca408590da00f442940838d6e0294562400b8696002a040c357059901f61b083110192086c6c5858f04b101e61b182f5072d01de30e861f0be219441254037815a00da038c5e902c901be14a82f1038d018e1d283a7008e018c01a84db11bd01161b384a5008a0b7a036c0ad0172006202ac0d700a90116022813e80af01a41b681a5178e0564245803b00ae0182034c0cf1775018e218844500650186013819480bf17bc046405d80d60cd4565405b83a2126202cc4391941015e01d83190141015625483f500660154192831d027e001c5df40558316103424c40538bd210d2027c49b087232ea005c00b09ed011600580448097002c197404780161332020c00b05e500f6005849e8077002c05540078016001a01cc00b044500de0058150806b002c15b403380160362018c00b054500be0058270805b002c367402780160492012c00b040500660058024801b167446f400b801a002c37f400d80321d82005c00b01ea003200cc00b02cd00561a4817a8017009c0058019050e1d8400a873e805702cc25480d30919009e005828b0016009c26384d50ab21bfc014c43b01663312013c00b051a1dc401386ff0bd206ec0da803906920c0c0a582b0804f135426380270aae009c005810301fa037c26a84c7036a00a44ac88e3115a082c04c897509ca0af405140298032002c08180fd021200ac014868e80571584253849b0bdd00a626784c702360f6401f40278016040c0848cc50ee90066146800a802f0514174894280171b743bf86ff025616643bd400988c21262000c07116fa00245b0800107962ddc1e08b6f0016138c349807116fa00245b08001079e29f41e58b7707822dbc00c8b2503fa2d2c20c802708ce2c040488016804f01c45be800916c200041e58b7707822dbc1de88751672106c0bb4019804e2d64000800916c201c45be83cf14fa00640c0818316022b84329829f0c56184c08f4019804e2d6400083bd00122d840388b7d07962ddc1e08b6f00160f3c53e806b09462acc00c8b4b03e2042459c8c95012a2b8400986530c4a19a469d8b0108ce106c637401980e22df40048b6100020f2c5bb83c116de10645c384e30031009e0388b7d00122d8400083cf14fa0f2c5bb83c116de10645c3806b077a138c0c3820709462d2c5598201164a006669f82290c52192445b8030800301c45be8cfd00e20024000802700560fcc5bb8b6114fa2df400c8029026a2e1a00cc071004e0024000802b07e629f400c8b5916c22df40eb8b0108ce00bc5bb8221159e0214023816902e2) (q (ReplayFast.packedGroup 6 0x1746ab800f180a0852007c01f0062355c010805d10ea003c15c8214806f02741cd4013809619e40094029806e00a201dcbcd0b9500de01b80bf02d605c403d8b0e806f00a401d80bf02da29bc03c8a6a805300dc0148aeb00f62bb202bc04907fe0ebc24784c30011011624c857b008a172a014c0370142017c5744019811a00a400c805f162500ee5438a8500f22a2200ac025002a00ea02ac04b00d23534026845308060fec04c808f0986015c08a8055088d01d627a809d0751014603484990136014426183a880af013408a8b6b0601004e03a8057014605a400940a5813a368a051c0910826023a02bc06918ae104c04e808f0f92015c2304037806e2982050c07d00f2298204dc0690892023a04bc461011f012c24c408d94da29a403f8a6e8027046420d8c1718dd001e00980068107020c00340898112001a029c053000d016602c80068103140400340719812001a037c4af000d01a6256800680af11f4003405588ee001a016c4b1000d0016002806b00590016003803f000a302401680f7199a201a015c02b000d00b60038db501ee0162002c007087e005424d802d00b203dc002808f00e100b6003849b00d60174016808e809f013c02a8a9b00fe2a7202ac01901022ef2027cbb91526017c5db404b8142001a023c499089602a2020cbf7000d00f60a38046805702cc0158015800e11ec010801510d100e653a807f14f500de531807914bd00d601b8035010201fc5444037974e2a1c00c8bac806b2a0c02f8ba880532c5c0408b14802b0184018802908b600d401b8007002a10fc01e8169051613f46d184831812170c2e385bb1046040c0208026806b001c014801508b600f40b48035007213f424185c70b76355c020c069199900e622d8037800e10fc145880701f2035401b4035807200d401e8041028e0a342b1804b0f122162025c041007a09d4262833b0c36198c1324039809e001a01acd9d000d00a6014828d04ea00f402080350fb900a6143845b007200a40304039800e0a2c260843f016600de1ce848308f600da01ac33b00720bac01a4041800e010423d87f8807b001c242803c806f026c3ca8037011100f604b8007009613f40258007087e0a2c01e8c090fbe1e5423a8483011a2f9401bc037001e0eec027403d8096001c2ea80f900aa0a1c01e4055800e126c025843f01f215840818da307aa11d423d85c70b860dca025c055000d01060308007025e012a00fc483000d004e00f801300dd00ae21f8056801b1f24003800d0f8a10e404b80410f5e1ea40918663059609d401580b300af11ec038402b812e00343e287c9000e01043d781230cc60b2c13a82990f5200ac02b80bb043a054c5ee80a28083001c3e480410f51028e3e182e50069012e02580a1890600fa025c49b031a06ac06980a119bd00360068377009500360068006812f1f4c00385e90019015e02b80970f89028621c83f51916020c01e840909a20142038cdb50fbe2be4087406380e2018a01dc217043221d401d406394ea29ec0318a76813f299422e8a7680e3027c5af807116cd027e03e801916b9027621c800681370d0466240918936001a046c47b0906366a00cc3cf003102061e6801880ff0f2c00c407d8792006203dc3c7003101e61e2801880e30f0c00c40638782006202fc3d10031012e0258006808b11b4038403b9aae009a019c4fd000d00c623d8006805f01fc00c402b814a1f12013c3f300c60062012c43d000d008e2428006804311d40034019800e11ec42d400d89fa1f22005c47100660082003c007016e00942f5800780160e243e7800710920034416801900ae008c0138871018e11ac4364027801a20b400c8057072a008e40080230016215419b83890f9e001c424850710e1008e006882d0016215419b800710920e243e782e71b660e4c436401987121f3c003884900162154173834f06fa199c03d886b08e621b40a4847f02ea2172006c00b10aa001c42483890f9e0064400800d004500660058337000e21241a783890f9e0b9c149803a801b00343f38061003221aa006c855000e212400583890f9e206c13b8045100200941ba84ab069e0b9c04886630c7e1934006886d0102163c46f8563004d0036331863f10aa001c424800b07121f3c40d8277008a2004012837509560d3c00680278b42312a012c0071092002c1c487cf004721c4063809a801700d4005811d0142015a005c035023a015c42a833b0c7a21b4005800710920e243e782e9072604bc400400b800e21241c487cf10aa0ba443885930061001e0538035001621540038801071202743e7400b814e0bec1b1800b00560e5c3f3400b8fce015c04685eb10e2029c01a833f06c6001c40082fb001601f403c881a80170d141b182fb004a0e12003c05f0d06001c43580270fcd001e42a800700ae24b441680a7006a00bc3e780a30cc618fc332835100be0db417d897d0b3e158c43587e70046002c2fc881a805f254402f400780be12ac003809f00ad001e01780070fcd017e3f3813300be015a053c7e7014e21aa050c7e71b4a018204ec2eb06760e4c04dc63d10d9024e57b816b15b5020e1fa838680bf001c02f406380c6024c06e83b680ef2bec0b58adc80db0a9401a40638126018c1e683bf152d018e54883c717650186432847b10c100c61aa803080af) (ReplayFast.packedGroup 4 0xc00e8015012201c41fa80a5000e10440c8805a802b062c00f8021001200140138875042a000c00c8023006a01840188071014a020c1208015009e0b7416187c0802b008401885ad018636a2007c01f004200140188014800b0014035806100ca0162002c02300c2002400f8021001e00142e9400f80c20024347400b806a05bc01c8a788013019c00f8021004600c400780550036002404e87c90366002a004c04b00d211bc1d783ab09860fec004401b801e012c034802d00ce007c010803100360db409f8c61005200ac1fd80448057012c20a80508053007c01880748037003c00f803100ea008c00f800f004a01a400d80430115006e007802d003e00c46ab80210046085410c801b0052337c07086c3007500a60168793006e172a00dc25f0101003e00f803100e6021c0158031003e01cc02483af0986021c01f80670042008c020806f009a006c04a8089001e007c018804905722f34011802100ce00fc04383af09860134061801b07fe015c0238029001901360248b6b088e320a024c049009a0652039c0310fc5019e0338023047a007c0188d57004206340b0831b06520abc49b890f12b212544b24067831e063400f80311aae0084011807b08de019c0af82b900e6085203dc32306520b6c2d88988801f0084018801f10ea))) (q (ReplayFast.packedGroup 3 0x9400185c9003e008c000800500c608f402a40058006007c011803106060012000c0030b6e000401285c10042001c00483030402005c005845d15b62db40368b1c80172b4c57f806d15dd002600380030b6e000401285c9003e00840118017013e0034049807d00ed001e01280030b92007c01080230062001c031800900d203840b083af0756063426183fb012d002617d8002800f000c00f802105f60042001c061013a018400185c3006500160428c9480070184004801f0042008c0188005004e21d400180190016001a001c67918ae118410a80030105001e007801f00420024002802710ea01840188215042e) (q (ReplayFast.packedGroup 1 0x400185c70b92007c5bc8b7f00f22dc2000c0030b6e000420c80530046007c009841b19be02743e48021004a0b8c00b88670f421fdc017803c8003) (ReplayFast.packedGroup 0 0x400185c70b92007c0108031000a2de45bf807f00be2d8c02e8a7e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20544 : (runProg 6 (evenMask 217) (s20544,get4 s20544 0) p20544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h64 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5303 u48 48) u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),Z6538,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1962,Z3351⟩,⟨⟨(R Z162 u20 20),Z5974,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1227 u20 20) u56 56),Z6809,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u124 (R u108 Z2284 108) 124),Z3756⟩,⟨⟨Z389,Z6148,Z389,Z389⟩,⟨(R u84 Z1453 84),(R (R Z7305 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2557 113),(R Z4186 u14 14)⟩,⟨⟨(R u108 Z600 108),(R (R Z6338 u16 16) u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1637,(R (R Z7480 u16 16) u80 80),Z1637,Z1637⟩,Z2942,(R (R (R Z4696 u48 48) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5537 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z6584,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 Z2015 103),Z3464⟩,⟨⟨Z244,Z6024,Z244,Z244⟩,⟨Z1322,(R (R Z6932 u16 16) u80 80),Z1322,Z1322⟩,(R u109 (R u103 Z2419 103) 109),Z3824⟩,⟨⟨(R Z483 u42 42),Z6200,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1490 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2605 113),Z4326⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6386,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7651 u64 64),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u124 Z3034 124),(R (R (R Z4872 u38 38) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5668 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z6656,Z1140,Z1140⟩,(R u109 Z2110 109),Z3540⟩,⟨⟨Z296,Z6064,Z296,Z296⟩,⟨Z1369,(R (R Z7071 u16 16) u80 80),Z1369,Z1369⟩,(R u113 Z2507 113),Z3881⟩,⟨⟨Z512,Z6252,Z512,Z512⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7425 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u124 (R u84 Z2669 84) 124),Z4422⟩,⟨⟨(R Z905 u20 20),Z6430,(R Z905 u20 20),(R Z905 u20 20)⟩,Z1821,(R u124 (R u108 Z3094 108) 124),(R Z4995 u42 42)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5798 u38 38) u42 42) u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,Z6756,Z1181,Z1181⟩,(R u108 Z2219 108),Z3613⟩,⟨⟨Z354,Z6108,Z354,Z354⟩,⟨Z1412,(R (R Z7200 u16 16) u80 80),Z1412,Z1412⟩,(R u49 Z2524 49),Z4070⟩,⟨⟨Z561,(R (R Z6302 u16 16) u80 80),Z561,Z561⟩,⟨(R u29 Z1569 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2786 u120 120) u126 126),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R u84 Z968 84),Z6488,(R u84 Z968 84),(R u84 Z968 84)⟩,(R u108 Z1853 108),Z3258,(R (R (R Z5153 u14 14) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5426 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1033 84),Z6550,(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R Z1971 u110 110),Z3359⟩,⟨⟨(R Z167 u20 20),Z5990,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1238 84),Z6833,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u108 Z2290 108),Z3793⟩,⟨⟨Z398,Z6160,Z398,Z398⟩,⟨(R u124 (R u84 Z1457 84) 124),Z7332,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u49 Z2576 49),Z4206⟩,⟨⟨(R Z612 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1656 u80 80),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u124 Z2987 124),(R Z4753 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5555 u38 38) u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,Z6596,Z1107,Z1107⟩,(R u103 Z2024 103),Z3491⟩,⟨⟨(R Z270 u38 38),Z6036,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1347,(R (R Z6937 u16 16) u80 80),Z1347,Z1347⟩,(R u109 (R u103 Z2423 103) 109),Z3849⟩,⟨⟨Z497,Z6212,Z497,Z497⟩,⟨(R u93 Z1494 93),(R (R Z7411 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2615 113),(R Z4336 u38 38)⟩,⟨⟨(R Z773 u80 80),(R Z6398 u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1759,Z7691,Z1759,Z1759⟩,Z3051,(R (R (R Z4917 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5698 u48 48) u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z6664,Z1148,Z1148⟩,(R u108 Z2164 108),Z3547⟩,⟨⟨Z308,Z6072,Z308,Z308⟩,⟨Z1380,(R (R Z7076 u16 16) u80 80),Z1380,Z1380⟩,(R u113 Z2511 113),(R Z3978 u14 14)⟩,⟨⟨Z522,Z6260,Z522,Z522⟩,⟨(R u93 Z1532 93),(R (R Z7431 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2708 113),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u84 Z921 84),Z6440,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1828,(R u124 (R u108 Z3098 108) 124),(R (R (R Z5025 u38 38) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5839 u42 42) u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z6769,Z1193,Z1193⟩,(R u108 Z2225 108),Z3619⟩,⟨⟨Z360,Z6118,Z360,Z360⟩,⟨Z1419,Z7257,Z1419,Z1419⟩,(R u49 Z2529 49),(R Z4102 u48 48)⟩,⟨⟨Z565,(R (R Z6310 u16 16) u80 80),Z565,Z565⟩,⟨(R u93 Z1583 93),(R (R Z7456 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u103 Z2827 103),(R (R Z4574 u56 56) u120 120)⟩,⟨⟨(R u84 Z1017 84),Z6500,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1857,(R u124 Z3296 124),Z5208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5442,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1037 84),Z6558,(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R Z1976 u110 110),Z3395⟩,⟨⟨(R u84 Z184 84),Z5998,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1254,Z6842,Z1254,Z1254⟩,(R u109 Z2323 109),Z3799⟩,⟨⟨(R u1 Z408 1),(R (R Z6176 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z7345,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2586 49),(R Z4234 u48 48)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6356,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7511 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3011,Z4799⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5592,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z6608,Z1114,Z1114⟩,(R u103 Z2028 103),Z3498⟩,⟨⟨Z284,Z6046,Z284,Z284⟩,⟨Z1355,(R (R Z6943 u16 16) u80 80),Z1355,Z1355⟩,(R u108 Z2478 108),Z3861⟩,⟨⟨Z503,Z6222,Z503,Z503⟩,⟨(R u93 Z1498 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2628,Z4370⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6410,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,Z7733,Z1763,Z1763⟩,(R u124 (R u108 Z3084 108) 124),(R Z4957 u38 38)⟩⟩,⟨⟨⟨Z88,(R (R Z5733 u42 42) u48 48),Z88,Z88⟩,⟨Z1155,Z6678,Z1155,Z1155⟩,(R u108 Z2176 108),Z3575⟩,⟨⟨Z334,Z6086,Z334,Z334⟩,⟨Z1396,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1396,Z1396⟩,(R u113 Z2515 113),Z3994⟩,⟨⟨Z539,Z6278,Z539,Z539⟩,⟨(R u29 Z1555 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2757 u38 38) u56 56),Z4492⟩,⟨⟨Z927,Z6456,Z927,Z927⟩,Z1837,(R u109 (R u93 Z3151 93) 109),(R Z5050 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5865 u48 48) u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,(R (R Z6779 u16 16) u80 80),Z1198,Z1198⟩,Z2241,Z3639⟩,⟨⟨Z369,Z6128,Z369,Z369⟩,⟨(R u84 Z1441 84),(R (R Z7294 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2549 113),(R Z4134 u14 14)⟩,⟨⟨Z579,(R (R Z6318 u16 16) u80 80),Z579,Z579⟩,⟨(R u93 Z1593 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u103 Z2833 103),(R (R Z4602 u38 38) u48 48)⟩,⟨⟨(R u84 Z1021 84),Z6518,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1863,Z3317,(R Z5230 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1041 84),Z6572,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u103 Z2009 103),Z3434⟩,⟨⟨(R u1 Z195 1),Z6012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,Z6857,Z1304,Z1304⟩,(R (R u109 Z2328 109) u110 110),Z3813⟩,⟨⟨(R u65 Z447 65),Z6188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),(R (R Z7399 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2591 49),Z4316⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6366,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7577 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z3029 124),Z4816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5634 u42 42) u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z6618,Z1133,Z1133⟩,(R u103 Z2058 103),Z3505⟩,⟨⟨Z291,Z6056,Z291,Z291⟩,⟨Z1359,(R (R Z7053 u16 16) u80 80),Z1359,Z1359⟩,(R u49 Z2495 49),Z3875⟩,⟨⟨Z508,(R (R Z6236 u16 16) u80 80),Z508,Z508⟩,⟨(R u29 Z1502 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2652 u20 20) u60 60),(R Z4386 u38 38)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6418,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1808 103),Z7757,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 Z3089 124),(R (R Z4975 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5749 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1169,Z6704,Z1169,Z1169⟩,(R Z2187 u110 110),Z3589⟩,⟨⟨(R u103 Z344 103),Z6094,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1408,(R (R Z7191 u16 16) u80 80),Z1408,Z1408⟩,(R u113 Z2519 113),(R Z4016 u38 38)⟩,⟨⟨Z550,(R (R Z6294 u16 16) u80 80),Z550,Z550⟩,⟨(R u29 Z1565 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨(R Z958 u20 20),Z6472,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1848,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z5111 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5964,Z141,Z141⟩,⟨Z1204,(R (R Z6785 u16 16) u80 80),Z1204,Z1204⟩,(R u124 (R u108 Z2278 108) 124),Z3651⟩,⟨⟨Z382,Z6136,Z382,Z382⟩,⟨(R u84 Z1447 84),(R (R Z7299 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2553 113),(R (R Z4154 u14 14) u38 38)⟩,⟨⟨Z593,(R (R Z6330 u16 16) u80 80),Z593,Z593⟩,⟨(R Z1627 u16 16),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2921 113),(R (R Z4654 u42 42) u48 48)⟩,⟨⟨(R u84 Z1025 84),Z6528,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u109 (R u103 Z1911 103) 109),Z3325,(R (R (R Z5294 u42 42) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5306 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1030 84),Z6540,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1963,Z3352⟩,⟨⟨(R Z164 u20 20),Z5976,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1228 84),Z6829,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u124 (R u108 Z2285 108) 124),Z3763⟩,⟨⟨Z391,Z6150,Z391,Z391⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u113 Z2558 113),Z4194⟩,⟨⟨(R u108 Z606 108),(R (R Z6340 u16 16) u80 80),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1641,(R (R Z7481 u16 16) u80 80),Z1641,Z1641⟩,Z2946,(R Z4706 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5546 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z6586,Z1091,Z1091⟩,(R u103 Z2016 103),Z3465⟩,⟨⟨Z247,(R Z6028 u64 64),Z247,Z247⟩,⟨Z1323,(R (R Z6933 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2420 109),Z3825⟩,⟨⟨Z491,Z6202,Z491,Z491⟩,⟨(R u93 Z1491 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2612 113),Z4330⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6388,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1749,(R Z7686 u64 64),Z1749,Z1749⟩,(R u124 Z3035 124),(R (R (R Z4885 u42 42) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5675 u38 38) u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,Z6658,Z1142,Z1142⟩,(R u109 Z2115 109),Z3542⟩,⟨⟨Z298,Z6066,Z298,Z298⟩,⟨Z1370,(R (R Z7072 u16 16) u80 80),Z1370,Z1370⟩,(R u113 Z2508 113),Z3883⟩,⟨⟨Z513,Z6254,Z513,Z513⟩,⟨(R u93 Z1527 93),(R (R Z7426 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u124 (R u84 Z2674 84) 124),Z4426⟩,⟨⟨(R Z906 u20 20),Z6432,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1822,(R u124 (R u108 Z3095 108) 124),(R (R Z4998 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5803 u38 38) u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1183,Z6758,Z1183,Z1183⟩,(R u108 Z2220 108),Z3614⟩,⟨⟨Z356,(R (R Z6110 u16 16) u80 80),Z356,Z356⟩,⟨Z1413,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1413,Z1413⟩,(R u49 Z2525 49),Z4074⟩,⟨⟨Z562,(R (R Z6304 u16 16) u80 80),Z562,Z562⟩,⟨(R u93 Z1580 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2787,Z4550⟩,⟨⟨Z980,Z6494,Z980,Z980⟩,Z1854,Z3260,(R (R (R (R Z5174 u14 14) u42 42) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5436 u42 42),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1034 84),Z6552,(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R Z1972 u110 110),Z3373⟩,⟨⟨(R u84 Z179 84),Z5992,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1239 84),(R Z6838 u64 64),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u109 Z2319 109),Z3794⟩,⟨⟨Z402,Z6164,Z402,Z402⟩,⟨(R u124 Z1458 124),Z7341,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2577 49),Z4210⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1657 u80 80),(R (R Z7486 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u124 Z2988 124),Z4769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5573 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z6598 u64 64),Z1108,Z1108⟩,(R u103 Z2025 103),Z3493⟩,⟨⟨Z275,Z6038,Z275,Z275⟩,⟨Z1348,(R (R Z6938 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2424 109),Z3854⟩,⟨⟨Z498,Z6216,Z498,Z498⟩,⟨(R u93 Z1495 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2616 113),(R Z4350 u48 48)⟩,⟨⟨(R Z774 u80 80),Z6402,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1760,(R Z7704 u64 64),Z1760,Z1760⟩,(R u124 Z3080 124),Z4924⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5704 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,Z6668,Z1149,Z1149⟩,(R u108 Z2166 108),Z3550⟩,⟨⟨(R Z323 u39 39),Z6078,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1381,(R (R Z7078 u16 16) u80 80),Z1381,Z1381⟩,(R u113 Z2512 113),(R Z3980 u14 14)⟩,⟨⟨Z525,Z6262,Z525,Z525⟩,⟨(R u93 Z1534 93),(R (R Z7432 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2720 113),Z4466⟩,⟨⟨(R u84 Z922 84),Z6444,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1830,(R u124 Z3100 124),(R Z5042 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5843 u42 42) u48 48) u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1195,Z6770,Z1195,Z1195⟩,Z2230,Z3632⟩,⟨⟨Z363,Z6120,Z363,Z363⟩,⟨Z1425,Z7259,Z1425,Z1425⟩,(R u49 Z2530 49),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨Z567,(R (R Z6312 u16 16) u80 80),Z567,Z567⟩,⟨(R u93 Z1590 93),(R (R Z7457 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2828,(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R u84 Z1018 84),Z6504,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u108 Z1858 108),(R u124 Z3297 124),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5448,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),Z6560,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u103 Z2004 103),Z3417⟩,⟨⟨(R u84 Z186 84),Z6000,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1255 29),Z6846,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2324 109),Z3800⟩,⟨⟨(R u65 Z434 65),Z6178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7354,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2587 49),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z714,Z6358,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7521 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3018,Z4803⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5594 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1117,Z6610,Z1117,Z1117⟩,(R u103 Z2029 103),Z3500⟩,⟨⟨Z288,Z6050,Z288,Z288⟩,⟨Z1356,(R (R Z6944 u16 16) u80 80),Z1356,Z1356⟩,(R (R Z2485 u80 80) u110 110),Z3866⟩,⟨⟨Z504,Z6224,Z504,Z504⟩,⟨(R u93 Z1499 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2649 u56 56) u60 60),Z4374⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6412,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z7735,Z1765,Z1765⟩,(R u124 Z3085 124),(R Z4961 u48 48)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5739 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z6680,Z1158,Z1158⟩,(R u108 Z2177 108),Z3581⟩,⟨⟨(R u103 Z335 103),Z6088,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1402,(R (R Z7173 u16 16) u80 80),Z1402,Z1402⟩,(R u113 Z2516 113),Z4002⟩,⟨⟨Z543,Z6280,Z543,Z543⟩,⟨(R u29 Z1556 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2770,(R Z4494 u48 48)⟩,⟨⟨Z934,Z6458,Z934,Z934⟩,Z1845,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z5053 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5954,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,(R (R Z6782 u16 16) u80 80),Z1199,Z1199⟩,(R u124 (R u108 Z2271 108) 124),Z3641⟩,⟨⟨Z372,Z6130,Z372,Z372⟩,⟨(R u124 Z1443 124),(R (R Z7295 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2550 113),(R Z4138 u14 14)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z6320 u16 16) u80 80),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1594 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2835 u120 120),(R (R Z4604 u38 38) u48 48)⟩,⟨⟨(R u84 Z1022 84),Z6520,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1867,Z3318,(R Z5253 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5499 u48 48) u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z6578,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u103 Z2010 103),Z3460⟩,⟨⟨(R u65 Z221 65),Z6014,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z6861,Z1307,Z1307⟩,(R u109 (R u103 Z2410 103) 109),Z3818⟩,⟨⟨Z455,Z6192,Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2602 113),Z4318⟩,⟨⟨(R Z722 u110 110),Z6368,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1712,(R Z7587 u64 64),Z1712,Z1712⟩,(R u124 Z3030 124),Z4839⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5643 u48 48) u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z6620,Z1134,Z1134⟩,(R u103 Z2060 103),Z3506⟩,⟨⟨Z293,Z6058,Z293,Z293⟩,⟨Z1360,(R (R Z7068 u16 16) u80 80),Z1360,Z1360⟩,(R u49 Z2496 49),Z3876⟩,⟨⟨Z509,Z6238,Z509,Z509⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4398⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6420,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,Z7770,Z1815,Z1815⟩,(R u124 (R u108 Z3090 108) 124),Z4979⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5770 u42 42) u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,(R (R Z6733 u16 16) u80 80),Z1170,Z1170⟩,Z2189,Z3591⟩,⟨⟨(R u103 Z346 103),Z6096,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1409,(R (R Z7193 u16 16) u80 80),Z1409,Z1409⟩,(R u113 Z2521 113),(R Z4022 u42 42)⟩,⟨⟨Z555,(R (R Z6296 u16 16) u80 80),Z555,Z555⟩,⟨(R u29 Z1566 29),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2783 u120 120),Z4516⟩,⟨⟨(R Z959 u20 20),Z6474,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u108 Z1849 108),Z3244,(R Z5132 u14 14)⟩⟩,⟨⟨⟨Z146,Z5968,Z146,Z146⟩,⟨Z1209,(R (R Z6787 u16 16) u80 80),Z1209,Z1209⟩,(R u124 (R u108 Z2280 108) 124),Z3691⟩,⟨⟨Z383,Z6138,Z383,Z383⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7301 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u113 Z2554 113),(R (R Z4156 u14 14) u38 38)⟩,⟨⟨Z594,(R (R Z6332 u16 16) u80 80),Z594,Z594⟩,⟨(R Z1628 u64 64),(R (R Z7475 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2927 113),(R (R (R Z4658 u42 42) u56 56) u120 120)⟩,⟨⟨(R u84 Z1026 84),(R Z6530 u64 64),(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1951,Z3326,(R Z5298 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5418,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),Z6546,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1966,Z3353⟩,⟨⟨(R Z165 u20 20),Z5980,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1232 84),Z6830,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u124 (R u108 Z2287 108) 124),Z3765⟩,⟨⟨Z392,Z6154,Z392,Z392⟩,⟨(R u124 Z1455 124),Z7320,(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2574,Z4198⟩,⟨⟨(R u108 Z607 108),(R (R Z6342 u16 16) u80 80),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1653 u80 80),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u62 Z2953 62),(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5547 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z6588,Z1095,Z1095⟩,(R u103 Z2021 103),Z3488⟩,⟨⟨Z259,Z6030,Z259,Z259⟩,⟨Z1327,(R (R Z6934 u16 16) u80 80),Z1327,Z1327⟩,(R u109 Z2421 109),Z3830⟩,⟨⟨Z492,Z6204,Z492,Z492⟩,⟨(R u93 Z1492 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2613 113),Z4332⟩,⟨⟨(R Z771 u80 80),Z6390,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1755,(R Z7687 u64 64),Z1755,Z1755⟩,Z3038,(R (R Z4890 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5689 u42 42) u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1143,Z6660,Z1143,Z1143⟩,(R u109 Z2116 109),Z3545⟩,⟨⟨Z300,Z6068,Z300,Z300⟩,⟨Z1374,(R (R Z7073 u16 16) u80 80),Z1374,Z1374⟩,(R u113 Z2509 113),Z3885⟩,⟨⟨Z518,Z6256,Z518,Z518⟩,⟨(R u93 Z1529 93),(R (R Z7428 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2681,(R Z4434 u38 38)⟩,⟨⟨(R Z907 u20 20),Z6434,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1824,(R u124 Z3096 124),(R (R Z5008 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5807 u38 38) u48 48) u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R (R Z6764 u16 16) u80 80),Z1184,Z1184⟩,(R u108 Z2223 108),Z3615⟩,⟨⟨Z357,(R (R Z6112 u16 16) u80 80),Z357,Z357⟩,⟨Z1414,(R Z7237 u64 64),Z1414,Z1414⟩,(R u49 Z2526 49),Z4078⟩,⟨⟨Z563,(R (R Z6306 u16 16) u80 80),Z563,Z563⟩,⟨(R u93 Z1581 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2805,(R Z4556 u38 38)⟩,⟨⟨Z988,Z6496,Z988,Z988⟩,(R u108 Z1855 108),Z3261,(R (R (R Z5179 u14 14) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5437,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),Z6554,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R Z1974 u110 110),Z3375⟩,⟨⟨(R u84 Z181 84),Z5994,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1244 84),Z6839,(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u109 Z2320 109),Z3795⟩,⟨⟨(R Z403 u80 80),Z6172,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z7342 u64 64),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u49 Z2578 49),(R Z4218 u38 38)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6350,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1658 u80 80),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2997 u126 126),Z4770⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5577 u48 48) u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,(R Z6600 u64 64),Z1111,Z1111⟩,(R u103 Z2026 103),Z3495⟩,⟨⟨Z282,(R (R Z6042 u16 16) u80 80),Z282,Z282⟩,⟨Z1353,(R (R Z6940 u16 16) u80 80),Z1353,Z1353⟩,(R u108 Z2466 108),Z3855⟩,⟨⟨Z501,Z6218,Z501,Z501⟩,⟨(R u93 Z1496 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2617 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z776,Z6404,Z776,Z776⟩,⟨Z1761,Z7706,Z1761,Z1761⟩,(R u124 (R u108 Z3081 108) 124),(R Z4932 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5711,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,(R Z6672 u64 64),Z1151,Z1151⟩,Z2170,Z3572⟩,⟨⟨Z328,Z6080,Z328,Z328⟩,⟨Z1383,(R (R Z7079 u16 16) u80 80),Z1383,Z1383⟩,(R u113 Z2513 113),Z3990⟩,⟨⟨Z531,Z6264,Z531,Z531⟩,⟨Z1553,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1553,Z1553⟩,Z2731,Z4470⟩,⟨⟨(R u84 Z923 84),(R Z6448 u64 64),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1831,(R u109 (R u93 Z3147 93) 109),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5853 u48 48) u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1196,Z6771,Z1196,Z1196⟩,Z2231,Z3633⟩,⟨⟨Z365,Z6122,Z365,Z365⟩,⟨(R (R Z1437 u20 20) u60 60),Z7266,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u49 Z2531 49),(R Z4122 u14 14)⟩,⟨⟨Z568,(R (R Z6314 u16 16) u80 80),Z568,Z568⟩,⟨(R u93 Z1591 93),(R (R Z7458 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u103 Z2829 103),Z4588⟩,⟨⟨(R u84 Z1019 84),Z6512,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u108 Z1859 108),(R u124 Z3309 124),Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5449 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),Z6564,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u103 Z2007 103),Z3422⟩,⟨⟨Z189,Z6008,Z189,Z189⟩,⟨(R u93 Z1281 93),Z6848,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2325 109),Z3810⟩,⟨⟨(R u65 Z441 65),Z6180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z7356,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2588 49),Z4250⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6360,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3023 u60 60),(R Z4804 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5603 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,Z6614,Z1124,Z1124⟩,(R (R (R Z2053 u38 38) u39 39) u56 56),Z3501⟩,⟨⟨Z289,Z6052,Z289,Z289⟩,⟨Z1357,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1357,Z1357⟩,(R u49 Z2490 49),Z3868⟩,⟨⟨Z506,Z6228,Z506,Z506⟩,⟨Z1500,(R (R Z7419 u16 16) u80 80),Z1500,Z1500⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4378⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z7742,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u124 (R u108 Z3086 108) 124),(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5743 u48 48) u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,Z6692,Z1160,Z1160⟩,(R u108 Z2178 108),Z3582⟩,⟨⟨(R u103 Z336 103),Z6090,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1406,Z7180,Z1406,Z1406⟩,(R u113 Z2517 113),Z4010⟩,⟨⟨Z544,Z6284,Z544,Z544⟩,⟨(R u29 Z1557 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2779,(R (R Z4498 u56 56) u120 120)⟩,⟨⟨Z936,Z6460,Z936,Z936⟩,(R u108 Z1846 108),Z3211,(R Z5089 u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5958,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,(R (R Z6783 u16 16) u80 80),Z1201,Z1201⟩,(R u124 (R u108 Z2274 108) 124),Z3642⟩,⟨⟨(R Z374 u16 16),Z6132,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1444 84),(R (R Z7296 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2551 113),(R Z4146 u14 14)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z6326 u16 16) u80 80),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1595 93),(R (R Z7464 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2893,(R (R (R Z4606 u38 38) u56 56) u120 120)⟩,⟨⟨(R u84 Z1023 84),Z6522,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u109 (R u103 Z1899 103) 109),Z3320,(R Z5263 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z6580,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u103 Z2012 103),Z3462⟩,⟨⟨(R u65 Z227 65),Z6016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z6872,Z1316,Z1316⟩,(R u109 Z2411 109),Z3821⟩,⟨⟨Z459,Z6194,Z459,Z459⟩,⟨(R u93 Z1488 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2603 113),Z4319⟩,⟨⟨Z724,Z6378,Z724,Z724⟩,⟨(R Z1735 u38 38),Z7641,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u124 Z3031 124),Z4849⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5649 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,Z6624,Z1135,Z1135⟩,(R u103 Z2065 103),Z3528⟩,⟨⟨Z294,Z6060,Z294,Z294⟩,⟨Z1362,(R (R Z7069 u16 16) u80 80),Z1362,Z1362⟩,(R u49 Z2505 49),Z3879⟩,⟨⟨Z510,Z6244,Z510,Z510⟩,⟨(R u29 Z1505 29),(R (R Z7423 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4402 u48 48)⟩,⟨⟨Z883,Z6426,Z883,Z883⟩,⟨Z1818,Z7806,Z1818,Z1818⟩,(R u124 Z3091 124),Z4981⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5779 u48 48) u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1172,(R (R Z6749 u16 16) u80 80),Z1172,Z1172⟩,Z2209,Z3593⟩,⟨⟨Z347,Z6102,Z347,Z347⟩,⟨Z1410,(R (R Z7196 u16 16) u80 80),Z1410,Z1410⟩,Z2522,(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z559,(R (R Z6298 u16 16) u80 80),Z559,Z559⟩,⟨(R u29 Z1567 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2784 u120 120) u126 126),(R Z4518 u38 38)⟩,⟨⟨(R Z960 u20 20),Z6478,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1851,Z3246,(R (R (R Z5144 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z5970 u16 16) u80 80),Z148,Z148⟩,⟨Z1215,(R (R Z6791 u16 16) u80 80),Z1215,Z1215⟩,(R u108 Z2281 108),Z3694⟩,⟨⟨Z385,Z6140,Z385,Z385⟩,⟨(R u84 Z1450 84),(R (R Z7303 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2555 113),(R (R Z4162 u14 14) u42 42)⟩,⟨⟨(R u108 Z595 108),(R (R Z6334 u16 16) u80 80),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7477 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2933 113),(R Z4674 u48 48)⟩,⟨⟨(R u84 Z1027 84),Z6534,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1954,Z3328,(R (R Z5299 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5422 u38 38),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1032 84),Z6548,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1969,Z3357⟩,⟨⟨(R Z166 u20 20),Z5988,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1233 84),Z6831,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u124 (R u108 Z2288 108) 124),Z3767⟩,⟨⟨Z395,Z6156,Z395,Z395⟩,⟨(R u84 Z1456 84),Z7323,(R u84 Z1456 84),(R u84 Z1456 84)⟩,Z2575,Z4202⟩,⟨⟨(R u108 Z611 108),(R (R Z6344 u16 16) u80 80),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1655 u80 80),(R (R Z7484 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2970 u42 42) u60 60),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5554 u38 38) u48 48),Z35,Z35⟩,⟨Z1102,Z6592,Z1102,Z1102⟩,(R u103 Z2022 103),Z3489⟩,⟨⟨(R Z268 u14 14),Z6034,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1345,(R (R Z6935 u16 16) u80 80),Z1345,Z1345⟩,(R u109 (R u103 Z2422 103) 109),Z3848⟩,⟨⟨Z496,Z6210,Z496,Z496⟩,⟨(R u93 Z1493 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2614 113),(R Z4334 u38 38)⟩,⟨⟨(R Z772 u80 80),Z6392,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1756,Z7689,Z1756,Z1756⟩,Z3044,(R (R (R Z4894 u48 48) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5694 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1145,Z6662,Z1145,Z1145⟩,Z2133,Z3546⟩,⟨⟨Z302,Z6070,Z302,Z302⟩,⟨Z1375,(R (R Z7074 u16 16) u80 80),Z1375,Z1375⟩,(R u113 Z2510 113),Z3886⟩,⟨⟨Z519,Z6258,Z519,Z519⟩,⟨(R u93 Z1531 93),(R (R Z7429 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2682 49),(R Z4450 u48 48)⟩,⟨⟨(R u84 Z920 84),Z6436,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1825,(R u124 (R u108 Z3097 108) 124),(R (R Z5017 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5813 u38 38) u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,Z6766,Z1190,Z1190⟩,(R u108 Z2224 108),Z3616⟩,⟨⟨Z359,Z6114,Z359,Z359⟩,⟨Z1416,Z7240,Z1416,Z1416⟩,(R u49 Z2528 49),(R Z4086 u38 38)⟩,⟨⟨Z564,(R (R Z6308 u16 16) u80 80),Z564,Z564⟩,⟨(R u93 Z1582 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2810 u39 39) u56 56),Z4568⟩,⟨⟨(R u84 Z1016 84),Z6498,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1856,Z3263,(R (R (R (R Z5183 u14 14) u48 48) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5439 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1036 84),Z6556,(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R Z1975 u110 110),Z3385⟩,⟨⟨(R u84 Z183 84),Z5996,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1251 u120 120),Z6840,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u109 Z2321 109),Z3797⟩,⟨⟨(R Z405 u80 80),(R (R Z6174 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1473 29),Z7344,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2579 49),(R Z4226 u42 42)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6354,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2999,Z4773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5580 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,Z6606,Z1113,Z1113⟩,(R u103 Z2027 103),Z3496⟩,⟨⟨Z283,(R (R Z6044 u16 16) u80 80),Z283,Z283⟩,⟨Z1354,(R (R Z6941 u16 16) u80 80),Z1354,Z1354⟩,(R u108 Z2467 108),Z3857⟩,⟨⟨Z502,Z6220,Z502,Z502⟩,⟨(R u93 Z1497 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2626,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z830,Z6408,Z830,Z830⟩,⟨Z1762,(R Z7722 u64 64),Z1762,Z1762⟩,(R u124 Z3083 124),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5720 u38 38) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z6676,Z1154,Z1154⟩,Z2171,Z3574⟩,⟨⟨Z331,Z6082,Z331,Z331⟩,⟨Z1394,(R (R Z7080 u16 16) u80 80),Z1394,Z1394⟩,(R u113 Z2514 113),Z3991⟩,⟨⟨Z536,Z6272,Z536,Z536⟩,⟨(R u29 Z1554 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2734,Z4476⟩,⟨⟨(R u84 Z925 84),Z6452,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1834,(R u109 (R u93 Z3150 93) 109),(R (R (R Z5047 u48 48) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5859 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,Z6773,Z1197,Z1197⟩,Z2235,Z3635⟩,⟨⟨Z366,Z6124,Z366,Z366⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7293 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u49 Z2532 49),(R Z4130 u14 14)⟩,⟨⟨Z573,(R (R Z6316 u16 16) u80 80),Z573,Z573⟩,⟨(R u93 Z1592 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u103 Z2830 103),(R (R Z4594 u38 38) u42 42)⟩,⟨⟨(R u84 Z1020 84),Z6516,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1860,(R (R Z3314 u120 120) u126 126),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5459 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1040 84),Z6570,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u103 Z2008 103),Z3427⟩,⟨⟨Z194,Z6010,Z194,Z194⟩,⟨(R u93 Z1286 93),Z6850,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2326 109),Z3811⟩,⟨⟨(R u65 Z446 65),Z6184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z7371,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2590 49),Z4314⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6362,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z3026 124),Z4814⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5604 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z6616,Z1127,Z1127⟩,(R u103 Z2057 103),Z3503⟩,⟨⟨Z290,Z6054,Z290,Z290⟩,⟨Z1358,Z6951,Z1358,Z1358⟩,(R u49 Z2491 49),Z3874⟩,⟨⟨Z507,(R (R Z6234 u16 16) u80 80),Z507,Z507⟩,⟨(R u29 Z1501 29),(R (R Z7420 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2651 u20 20) u56 56),Z4384⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6416,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z7746,Z1789,Z1789⟩,(R u124 (R u108 Z3088 108) 124),(R Z4974 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5746 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z6696,Z1167,Z1167⟩,Z2182,Z3585⟩,⟨⟨(R u103 Z341 103),Z6092,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1407,(R (R Z7190 u16 16) u80 80),Z1407,Z1407⟩,(R u113 Z2518 113),Z4012⟩,⟨⟨Z548,Z6288,Z548,Z548⟩,⟨(R u29 Z1564 29),(R (R Z7441 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4499 u56 56) u120 120)⟩,⟨⟨(R Z957 u20 20),Z6464,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1847,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5093 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5960,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,(R (R Z6784 u16 16) u80 80),Z1203,Z1203⟩,(R u108 Z2275 108),Z3649⟩,⟨⟨Z380,Z6134,Z380,Z380⟩,⟨(R u124 Z1446 124),(R (R Z7298 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2552 113),(R Z4152 u14 14)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z6328 u16 16) u80 80),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1606,(R (R Z7466 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2895 49),(R (R (R Z4608 u38 38) u56 56) u120 120)⟩,⟨⟨(R u84 Z1024 84),Z6524,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u109 Z1906 109),Z3324,(R (R (R Z5281 u38 38) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5527 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z6582,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 Z2013 103),Z3463⟩,⟨⟨(R u65 Z232 65),Z6020,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,(R (R Z6886 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2412 109),Z3823⟩,⟨⟨(R Z480 u14 14),Z6198,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1489 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2604 113),Z4322⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6382,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1736 u42 42),(R Z7642 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u124 Z3032 124),(R Z4859 u38 38)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5658 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,Z6654,Z1137,Z1137⟩,Z2071,Z3536⟩,⟨⟨Z295,Z6062,Z295,Z295⟩,⟨Z1368,(R (R Z7070 u16 16) u80 80),Z1368,Z1368⟩,(R u113 Z2506 113),Z3880⟩,⟨⟨Z511,Z6248,Z511,Z511⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7424 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u124 (R u84 Z2663 84) 124),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z900,Z6428,Z900,Z900⟩,Z1819,(R u124 (R u108 Z3092 108) 124),Z4985⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1180,Z6755,Z1180,Z1180⟩,(R u108 Z2217 108),Z3594⟩,⟨⟨Z353,Z6106,Z353,Z353⟩,⟨Z1411,(R (R Z7199 u16 16) u80 80),Z1411,Z1411⟩,(R u49 Z2523 49),Z4062⟩,⟨⟨Z560,(R (R Z6300 u16 16) u80 80),Z560,Z560⟩,⟨(R u29 Z1568 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2785 u126 126),(R Z4534 u48 48)⟩,⟨⟨(R u84 Z967 84),Z6484,(R u84 Z967 84),(R u84 Z967 84)⟩,(R u108 Z1852 108),Z3255,(R (R Z5148 u14 14) u38 38)⟩⟩,⟨⟨⟨Z159,(R (R Z5972 u16 16) u80 80),Z159,Z159⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u124 (R u108 Z2282 108) 124),Z3696⟩,⟨⟨Z386,Z6146,Z386,Z386⟩,⟨(R u124 Z1452 124),(R (R Z7304 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2556 113),(R (R (R Z4174 u14 14) u56 56) u120 120)⟩,⟨⟨Z599,(R (R Z6336 u16 16) u80 80),Z599,Z599⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2934 113),(R (R (R Z4694 u48 48) u56 56) u120 120)⟩,⟨⟨(R u84 Z1028 84),Z6536,(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z1957,Z3339,Z5302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20544 ok20544)
