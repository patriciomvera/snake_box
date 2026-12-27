import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s36991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121032761) (lf 8781442902787499622436) (lf 57349)) (node (lf 14832345229) (lf 11678277678) (lf 14832345229) (lf 14832345229)) (node (lf 2056347) (lf 139652204838996) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 138005084799064) (lf 6510321749) (lf 6510321749))) (node (node (lf 1188959098322862084) (lf 3514795) (lf 882802289893998640) (lf 1188959098322862084)) (node (lf 12416589991) (lf 1008922877850550356) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 828747552983023628) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 9076680864566774104072) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 3408183) (lf 9076861041537218084932) (lf 9961448981879698046982)) (node (lf 26941189316623) (lf 7896026204447548293148) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 1130500273559961622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 666610814874189838) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645083369476) (lf 3359091) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 100067235512366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1130533260654116912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320629) (lf 8560172037099036901396) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1335435) (lf 1007723) (lf 1071946878650204196) (lf 1335435)) (node (lf 1843359) (lf 13087719478) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 9298276015816687157320) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1108015258960576620) (lf 14832803997) (lf 14832803997))) (node (node (lf 1138699) (lf 3408145) (lf 1062946276331159600) (lf 1138699)) (node (lf 828759099600830600) (lf 7379400270195359711248) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 1107970729880502284) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1107960283043397640) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854093) (lf 3260741) (lf 1108015258624950342) (lf 26939175854093)) (node (lf 105015240155279) (lf 9298113862040845713436) (lf 105015240155279) (lf 105015240155279)) (node (lf 130856783528078) (lf 882795697320525860) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718443) (lf 8781442890692871716878) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327059) (lf 3408255) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 8265060175009817395246) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1130534360702631992) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150688575524852891828) (lf 6493992586751244533782) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 9463472261) (lf 2089087) (lf 9002803832771928522790) (lf 9463472261)) (node (lf 55528894341157) (lf 14227767363) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 1130494775062216712) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 7231790284410349322248) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932933) (lf 3522845) (lf 1071957873766481976) (lf 42333143932933)) (node (lf 15772016811) (lf 9150395787665754980368) (lf 15772016811) (lf 15772016811)) (node (lf 5167996939) (lf 85221681332238) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 6789194529629104635916) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316511015053) (lf 3244369) (lf 1099008059235991640) (lf 97316511015053)) (node (lf 3288702993) (lf 9150593953745941037086) (lf 3288702993) (lf 3288702993)) (node (lf 15101206729) (lf 91269867552806) (lf 15101206729) (lf 15101206729)) (node (lf 7449747505) (lf 1071934784022298638) (lf 7449747505) (lf 7449747505))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 14429905047) (lf 14429905047)) (node (lf 171527639580724) (lf 9298276004821570879540) (lf 171527639580724) (lf 171527639580724)) (node (lf 66526963769417) (lf 1130537660042870852) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672183) (lf 828744799506333718) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1543626759) (lf 8389599329) (lf 1107976775717666854) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 17046683715) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 1130533257969762312) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 7674638242969750470664) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3260711) (lf 1044942872669372484) (lf 112711552835717)) (node (lf 97318390243469) (lf 9298077826646756917264) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1130511268542185492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 936825693676290060) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 828759096714264624) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 747678906701889556) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 10940039198) (lf 237595) (lf 237595)) (node (lf 417835) (lf 116561655005256) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 114359611883600) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 936831191771381782) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 548871) (lf 136905775554745) (lf 828752496087728164) (lf 548871)) (node (lf 8117414155484147122316) (lf 918841538044854318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 139652339056726) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1071984265065775208) (lf 6241820749) (lf 6241820749))) (node (node (lf 1188989885118226438) (lf 3227913) (lf 936845484885590064) (lf 1188989885118226438)) (node (lf 15637880999) (lf 1008923977362178134) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 137998105100300) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1062924286098456584) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3277113) (lf 1071971067906097222) (lf 9731956871)) (node (lf 61026049810471) (lf 117658213859356) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730827) (lf 137998776188950) (lf 16040730827) (lf 16040730827)) (node (lf 139104127393965) (lf 738668408912248846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 3309943) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 9297978763947629002798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130537658700693552) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 1044916484390305812) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 7158066364012550996100) (lf 2056427) (lf 8707800041680603316260) (lf 7158066364012550996100)) (node (lf 1843345) (lf 1116999922186387510) (lf 1843345) (lf 1843345)) (node (lf 4228243487) (lf 9298276018015710412876) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 1108016360619688046) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 11476770955) (lf 3358995) (lf 9003056039848619868208) (lf 11476770955)) (node (lf 1044936280432230536) (lf 6420241635954756255760) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333745161) (lf 698140415144149006) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 639588117598289932) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398543) (lf 3211591) (lf 1071971067906162768) (lf 44533509398543)) (node (lf 131404458746023) (lf 98966650126366) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 1130517866685792292) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 7674674275065304383502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 107212047671312) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 9372080992216517935150) (lf 135801968418967) (lf 135801968418967)) (node (lf 135254360342678) (lf 107760394485828) (lf 135254360342678) (lf 135254360342678)) (node (lf 69827109511255) (lf 9076536757075279380502) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 10000375941) (lf 140203773386943) (lf 8707691956389057855526) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 14362894422) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 1130504670667014152) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 7231799291609604079624) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3473695) (lf 8560226100085774745656) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 109960827043856) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 1062934733740933134) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 8707655913298387664908) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059465) (lf 3359063) (lf 9076870070726705397868) (lf 114908697059465)) (node (lf 11879702673) (lf 7822203208151649861676) (lf 11879702673) (lf 11879702673)) (node (lf 114912724066449) (lf 91269867700262) (lf 114912724066449) (lf 114912724066449)) (node (lf 892977) (lf 1044913185855569934) (lf 892977) (lf 892977))) (node (node (lf 7896026205551422750854) (lf 774708756574732316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 116560447045686) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987498056) (lf 138002668585030) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310421719) (lf 882787995034877974) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4764917767) (lf 3162371) (lf 1107976775717814310) (lf 4764917767)) (node (lf 11745419399) (lf 918844288233209928) (lf 11745419399) (lf 11745419399)) (node (lf 117111747289221) (lf 1130537656016338952) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 8781442887394336833544) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3391789) (lf 1107993268392083524) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 8264852999531353325596) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 137998642118676) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 936825694213242892) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 96767425691696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415221) (lf 792714902975676436) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 138551887888456) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1062963871671484496) (lf 1810587) (lf 1810587)) (node (lf 8121147481) (lf 9076843001849941131286) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 1204357) (lf 1121531563521933496) (lf 882795691616272420) (lf 1204357)) (node (lf 10551960982613777399830) (lf 819754099167117364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 138555109113976) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1108013062084804712) (lf 6241755165) (lf 6241755165))) (node (node (lf 9731907717) (lf 3178765) (lf 1071953475719970864) (lf 9731907717)) (node (lf 15637815461) (lf 1117015865977405536) (lf 15637815461) (lf 15637815461)) (node (lf 57730333745223) (lf 76974069055500) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 936823495189987336) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222795) (lf 3440955) (lf 130849266401350) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 139648446742556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730767) (lf 1062934734277804054) (lf 16040730767) (lf 16040730767)) (node (lf 1135037413930401964) (lf 747675608167006222) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147925125) (lf 3375485) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1130511270958104632) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641074869) (lf 936830092259754004) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 2483101701) (lf 114852565098911132447113276) (lf 1044925280483475492) (lf 2483101701)) (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 129752774959212) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 7231754255613330292744) (lf 8523604055) (lf 8523604055))) (node (node (lf 1155085) (lf 3293461) (lf 882806687940509752) (lf 1155085)) (node (lf 3020251147) (lf 7379472327789397770256) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035209) (lf 792711602964226062) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 7231790286609372577804) (lf 7986815079) (lf 7986815079))) (node (node (lf 44533509398537) (lf 3342663) (lf 9003056057440805912656) (lf 44533509398537)) (node (lf 8781442908838841073806) (lf 116558836432926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223433) (lf 1071946881670430756) (lf 6510223433) (lf 6510223433)) (node (lf 7449976937) (lf 882783596988366862) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546515) (lf 878297594512916496) (lf 10671546515) (lf 10671546515)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 107760394633284) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975031351) (lf 6789194535126662774806) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221666949) (lf 1148555359906676926) (lf 8560172046994641551398) (lf 13221666949)) (node (lf 12148056197) (lf 15033983072) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 137997836664840) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305041) (lf 7231862342004387381256) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479093899) (lf 3195173) (lf 1044936275599753272) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 123154966773776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1130537656418992142) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 828739301948194828) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 3178841) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1062940781927301158) (lf 5839167571) (lf 5839167571)) (node (lf 7047094321) (lf 9076861011850404134926) (lf 7047094321) (lf 7047094321))) (node (node (lf 1515671) (lf 10940022812) (lf 1515671) (lf 1515671)) (node (lf 16711622839) (lf 139650191573046) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 138004279394374) (lf 761931) (lf 761931)) (node (lf 140204310323383) (lf 8707745990788493377558) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 7674674293757002055728) (lf 11208302727)) (node (lf 15503515783) (lf 1135017070347386952) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 698139315498287116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 8707691939896383438856) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3408175) (lf 9002947964452679057476) (lf 1171471)) (node (lf 130304812884109) (lf 7895981168451274506268) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 1071941933398343700) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 1044912086343942156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 7822338316140471222316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 1130517867491098672) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329300533) (lf 7231952420594004721684) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 33537050976269) (lf 11543273516) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564843) (lf 123158993305676) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1098992668690514000) (lf 1826971) (lf 1826971)) (node (lf 66528440164409) (lf 7674593222366639472676) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1204359) (lf 136905574121656) (lf 936838887815823396) (lf 1204359)) (node (lf 14966579343) (lf 1008905283517022260) (lf 14966579343) (lf 14966579343)) (node (lf 12684992669) (lf 8265060189303468556360) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 1099008061853302892) (lf 16980386013) (lf 16980386013))) (node (node (lf 1187977) (lf 3162383) (lf 8560226095687728234544) (lf 1187977)) (node (lf 12416589961) (lf 1144050657881211000) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 1130533258238197772) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1044909887320686600) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745353871) (lf 3547567) (lf 1071984262045827142) (lf 11745353871)) (node (lf 97318524510351) (lf 9371846795140289593372) (lf 97318524510351) (lf 97318524510351)) (node (lf 122059750981774) (lf 747687708499165220) (lf 122059750981774) (lf 122059750981774)) (node (lf 7449960495) (lf 792711604440793102) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136348821) (lf 3506557) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 138550143057966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 1130531062167699512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 1098959680724205588) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 1139548161054703804) (lf 9076861023945032040484) (lf 4630618117)) (node (lf 1400995) (lf 13691543628) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 698140414741495816) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 6493893499862860808200) (lf 1843423) (lf 1843423))) (node (node (lf 42333143932939) (lf 3391773) (lf 936849882932101176) (lf 42333143932939)) (node (lf 11745468587) (lf 7895990169053459496976) (lf 11745468587) (lf 11745468587)) (node (lf 127556839309448) (lf 882790748645785614) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449927751) (lf 675616915825278988) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457605750792) (lf 3391821) (lf 1062977062656868440) (lf 10035389090457605750792)) (node (lf 1450033) (lf 138549069316126) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 1130500274633703462) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449944145) (lf 936826793187917838) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282224791) (lf 900799095143424016) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 139650057355316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 1062957274601717828) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775538391) (lf 792716003695263766) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1006706695) (lf 1040505) (lf 1044926379994955814) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 16912769148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 137997836812296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827459) (lf 6494001586253917896712) (lf 827459) (lf 827459))) (node (node (lf 112710479126669) (lf 3326245) (lf 9003056044246666379320) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 7527172381168909221904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 792714906532446228) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016103) (lf 882782497476739084) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940553) (lf 3391835) (lf 14026940553) (lf 14026940553)) (node (lf 16308936883) (lf 109962706092076) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (node (lf 111830139851395719213236274) (lf 7674584206371291693076) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12416360585) (lf 918823944650850332) (lf 12416360585) (lf 12416360585)) (node (lf 16711622837) (lf 9371909859828724056118) (lf 16711622837) (lf 16711622837)) (node (lf 680011) (lf 138004682096710) (lf 680011) (lf 680011)) (node (lf 9372063017957968363702) (lf 1044917583901933590) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 747680011046158471) (lf 3326211) (lf 9002839867066505691184) (lf 747680011046158471)) (node (lf 11879637157) (lf 1008918479804039244) (lf 11879637157) (lf 11879637157)) (node (lf 12027664485213765386246) (lf 747682759690207244) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 8560172030501967134728) (lf 1925283) (lf 1925283))) (node (node (lf 25839664226311) (lf 3391797) (lf 1098986069003272260) (lf 25839664226311)) (node (lf 8707709976289488486540) (lf 7895990175650529263644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 738675561106538518) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1107962482066653196) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465157) (lf 3162479) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 9372080991117006307372) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1044931878828441648) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434528969722038816768052) (lf 9002839851673342902292) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164998020038606860) (lf 918828892922937388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 117661971955796) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 129752774836312) (lf 2056395) (lf 2056395)) (node (lf 66528306077785) (lf 792723699068698660) (lf 66528306077785) (lf 66528306077785)))))) (node (node (node (node (node (lf 155653) (lf 8120901689) (lf 9002803831672416895012) (lf 155653)) (node (lf 14832607389) (lf 11677491246) (lf 14832607389) (lf 14832607389)) (node (lf 9224227824150015983770) (lf 123159664394326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 138005219033176) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205138888510980100) (lf 3547567) (lf 8560172052492199690288) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 1117009268907638868) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 882790748511567884) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 936823494653034504) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387275) (lf 3424567) (lf 114355115524166) (lf 96216999387275)) (node (lf 61026184060967) (lf 109961632350236) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 1130504671606538262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 6493929531958414721038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537312403) (lf 3195253) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 7896026214343152943150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1071953478740197424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 8707745989688981749780) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597579) (lf 2072827) (lf 1107975676206039076) (lf 1597579)) (node (lf 1286289) (lf 900827140072210486) (lf 1286289) (lf 1286289)) (node (lf 4228309039) (lf 9372062992111659581512) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130538762238869612) (lf 16980353229) (lf 16980353229))) (node (node (lf 1006739467) (lf 3457297) (lf 1071953475720118320) (lf 1006739467)) (node (lf 1044936280432230564) (lf 9150287701274697891856) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333810761) (lf 1130538755796418572) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 3293509) (lf 1108016358136594502) (lf 44531361898509)) (node (lf 131403519221903) (lf 9150548916650155622428) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 90170355925028) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 9002803819577788989454) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836371475) (lf 3441023) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 8265096203806836424750) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254830145746) (lf 1130537659237564472) (lf 135254830145746) (lf 135254830145746)) (node (lf 9298262528114529304756) (lf 738672806958759958) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 8523800687) (lf 9076590809066900946982) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 14228676692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 614467) (lf 792718755695558664) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 666607517547266056) (lf 2089183) (lf 2089183))) (node (node (lf 42334217805837) (lf 3359007) (lf 1098979471933358136) (lf 42334217805837)) (node (lf 15771984011) (lf 100065222246416) (lf 15771984011) (lf 15771984011)) (node (lf 12175328511995280900106) (lf 137998239465486) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040927463) (lf 792710504929165324) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 3391829) (lf 1108015258624950360) (lf 114908697059469)) (node (lf 1369121227842879504) (lf 9371954882630858309662) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027399313) (lf 137999849930790) (lf 14027399313) (lf 14027399313)) (node (lf 893033) (lf 1107963581578133518) (lf 893033) (lf 893033))) (node (node (lf 100615985488019) (lf 1008895936393117712) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405189058262908980) (lf 9372062981116543303732) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691792317210438565960) (lf 1107993270875504708) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775440087) (lf 7674674279463350894614) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 2617368583) (lf 1024097) (lf 936839987864404006) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 17047249022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 1071941932593037320) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 792708307113869320) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 3309863) (lf 1062957271447289924) (lf 112711552966797)) (node (lf 130304007577765) (lf 9150539902853831098384) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 85222083837972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016073) (lf 76971720097804) (lf 16712016073) (lf 16712016073))) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 136350985551916) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1130504673351368752) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 747678907909849108) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 10603749406) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 117661166649416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 138002668650576) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 1044917583902081046) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775456441) (lf 7674674287159932289060) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 1008901980485435427) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 136354475212896) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1130534363923857512) (lf 8389369941) (lf 8389369941))) (node (node (lf 1188989885118226436) (lf 3260681) (lf 96762929397808) (lf 1188989885118226436)) (node (lf 15637733513) (lf 1117010368419266646) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 936833944040112140) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 1071931485487415304) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745239183) (lf 3309881) (lf 1107999865461932102) (lf 11745239183)) (node (lf 34637770711055) (lf 123155772080156) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415695) (lf 137998776336406) (lf 14027415695) (lf 14027415695)) (node (lf 1135037413930598604) (lf 7674584203072756809742) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537312389) (lf 3449251) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 9371765740242601426990) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1107982275759226928) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028021) (lf 1062930883168223252) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1089541) (lf 2072701) (lf 8781587017975575740452) (lf 1089541)) (node (lf 123155906789520) (lf 1135014320695902262) (lf 123155906789520) (lf 123155906789520)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 3424531) (lf 9076861030542101807152) (lf 11476787339)) (node (lf 1044936280432214152) (lf 6641602564839673528336) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035269) (lf 738675560569667598) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 7674485122781442850828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175837705) (lf 3227975) (lf 1098992666073038928) (lf 26939175837705)) (node (lf 131403384938639) (lf 7896026205547059920926) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 90170356072484) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 828740402667782158) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 774708755769425936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 109963242962996) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830145686) (lf 138001863196740) (lf 135254830145686) (lf 135254830145686)) (node (lf 69827109511223) (lf 6494001593950499291158) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 11074117765) (lf 1148555360443678942) (lf 882796791127900198) (lf 11074117765)) (node (lf 12148121765) (lf 15033172003) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (node (lf 6510288977) (lf 675614715594063880) (lf 6510288977) (lf 6510288977))) (node (node (lf 95117487743115) (lf 3490079) (lf 8707800052675719594040) (lf 95117487743115)) (node (lf 59926672416781) (lf 112159850332176) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 1071941932995690510) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 8781442889593360089100) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456911) (lf 3408215) (lf 9076897092324469669996) (lf 11879456911)) (node (lf 11879686289) (lf 7895990184446622285868) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 137999850078246) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315529777) (lf 1062927584633487374) (lf 7315529777) (lf 7315529777))) (node (node (lf 1237141) (lf 878296495806578716) (lf 1237141) (lf 1237141)) (node (lf 12416639157) (lf 123157516910646) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987481672) (lf 10402594886) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140204310421687) (lf 7674728322658879438870) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 9076861025044543668262) (lf 4765048839)) (node (lf 15503581351) (lf 954873085252239432) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 1107970729612066824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 9076590792574226530312) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582794) (lf 3457325) (lf 936856480538820676) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 94568469331996) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1044920335634071572) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 8560226075896518934540) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3162467) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 7822320301741961707564) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 138000521019440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 7674638249566820237332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 139651399532616) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130533262801600592) (lf 1827027) (lf 1827027)) (node (lf 8121147449) (lf 9076861016248450646038) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1335429) (lf 136905708437688) (lf 7674728330355460833316) (lf 1335429)) (node (lf 10551960982613777399822) (lf 12080930868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 139654620758136) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1130538761970434152) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731907717) (lf 3195149) (lf 1098975073886847024) (lf 9731907717)) (node (lf 12416491657) (lf 1135030264486920288) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964745) (lf 1044920335097200652) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 8560226073697495678984) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3473723) (lf 134148203937862) (lf 96217938911367)) (node (lf 91277957880799342247591950) (lf 7527172387765978988572) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040681615) (lf 1071941933532561430) (lf 16040681615) (lf 16040681615)) (node (lf 9298226494919463764140) (lf 7674593210272011567118) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408773) (lf 3391869) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 47834326425623) (lf 101165472202808) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 9002947938064399990804) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 139104664527069) (lf 1062939679261392932) (lf 4630585349)) (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 698134917183275016) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 630578719320277000) (lf 6376054815) (lf 6376054815))) (node (node (lf 15944059559947) (lf 3277079) (lf 8560172056890246201400) (lf 15944059559947)) (node (lf 7181017131) (lf 9150359758868735950864) (lf 7181017131) (lf 7181017131)) (node (lf 127557309112516) (lf 792718756098211854) (lf 127557309112516) (lf 127557309112516)) (node (lf 7047274567) (lf 8707529812508821061644) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035244958226898321416) (lf 3244363) (lf 9076843033735778336848) (lf 10035244958226898321416)) (node (lf 8781505959783715651726) (lf 117658348077086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750363153) (lf 1098968479434702884) (lf 53331750363153) (lf 53331750363153)) (node (lf 909421) (lf 7674728318260832927758) (lf 909421) (lf 909421))) (node (node (lf 12282159251) (lf 10939924496) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 123157382692916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 138001863344196) (lf 66526426882133) (lf 66526426882133)) (node (lf 113039213253971786519593046) (lf 7231916392896497319958) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 13221798021) (lf 9408965512754617893054) (lf 8707745999584586399782) (lf 13221798021)) (node (lf 15369412773) (lf 16644333688) (lf 15369412773) (lf 15369412773)) (node (lf 42336097181701) (lf 936833943771676680) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709958095056) (lf 7674584199774221926408) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552835723) (lf 3227941) (lf 1062950674377670712) (lf 112711552835723)) (node (lf 90673421238059478307651620) (lf 136349106503696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 738675560972320788) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121032777) (lf 828739303156154380) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879456909) (lf 3211609) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 100067101294636) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (node (lf 663601) (lf 6493929535256949604372) (lf 663601) (lf 663601))) (node (node (lf 12416376969) (lf 10469531676) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 7896125297933001785398) (lf 16711622839) (lf 16711622839)) (node (lf 1007709) (lf 129752774836294) (lf 1007709) (lf 1007709)) (node (lf 140204310192311) (lf 9076680872263355498518) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 828759094365454384) (lf 10134610055)) (node (lf 100617059360903) (lf 1144024269602144328) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 882780298453483528) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204107) (lf 3457327) (lf 1044942872669519940) (lf 17043571204107)) (node (lf 6936768500368374268044) (lf 9150359765465805717532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 1130534358286712852) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1062926485121859596) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 9150503889449974857772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 96767425839152) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 7674674278363839266836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020865789331144716) (lf 13087637548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 136353133035596) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1130538760359821392) (lf 1728715) (lf 1728715)) (node (lf 8121131113) (lf 747687704002871332) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1335431) (lf 1024123) (lf 90165859631140) (lf 1335431)) (node (lf 8191210140077751713934) (lf 1008913530995081268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 9150539933640156676168) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 1130537662727225452) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490069641) (lf 3211535) (lf 8707800048277673082928) (lf 13490069641)) (node (lf 15637881009) (lf 1144052856904466556) (lf 15637881009) (lf 15637881009)) (node (lf 44535120437257) (lf 1071941932861472780) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1062924286098604040) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3178821) (lf 1099005860212703302) (lf 6420178585566483398790)) (node (lf 131403519221931) (lf 9150503880653881835548) (lf 131403519221931) (lf 131403519221931)) (node (lf 130855844003982) (lf 792723704772952100) (lf 130855844003982) (lf 130855844003982)) (node (lf 8523735143) (lf 792711605648752654) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283269) (lf 3539325) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 139649654702126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 1062950677531951160) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298276040563618513108) (lf 1107966880113164308) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2483200005) (lf 1139548161054572732) (lf 6789194543922755797030) (lf 2483200005)) (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 1144019320927797406) (lf 1130485978969063432) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114603743) (lf 7231763262812585050120) (lf 17114603743) (lf 17114603743))) (node (node (lf 24740957921293) (lf 3440925) (lf 101160975908920) (lf 24740957921293)) (node (lf 11611234443) (lf 98965710602256) (lf 11611234443) (lf 11611234443)) (node (lf 127557309112456) (lf 85221681184782) (lf 127557309112456) (lf 127557309112456)) (node (lf 7449927719) (lf 7674584201973245181964) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605734408) (lf 3457357) (lf 1071984262045827160) (lf 10035389090457605734408)) (node (lf 26941189365777) (lf 139648580960286) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027432137) (lf 1130504672680280102) (lf 14027432137) (lf 14027432137)) (node (lf 7449944113) (lf 78071231725582) (lf 7449944113) (lf 7449944113))) (node (node (lf 14429708439) (lf 900809545336029200) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 7527172400960118521908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1130533261996294212) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775538359) (lf 8707655918795945803798) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1543577607) (lf 8523817057) (lf 1062940778772873254) (lf 1543577607)) (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1044920334828765192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 747672309632122888) (lf 827427) (lf 827427))) (node (node (lf 112711552868493) (lf 3162407) (lf 9076861034940148318264) (lf 112711552868493)) (node (lf 97318390292621) (lf 7822320286348798918672) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1130500273425743892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 7674728317161321299980) (lf 15638257865) (lf 15638257865))) (node (node (lf 114910844559497) (lf 3440987) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 112161729380396) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1107976778201088038) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 8707601874500905631764) (lf 16577896691) (lf 16577896691))) (node (node (lf 1515657) (lf 918841536836894748) (lf 1515657) (lf 1515657)) (node (lf 2039993) (lf 9150593966940080570422) (lf 2039993) (lf 2039993)) (node (lf 1007699) (lf 134150821412934) (lf 1007699) (lf 1007699)) (node (lf 9372063017957968232630) (lf 1062931982679851030) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1122313) (lf 3350935) (lf 9076626843361478115376) (lf 1122313)) (node (lf 12416508069) (lf 1135019269370642508) (lf 12416508069) (lf 12416508069)) (node (lf 12027736542807803314182) (lf 1130494775330652172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3424565) (lf 1107993268392230980) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 98966515908636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 747682760361295894) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 8707908114877520871436) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 98967723868206) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 1130531061630828592) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187076642734132) (lf 882786895523250196) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85837127663780156267462668) (lf 918841537910636588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 123159530176596) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 138004547862616) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 7674638258362913259556) (lf 66528306077753) (lf 66528306077753)))))) (node (node (node (node (node (lf 155655) (lf 66527500640313) (lf 9076590807967389319204) (lf 155655)) (node (lf 103914386137229) (lf 900827139535339566) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1062977065811017832) (lf 8389402717) (lf 8389402717))) (node (node (lf 9740205138888510980100) (lf 3178761) (lf 8707746005082144538672) (lf 9740205138888510980100)) (node (lf 15637815463) (lf 1135023667417153620) (lf 15637815463) (lf 15637815463)) (node (lf 48933166964805) (lf 1130511268005314572) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 74772696842248) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956875) (lf 3178809) (lf 1044949469739221062) (lf 9731956875)) (node (lf 61026184060943) (lf 112160655638556) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 1130511268676403222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 675618014128947214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925139) (lf 3277173) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 8264961095818015064110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1130534360165761072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 936830091722801172) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1335443) (lf 2089211) (lf 936838888352776228) (lf 1335443)) (node (lf 1843357) (lf 963877534855512118) (lf 1843357) (lf 1843357)) (node (lf 4228309023) (lf 8265096220299510841420) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1099009161364930670) (lf 14832738461) (lf 14832738461))) (node (node (lf 5033287691) (lf 3490065) (lf 1098975073886994480) (lf 5033287691)) (node (lf 1044931881714614408) (lf 86871082516496) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933703852041) (lf 698139315632504846) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 3342661) (lf 1044949469739286608) (lf 26939175854089)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 137999715713060) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 9076590795872761413646) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650327047) (lf 3506559) (lf 30238650327047) (lf 30238650327047)) (node (lf 100617327796375) (lf 9298113871936450363438) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060220809366) (lf 1130538758749208632) (lf 122060220809366) (lf 122060220809366)) (node (lf 9298276040562678857908) (lf 7674584207470803320854) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 11074084997) (lf 115457101795695841518534718) (lf 828753595599355942) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 14362632278) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 680003) (lf 1130500272620437512) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 8707529810309797806088) (lf 1826975) (lf 1826975))) (node (node (lf 80999653353768227677749252) (lf 3408159) (lf 1107986671322316856) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7379517363785671557136) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 1044920335231418382) (lf 1679563) (lf 1679563)) (node (lf 16577798375) (lf 7674638245168773726220) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956873) (lf 3424597) (lf 1108019656671527000) (lf 9731956873)) (node (lf 11879702701) (lf 9298275992726942973982) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 936839992360697894) (lf 15101206673) (lf 15101206673)) (node (lf 7315726385) (lf 936826793724870670) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615985488007) (lf 1008885487811190800) (lf 100615985488007) (lf 100615985488007)) (node (lf 171531867463734) (lf 109963377180726) (lf 171531867463734) (lf 171531867463734)) (node (lf 12691900407449987498068) (lf 1130538759554515012) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775440055) (lf 828744800714293270) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4764852231) (lf 991329) (lf 1044926379995103270) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 918844280247222307) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 1130534357481406472) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 8560081958509419560968) (lf 1925349) (lf 1925349))) (node (node (lf 6346382602072256233604) (lf 3326247) (lf 1071964470836248644) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 9298275985030361579536) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 137998641971220) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 1044912086343794700) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 138550008840236) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 882802294390292528) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 6789194534027151147028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221203) (lf 13087522846) (lf 221203) (lf 221203)) (node (lf 1564861) (lf 123158724870216) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1044949473161969744) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 1062931982679998486) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1106053) (lf 136905641238713) (lf 828752497295687716) (lf 1106053)) (node (lf 10551816850382935736334) (lf 1008901984982138926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 138553498501216) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1099005862830047336) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907719) (lf 3293449) (lf 1044931877553094704) (lf 9731907719)) (node (lf 12416589989) (lf 1135024766928781398) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 1130517865075179532) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 1098953083654291464) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3359035) (lf 127550328864838) (lf 96217938911371)) (node (lf 61026049777679) (lf 136349911810076) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845521) (lf 1044920335768289302) (lf 16040845521) (lf 16040845521)) (node (lf 1135037413930598572) (lf 738668410120208398) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147990677) (lf 3187075) (lf 12147990677) (lf 12147990677)) (node (lf 31339772796967) (lf 109962840309806) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 1130538758212337712) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205973) (lf 1071938082557181972) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 872488965) (lf 8389566573) (lf 9002947946860493013028) (lf 872488965)) (node (lf 303139) (lf 1144021519950659638) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 9298276022413756923988) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 1130538762775740532) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624270987) (lf 3195157) (lf 882806686732550200) (lf 13624270987)) (node (lf 1400875) (lf 6715389541134645952528) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 747682759824424974) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 639588118806249484) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3260743) (lf 1107999865461997648) (lf 44531361882121)) (node (lf 7010555477762724118670) (lf 109961766567966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 1044925283906158628) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 8560117990604973473806) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777031044682629126) (lf 878296495001272336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 112162266251316) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 936856485035114564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440148023) (lf 7231871356900223533078) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13221601413) (lf 1148555360443678910) (lf 7674728331454972461094) (lf 13221601413)) (node (lf 11611185285) (lf 15033720928) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 675614716802023432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3522847) (lf 9002947957855609290808) (lf 112709673787531)) (node (lf 59927477723173) (lf 116557896908816) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663115) (lf 1130534357884059662) (lf 1663115) (lf 1663115)) (node (lf 16577781927) (lf 9002803818478277361676) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940559) (lf 3424599) (lf 14026940559) (lf 14026940559)) (node (lf 97318457409680) (lf 8264925065921484406828) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1044926383417786406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 860241) (lf 1071934784022446094) (lf 860241) (lf 860241))) (node (node (lf 10134659209) (lf 878297595318222876) (lf 10134659209) (lf 10134659209)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 16845045830) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 882787996242837526) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 9597689991) (lf 3195139) (lf 7231952435987167510576) (lf 9597689991)) (node (lf 12282290311) (lf 963880284506996808) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 1130538755527983112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 7674674271766769500168) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 3506477) (lf 8560226106682844512324) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 7379472334386467536924) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1130531059751780372) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 8707800028486463782924) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 7896107278036934131756) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 936845489918836784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 792714904183635988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 116561923440716) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1071971070926241872) (lf 1827019) (lf 1827019)) (node (lf 66528440295513) (lf 6494001601647080685604) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 1597573) (lf 1121531563521933496) (lf 882795692824231972) (lf 1597573)) (node (lf 10671546511) (lf 900827139937992756) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 139654889193596) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 1071986464089030764) (lf 15101305045) (lf 15101305045))) (node (node (lf 1122437) (lf 3244301) (lf 1107982273275805744) (lf 1122437)) (node (lf 15637880997) (lf 1144037463741677664) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 1130531059214909452) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 8707800026287440527368) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480967) (lf 3506491) (lf 135247849783366) (lf 10671480967)) (node (lf 91277957943850287122169870) (lf 7822320292945868685340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 1130534358420930582) (lf 16040845455) (lf 16040845455)) (node (lf 1135037413527748780) (lf 6789194530728616263694) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295670933) (lf 3416479) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508503) (lf 123156980039726) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 138001057890360) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664461493) (lf 1044916484390453268) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409392645) (lf 139104664527037) (lf 1071946878650351652) (lf 1409392645)) (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 698136016694919176) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 630578720528236552) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740152582155) (lf 3326231) (lf 8707746009480191049784) (lf 24740152582155)) (node (lf 3154468875) (lf 95667175669776) (lf 3154468875) (lf 3154468875)) (node (lf 114362699776136) (lf 792711607997562894) (lf 114362699776136) (lf 114362699776136)) (node (lf 7047274535) (lf 6493929530858903093260) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389073414974177288) (lf 3342667) (lf 9003074071839315427408) (lf 10035389073414974177288)) (node (lf 8781505959783715618958) (lf 123155906297886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 1107975678689460260) (lf 5436416017) (lf 5436416017)) (node (lf 7449976881) (lf 882783598196326414) (lf 7449976881) (lf 7449976881))) (node (node (lf 14429642899) (lf 9664225296) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 136351522422836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1044942876092203076) (lf 53332287348809) (lf 53332287348809)) (node (lf 113038991888536552793096246) (lf 792716002487304214) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 7231862348606289805445) (lf 8523849849) (lf 936839987327451174) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 16643981379) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 1130517864806744072) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 738665111585325064) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3260709) (lf 1071957873766629432) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 138548129792016) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1130494775867523092) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757368004680) (lf 8560117989505461846028) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14026940557) (lf 3277145) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 7379517379178834346028) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1071947981182058534) (lf 16309199059) (lf 16309199059)) (node (lf 13577299093589848621104) (lf 6493992585651732906004) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1220745) (lf 900809546141335580) (lf 1220745) (lf 1220745)) (node (lf 1515701) (lf 9150503894947532996662) (lf 1515701) (lf 1515701)) (node (lf 778323) (lf 138004547862598) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 936831191234428950) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 8560118009296671146032) (lf 11208351879)) (node (lf 127005875364007) (lf 963882483530252364) (lf 127005875364007) (lf 127005875364007)) (node (lf 47833655336967) (lf 698140415009931276) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891))) (node (node (lf 25839664226315) (lf 3506479) (lf 1062957271447437380) (lf 25839664226315)) (node (lf 8707709976289488486564) (lf 95667980976156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1098963531162615828) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 1071933684510818316) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004465171) (lf 3309929) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 9371864818334892130348) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 138000521166896) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582389300) (lf 828743701202665492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10478164980977407000588) (lf 900814494413422636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 138552156323916) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 127553751547992) (lf 2056403) (lf 2056403)) (node (lf 8121131097) (lf 6789194542823244169252) (lf 8121131097) (lf 8121131097))))) (node (node (node (node (lf 1597575) (lf 1040507) (lf 1044925280483328036) (lf 1597575)) (node (lf 1302685) (lf 12215148598) (lf 1302685) (lf 1302685)) (node (lf 16980091037) (lf 8265105225299742343240) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1108015258624950299) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490069641) (lf 3244303) (lf 9002947953457562779696) (lf 13490069641)) (node (lf 15637815433) (lf 6641530507245635469328) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745221) (lf 1098963530625744908) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 1071931485487562760) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3195205) (lf 1108013059601662022) (lf 1187857)) (node (lf 97318524477583) (lf 9298077833243826683932) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 1130500274499485732) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523735087) (lf 8560081961807954444302) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957683957892) (lf 3359103) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 7896107279136445759534) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 1130533261190987832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 9003074038853966594068) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630683653) (lf 1139548160517701820) (lf 792724798580326438) (lf 4630683653)) (node (lf 1351717) (lf 13691805772) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 738675560167014408) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 639585918575034376) (lf 1827031) (lf 1827031))) (node (node (lf 42333143965709) (lf 3473693) (lf 1044936275599605816) (lf 42333143965709)) (node (lf 15772000427) (lf 7379508356586416799760) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 137998239318030) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798663) (lf 8707601870102859120652) (lf 7986798663) (lf 7986798663))) (node (node (lf 79724190736521) (lf 3490125) (lf 1099005860212703320) (lf 79724190736521)) (node (lf 3288719405) (lf 7896107270340352737310) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 882796796832153638) (lf 15101206733) (lf 15101206733)) (node (lf 909393) (lf 1044913185855422478) (lf 909393) (lf 909393))) (node (node (lf 12282159239) (lf 900827137522073616) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 7822338320538517733428) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1071964473856475204) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204444672231) (lf 9076590800270807924758) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 2617319431) (lf 1040481) (lf 1071947978161831974) (lf 2617319431)) (node (lf 30239724199943) (lf 16913031292) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115941660810297348) (lf 1130531058946473992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 7231916385199915925512) (lf 942183) (lf 942183))) (node (node (lf 95118293049477) (lf 3211559) (lf 936856480001867844) (lf 95118293049477)) (node (lf 130304007577771) (lf 7896107262643771342864) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 1130504671472320532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 882782498684698636) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14027202705) (lf 3473755) (lf 14027202705) (lf 14027202705)) (node (lf 16308953267) (lf 116559775957036) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1130538757541249062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 8781388850795878055956) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165137297544) (lf 1008892084880957468) (lf 101165137297544) (lf 101165137297544)) (node (lf 499755) (lf 9371954895824997842998) (lf 499755) (lf 499755)) (node (lf 1007691) (lf 138005084799046) (lf 1007691) (lf 1007691)) (node (lf 9150697582724241866934) (lf 1071939182068809750) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 882802288686039088) (lf 40133315338247)) (node (lf 11208532105) (lf 1144026468625399884) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 792718755963994124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 8781532959386884407304) (lf 1990819) (lf 1990819))) (node (node (lf 9961376916589078724614) (lf 3522869) (lf 8707908145663846449220) (lf 9961376916589078724614)) (node (lf 8707709976289488437388) (lf 7527082315773431414812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1130494776001740822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 9076861010750892507148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182836931262867980292) (lf 3457393) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322458773) (lf 7822230230848925761582) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 1062946279485440048) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028083) (lf 7674728321559367811092) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312397) (lf 963877534184423468) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 136353669906516) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 130852286480472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528305946681) (lf 792723700276658212) (lf 66528305946681) (lf 66528305946681)))))) (node (node (node (node (node (lf 286727) (lf 136905775554793) (lf 7231952429390097743908) (lf 286727)) (node (lf 121506572181645) (lf 918829986596020270) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 138552827412566) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1130533264412213352) (lf 6510321693) (lf 6510321693))) (node (node (lf 1188989884648439812) (lf 3211529) (lf 9002893910262034235440) (lf 1188989884648439812)) (node (lf 12416508041) (lf 1144030866671910996) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 85221546967052) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1044909887320539144) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387271) (lf 3211577) (lf 1062963868517138502) (lf 96216999387271)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 85222218055702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 6493992582353198022670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 9150404811357684154414) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1098975076504469552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028069) (lf 81369766608916) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1597587) (lf 2056435) (lf 8560226089090658467876) (lf 1597587)) (node (lf 15100780689) (lf 1008906383028650038) (lf 15100780689) (lf 15100780689)) (node (lf 8523341879) (lf 9150548943038434689100) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 1130537662861443182) (lf 16980353181) (lf 16980353181))) (node (node (lf 9597722763) (lf 3522833) (lf 1107982273275953200) (lf 9597722763)) (node (lf 1044936279761125512) (lf 7379409277394614468624) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 1130484879860072462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 9076861008551869251592) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3162439) (lf 1062963868517204048) (lf 44531361898505)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 936838892849070116) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 828740401459822606) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836371463) (lf 3178881) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418983) (lf 9371954891426951331886) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 107762541969476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 738672808166719510) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 140204310388927) (lf 828753596807315494) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 14362001475) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 828747552714588168) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 6124994647185017716744) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000833945388945089052676) (lf 3440927) (lf 936849883469054008) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 9150404794865009737744) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 1130531059349127182) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 792710506137124876) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015049) (lf 3539285) (lf 9076861061328427384936) (lf 97316511015049)) (node (lf 97318524526737) (lf 95669054717996) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556937) (lf 1130517866820010022) (lf 123709085556937) (lf 123709085556937)) (node (lf 893009) (lf 9076734911060837531662) (lf 893009) (lf 893009))) (node (node (lf 118209782210711) (lf 1008913528579162128) (lf 118209782210711) (lf 118209782210711)) (node (lf 171531867463732) (lf 112162400469046) (lf 171531867463732) (lf 171531867463732)) (node (lf 12691900403601495457864) (lf 114359611818054) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775308983) (lf 8560117995003019984918) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2617434119) (lf 1729451534465302624) (lf 1062940778773020710) (lf 2617434119)) (node (lf 12282355879) (lf 918844286085726280) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 1098963530357309448) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 8707655911099364409352) (lf 1990885) (lf 1990885))) (node (node (lf 7526974222789667537028) (lf 3375405) (lf 1098986069003124804) (lf 7526974222789667537028)) (node (lf 130304812916909) (lf 86871887822876) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 1130517865612050452) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 1062926485121712140) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 139649520484396) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1130511270421233712) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7231916391796985692180) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 1008895937332641822) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 136352864600136) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130531063778312272) (lf 2056413) (lf 2056413)) (node (lf 66528440393785) (lf 1098960780235833366) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1138821) (lf 136905708437736) (lf 8707691955289546227748) (lf 1138821)) (node (lf 10551960965571011592206) (lf 1008901980485607470) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 139653010145376) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130537662458789992) (lf 8389369933) (lf 8389369933))) (node (node (lf 1122439) (lf 3326217) (lf 1062946276331012144) (lf 1122439)) (node (lf 11879620745) (lf 1144031966183538774) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 85221547114508) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 1107960283043250184) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 3391803) (lf 129749620555846) (lf 10671480971)) (node (lf 91276186993368266130636814) (lf 138548935098396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14966988943) (lf 1130531059885998102) (lf 14966988943) (lf 14966988943)) (node (lf 1067481769849749676) (lf 6494001589552452780046) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295474325) (lf 3219847) (lf 14295474325) (lf 14295474325)) (node (lf 65424767508531) (lf 112161863598126) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106488855) (lf 882806692436803640) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205941) (lf 1107966880113016852) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1409359877) (lf 8389566525) (lf 9076734923155465437220) (lf 1409359877)) (node (lf 319523) (lf 13422362659) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9150593984532266614870) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 6493884492663606050824) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3277077) (lf 7674728341350577111096) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 94567664025616) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1130494775464869902) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 8559928838321111941132) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398541) (lf 3293511) (lf 8707908152260916215888) (lf 44533509398541)) (node (lf 8781505959783715651750) (lf 112160789856286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448785) (lf 1062939682415673380) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696983726) (lf 8707691943194918322190) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777044238822162438) (lf 783715955024183312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 116560312827956) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 107762542116932) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 747680006213517334) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074183301) (lf 1148555360443547838) (lf 882796792335859750) (lf 11074183301)) (node (lf 15369347237) (lf 15033172035) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 85221278531592) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321425) (lf 6493992579054663139336) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293049483) (lf 3178789) (lf 9076734934150581715000) (lf 95118293049483)) (node (lf 59926403915789) (lf 117657408552976) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 1098963530759962638) (lf 15772246155) (lf 15772246155)) (node (lf 1108016365787996326) (lf 7231952416195958210572) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9731940489) (lf 3539287) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130531060959739942) (lf 1728595) (lf 1728595)) (node (lf 860209) (lf 1107963581578280974) (lf 860209) (lf 860209))) (node (node (lf 1237129) (lf 810737553593761820) (lf 1237129) (lf 1237129)) (node (lf 1515703) (lf 138550679928886) (lf 1515703) (lf 1515703)) (node (lf 761939) (lf 127553751547974) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 8560172038198548529174) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 828759093157494832) (lf 10134560903)) (node (lf 15503646887) (lf 1008916278633300040) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 698136016963354636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 828737104132898824) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582788) (lf 3359023) (lf 8707800059272789360708) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 7527046286976412385308) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1062934734143586324) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 9002947933666353479692) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3309923) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 936845487771353136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528305913909) (lf 9002803822876323872788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 11544059948) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 117661435084876) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130534362313244752) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 747687702794911780) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1138823) (lf 136905708339384) (lf 8560172045895129923620) (lf 1138823)) (node (lf 12819095695) (lf 954870335466537012) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 7822338331533634011208) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130534364192292972) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490004101) (lf 3293453) (lf 936845485422542896) (lf 13490004101)) (node (lf 15637717129) (lf 1135043458626453624) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852101) (lf 1062934733606715404) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 9002947931467330224136) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 3350935) (lf 1062977062656868422) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 8265042150715703230492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130856783577290) (lf 1130538756467507222) (lf 130856783577290) (lf 130856783577290)) (node (lf 1957999) (lf 7231916388498450808846) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 3473789) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 136351119769646) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 138001058037816) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1062930883168370708) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483134469) (lf 1139548161054703836) (lf 1107975676206186532) (lf 2483134469)) (node (lf 1368227) (lf 13690830883) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 698139315229851656) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 8707493781512778776584) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957888523) (lf 3375389) (lf 9002893914660080746552) (lf 24740957888523)) (node (lf 7181033515) (lf 7822203192758487072784) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249731208) (lf 828747553117241358) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986864231) (lf 6789077436038792790028) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035389090457605750796) (lf 3375437) (lf 9076861048134287851600) (lf 10035389090457605750796)) (node (lf 8781505959233624260750) (lf 136350046027806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 792724804284579878) (lf 6510223377) (lf 6510223377)) (node (lf 909417) (lf 8560172033800502018062) (lf 909417) (lf 909417))) (node (node (lf 10671546503) (lf 13087408144) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 138550545711156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1130531062973005892) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204444672243) (lf 7674638250666331865110) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1105927) (lf 1040509) (lf 91265371258918) (lf 1105927)) (node (lf 125906229502117) (lf 16644595832) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 85221278679048) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942181) (lf 8707601867903835865096) (lf 942181) (lf 942181))) (node (node (lf 112709673787525) (lf 3309861) (lf 1098979471933505592) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 139647641436176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 792718756500865044) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 8707691942095406694412) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844559501) (lf 3359067) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170899) (lf 7896026213243641315372) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 738671707447132180) (lf 7986913395) (lf 7986913395))) (node (node (lf 1515669) (lf 900827138327379996) (lf 1515669) (lf 1515669)) (node (lf 16711622837) (lf 9150548930943806783542) (lf 16711622837) (lf 16711622837)) (node (lf 778315) (lf 130852286480454) (lf 778315) (lf 778315)) (node (lf 9372063017957968363734) (lf 82469278236694) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8707691961886615994416) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1008918477656555596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 738675560435449868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 882780299661443080) (lf 1925315) (lf 1925315))) (node (node (lf 17043571204103) (lf 3309873) (lf 1071964470836396100) (lf 17043571204103)) (node (lf 8707655931444491223180) (lf 7822203199355556839452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 1130538756333289492) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389500973) (lf 1098955282677694476) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190509587) (lf 3342697) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 9298276000423524368428) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1044931880975925296) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582258228) (lf 8707691946493453205524) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10478164998020038606868) (lf 900827139401121836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 139651667968076) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 138004279394392) (lf 1728667) (lf 1728667)) (node (lf 8121131065) (lf 7231916400593078714404) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1204363) (lf 1007731) (lf 1062939679261245476) (lf 1204363)) (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (node (lf 1135011022027194524) (lf 9371909869724328706120) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980353237) (lf 1108015261108060268) (lf 16980353237) (lf 16980353237))) (node (node (lf 1646729) (lf 3375377) (lf 1044931877553242160) (lf 1646729)) (node (lf 15637880969) (lf 85771570872336) (lf 15637880969) (lf 15637880969)) (node (lf 48933166948361) (lf 1130537656284774412) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 1098953083654438920) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 3227973) (lf 1099008059235991622) (lf 9346855575561)) (node (lf 131403519221927) (lf 8265096193911231774748) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783577230) (lf 828752501791981604) (lf 130856783577230) (lf 130856783577230)) (node (lf 13503584176538450182190) (lf 8707655914397899292686) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7896125293534955274286) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1071957876786708536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618382004) (lf 9076861015148939018260) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4630814725) (lf 9335178535360133824700) (lf 792724799788285990) (lf 4630814725)) (node (lf 29140078338053) (lf 14228414548) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 747682759421771784) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 639585919782993928) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217707533) (lf 3490077) (lf 1062950674377523256) (lf 42334217707533)) (node (lf 11745452171) (lf 7527082309176361648144) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 936833944174329870) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 6494001588452941152268) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956877) (lf 3539277) (lf 1108013059601662040) (lf 9731956877)) (node (lf 3288719377) (lf 9150503881753393463326) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 1130511269750145062) (lf 14027432081) (lf 14027432081)) (node (lf 909361) (lf 1062927584633339918) (lf 909361) (lf 909361))) (node (node (lf 14429642887) (lf 918841536031588368) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136309) (lf 9150503893848021368884) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 1098986071620747332) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204444672215) (lf 7231952421693516349462) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4764803079) (lf 1024121) (lf 1098969576328708134) (lf 4764803079)) (node (lf 56628540203047) (lf 17046986878) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 1062934733338279944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843811) (lf 792708305905909768) (lf 843811) (lf 843811))) (node (node (lf 112710479093893) (lf 3227943) (lf 107758045675588) (lf 112710479093893)) (node (lf 103915728511141) (lf 9150503874056812068880) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 882790749048438804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016101) (lf 8560172032700990390284) (lf 16712016101) (lf 16712016101))) (node (node (lf 7674638247921714299016) (lf 3539291) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 828759098861748272) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 7231871355800711905300) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 774708756708950046) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 112163608428616) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 138005219033158) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957162926262) (lf 1107967979624644630) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 7674728336952530599984) (lf 40133315338245)) (node (lf 15637733541) (lf 963886881576763476) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504384708614) (lf 792710508485935116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 9002893888271801679880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448974183116652550) (lf 3359031) (lf 9076843027138708570180) (lf 9961448974183116652550)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 792718756635082774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 6493920524759159963662) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981046450943836164) (lf 3482023) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6936804533563976614036) (lf 9297969756748374245422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 1062946277337956400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641320661) (lf 882786896731209748) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14832345237) (lf 1135014320024813612) (lf 14832345237) (lf 14832345237)) (node (lf 2056363) (lf 138552693194836) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 138004682096728) (lf 1810525) (lf 1810525)) (node (lf 8121032793) (lf 8560081973902582349860) (lf 8121032793) (lf 8121032793)))))))
set_option maxRecDepth 524288 in
private def p36991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c8d591e28dd3162402e805f20ae0164788850f0a16350c6a0807b0dd217f42a991cd0e3f111c8ec46e980ba017c8229059100a0164788851120ba111c37491cb0e62416a374c07d00ba017c2af857711fa0db482f46b78256017402f91d5207a01647888319064208546a18d410716047402b850b0a1e474c02e805f00b247547888921209604ac81e81110a1e142c82b832320ba0bfc2238d431a8201f408e80570012001c00081cb03a206d47b0904523ca3fbc1b491bf20b212ac34d91ab0bfa16842a9906108d61adc276905b0dd20b3c3478247119e21ac4b589790cc21ebc38f51e5888e08d40298028a3c711c48f0c5530bf94756490838b025601f408e805f00b2015c0038001046e475413b86630cda1ab436686c723ba3cc478c8f431e7a09e41408f091e4e1a243f786d512e621bc4688247058a0b3c79f91df89da1c3a8eec23700ae09dc36386cb0d9a085408d850f03960744007801f0392168c2a991db21be439483e90e11ef642b413c91d72021476e338866323b311cc29d8470a3ab04ac02f805923aa3c6418f8f4100be0164780c1cb03a23c047938f3b00fa017c02c828504f23cf478491d786d246fa8eac05f02560c746b58d69124241f41958327064a08541c5807d023a015c285850f022213ac8e9c1c923a305b40b78203880617f410186510455473e0c088ad120d13ae84581d120de072c7b48447212235ac6b4823700ae16240da802900a63fe41b491bf211a12ac34d86c709d617f42ac85530cfe11ac27686f089d71a6c255844709d611ac2af880311f946fe00380010d5e201434491bea39b1aa415351cb8d4213dc23951c9802207228e3c61d0bf923f6002800111f922b64c788aca387333466585fca3831a241b491bf8daa09248ddd00912e546ae32884eb0a9946a6354805308dd3d5e456817c92472584491492192420e2c096805b00be46a47ea812b025a01f402e805f00ae072c0e8908920aa42e4881823704ee1b2c363827922123d5c88251a992420e2c095807d00b6017402f805723423ed47d7823704ee1b3436586c704f20a047ef8fdd1fb23e8c8d58fc0a34304ac03e811d00ba017c02b81cb03a246848d482150236007c01085110392162446c9057208a3d8440191978ac60014000919691b3015c002800104ee1b34363827911b2443485e8f89223a40742b187f106d223f60c088fd0b8d236600380010d0e2364891902122223e3486087ef06d2158c2e3824912a640264c788d091b346ec85d9009218a1fb446c51bb9eae445480d91ab8fde23627abc805238623642b18f56a35301f402e805f00b2015c7888f3b1e023c9c11b82770ac61b2c3638f4123863cf28d0c05d00be016402b8f19207a3da4837908b0a2208dc13b856321221b1c8e1908ca3171d6c3ee492180b6017402f8059235622bc8e048d98d5e1a1c003800123161b5405f8977048e21ee43d88d8915f46ac096805d00be072c0e888af12424152457c1d1039646ac03e811d00ba017c02c88af12423c447b09057208a158c8d082152351468603e8649044a200c8d080bd017e46ea8d4c009000a0004115854d03de13448d4492180fa017c02c831f063a3d047808f271e76158c8e182851e7902be0f680ae915f072c8d5844d00ba017c02c807b115e04648df84b8915f1504226807d023a017402f807b00120014000822b03de12e41428f6120ae158c0bf88af10e6248422e8695237147162b191c2a35704ac02d805f1f6a04ac09691ab00be42228d5c1d1039604ac03e805d00be0164004800500023c6481e906f1ed2422c28885632122470c846827f1ff21a541b491ab08b9470e00480010d0e1abc40286d5231211728cbc5c7232e254c4c780bd115a05fa8e0cf05063a3eba8dfc2851e2146f64bd8954a3770d1457651b985223fba461c24d0051064e0c988c2a35305fc8d48458a36f209442851b5904a09dc36586cd10a546ce11b82768327267c4b14187830e064c01451b1904a190c3968850a35f24744c78906a35b20043aa4895930e22528c5c6af231546ae0c091a99242469e4bd88aea3231d6c3cd48fda32222b2441c88311f9469630c84172347208c41e51a1801200042e5919308b1467e4c7891ca33b258c4a4c99f12912536452896491d32654474487d90fa25328c6d18d1675466e491896111ad46663118504a32f00240008459232b171c8c9c91d2323263c4a9518f91f6262c45d518d843a2c42426c8251099462e00480010d0e116c36a9189923a263c4b951878eba15728c2c6eb0e19460e15c832ea3031b143724999917e26624bec6c90fb121fe43f897ca2ff0fdc19b517d847208ec201517b81e20cda8bcc4c90bf945de411841b0e1220fa45cc87f114604da452c9951171220644088a4a2eb092c20982f291f3265447c51738892112c2fe49bb937a26ec01451718b6615442b6516f8aa216728b6c6f705ad45ae1aa91698572104c201516783c2184c0fb516586a20e6a8b1c6a508e14586467915f931a236a8aec86b12d61982479c97f11e523be4cf88eea2b7059c01451598aa616024c9c9951325455e4cf88c2919725a4465499d933e26728aac41305e922fe44088bea2a7078405d81f922a304dc5b9c8b9132a2282559d15116e602f455951518176030c56f514f898e13f28a6c4cb0a2d) (ReplayFast.packedGroup 6 0x46a8d7c0a701d11f7e3ad87a08fb71f6c33787dea35708dc8d0c6cd04ed465e22386150c2e11ca481c98b1205462e17a82fd0576039a8c3c7d90fae0ec42d25123814e039a885c1ed03ce039a884c5550ec9260e4c78982a18b08e415d8028a18311ec7a08088a0c3017c7ab505f87260992822c01b0cfd40f6360847b888211ea811c44100d611f2810c8d5130b25ec4c24fef86aa100a7efc3eb07fa0bca7eec2370d9619fa7d1d15f110902ae03680aa9f1f0214468c8d11f1b263c4434f61a2be25c27abc44108f63d0e0428f41924e263444249459316251279cc43f08b53ac601b803f1d6111de22084769e4f26344934f118bd217ec27f4f09845a091a780c8271e013c1621f86870932116a780c75d0bf92f0e1b48689007609225aac687093a1b52579c22f00ce0e4413189218786236646d898d120902ae15c80ab023522c63cb883a8c8306ec320821a81df191c21c885081d703ac00780ee915f14b409b48778c3a118427f486f904a18fc3e9884e8ba320943db884e89c71e4c3c1867e89bf137c2e884e290db167443e88c6907b303c42b8c0c8dd3188c41e46b7899620a4321872110a20fc4378450b904620ec41e875b0d3e19fa1d5c887073f002c437886c864f20943db884f0bd61d92190c43710a50c6634d846a80131a241234007825a016c02f805900123f5478280070a223f72003c00900b6017c02e8faf02563ed41428fd9000e0a044008fc0800f002402d805f00ba3ebc0958fb5050a3f64357800900b6017c02e8faf02563ed402c8f05063a0a147ec807d023a001c0008279064e3e8a101c87711610026095812d00fa017402f805900ae001c00080091e72422482a831d046e0a14882820322121b2c13b839f076209e485c910b20321ac43f786890daa25cc43788d104920da40e58f8484070a1488281cb03a23e1485c910323ae09e480c400980ba017c02c82031e220024288905c8013017402f82030632002482b8803208a0e8c3f490608013017402f8203025640f435b807d023a00241d5805d00be0164788821500ae046c0e58f6120ae003c02e805f0a160c848dc450b877a017402f80591e22143c2858d431a8201ec82c82a7238a412c354871f0abe24841b6905f0aef15c42bb85fc8013017402f820300120eae0e890448013017402f805904063c4408e807d0d6e04ac81e83190222143c28581cb038206cc7b090570756416400491b889d71924115400980be01746a18d4106d20024490904b0abe159422384ab20be46ac7ef43ab80fa017402f8057238a475c82591e51fdd0c86011800f00ba017c0048369230e412a18cc05d00be080c0e8904506420c6440190568643015c02c805f00ba047410181d11e2208546a18d410236142c287800f003e008c0e591a103923d84374904a8633017c101805d00ae016408e812b207a072c7b08f110222143c28583bd06320c8410a8d431a821adc03e807b000a00041a288af209647448f28fef054e0da425583c316aa241c05d886f1ead080e095805f00b2015c11b82031e3213ac7a0831f0d960a1413b8f3d073e0ec47938f430d621fbc1d544eb8256017c02c82031e023c621d5c05f00b204ac78c82851e7a01f408e8007000209e478483278d121b544b9886f11a223f412342038d6e01f408e805f00ae08542758203063a046c288850f001e007c0e581d103920ec41d583a5050a0c9c891911921821fbc46c4327850a23641938af3221a1fc485e4af38fda1fbc85d48d990a6001c000828504f22364891911920423e3457990c091b3205c1938737221a42f47c4901d06d2210c0048921178643842af83850d4a1c7a193d0c5222a3e3c88e91d704f2408a101c4eb0256017c0e8906f2116080c3f188050fe21ff4846909521261b1c1d8918a8407017c095908b03a2072c7b48d6b1ad213ac02b811d042a0c9435b807d0a22142c2879091064e0eac1d282670236003c011820300be41bc46c827f1ff200241b4907d230f2484255869b0abe11c246cc05f20de01ec84682ab238a41f4354871f0abe15c4490836d21250c9e287850b1ad635a402b811d042a0c940e4801f02da05bc08d8327040513ae095807d00be2364275812b00be07448378803211513ae095807d00be13ac46cc11d063a14442c48237039607440e088d923b90c960558325023513ae2c4812b00fa047402f81cb03823da4845919720fa477419583250a16143c08884eaa2670d7420150cf8c3a140a7efd1870bf92c6e1aa83b495e71ac48e0497992f2431c86487ed219d25e64bc91250fe244ca4bcc8050fde44b24b5d009120d255620b841b04b121ce43989550b8d24860028001239e0f0a47ec2c50699002634a80090002158c1b4845d235e0f0a435cab3163602fc5794853904a214a3d7c97b12111ade1c5812b025a01f402d805d00be016402b80070002248435b8fd51e0a3f247da8faf063a08dc13b86630cda1ab436686c704f20a047ef8fd91f463f0434487ef0daa25cc43788d1048e0b1416791df1fb51ade1c5812b025a01f402e805f00b2015c35b8f392112415418e823704ee1b2c36382790502072c8849105203242e47c291d722051ade490838b023a017402f805900ae47548258d411e22350c22382150d6e046c285850f03960744007801f1ec20724374c6e90956)) (q (ReplayFast.packedGroup 6 0x195c32a920312da40ba901c1ab0b561a04403902d0d161a4481490130dc640ae223804d24c91ed632c86570caa165c8f88395125e48f43da4ebb80be16ac32a922c931348ec274808a92db017c91d858d0fe224bc4938961131a262444287b5010e0e5492047b3a4761634493898d12a2171c2b2925a8dcf131428e45ab83561f8c75d92030b56402c405880d204a40bc81687572032110491d858d0d7a24a4497898f12c225b447189890f662104421902b0d860a147f8822f04c6198417f86e70e5d480e02e82851fe1022e117808a8b5740642d58eba92a724742b1898f12a6172a75dc1ab07b606ac3718ffb024a3c2c03d82a1067e1cfc91f8b8c9a53239448b893108fa163c8124d278b121f6a0d5c1ab203109de785812524c508663388673005106ae02f81ab205e08647f884f91f4a482413b44f988820e5c8f8925109d348944974277835640bc02f922b248508660d5902f050a08dc02f811d1a52349c7fd812502563c2c75d80a72486249c4c6888524da00ac019802f20263d64223827703fa00a427c84e902d617f410c9203237149b602f8086a4871af423d45ab850a3fc402e924324d6000c90485ab204949ae02e8086a4cb13ec23741aba03206ac7f8805d204a490c02e9265201649a60eb8087005e3d62932c05d24c9499e31e85fc8b5716ac7d25265810e000c2d59241a4123e922d5c05d0722163c0d788b312f616aa913d24111c9481602e91f5a45640f20d5c1ab203122d635c847a84ef012408e812523ea3c2a0d5c11d050a3fec092812b1e163aec812805f0d8a01ec0d59013096a00cc37280870d32221c816898f123a483a0d5d025014e0a248058441046e1b14223869b009a1b94014920502c209dc8dc838b0762082c7d281ab0b1e22d423cd22708f1482e90588e4a4c70a147fd525f80be11ea92ec7b70cfd494e02f923a875b1d7c20143a7874e0eb4201524d8caa418291ec961131148de443808286f715ec1bd87a0a0bf24a481e4c1f803e03b247bc22f00ba022e35f905e81131bac3874001811200040454343887e00cc22e4329865249347f84329a47a409c92f925d0d8e08dc929901900be1a5c69490250112223c446891712c224c448588f7247640bc403902d246e09dc14286e305fe3fec1a183c7058a1cfc1b6902b1eb21bac194870f0e1a188c41d83e7159228d40e582290cfe3e945f283270f72163c42e8c1ea4bf409c92e90270d8e08dc80c805f247a1a5c03d90250112223c48b8931246e09dc90286e4a46f48ec8178441246d494e80c869724a6402c1448ff124c200ac019802f23e6404c7ac9025088e13ec239857b24bd49863609060a4234844385525f8fea40b292ec2892015496e0eb8f58a4b3229446252578582100a7c6cf8d12390816102819ca4ab00cc90752539006409291ed23d204d494611786c104c9493e35e9060a49b491480c524b8602098a91bc3b1246e3e92924c441045e1b04132847d071616243ee5247925e4894131523da03240a491e8ff1248b017c0449243911e490648b8931207948fe195902aa47b0a143a48ffaa477110435e858d08f948e622092378b1e11e291ac05103b948ce3ff86d4a46312a4812522f8e8640a2916d20d010d48ae493898d110a021a914d19f1251489e48b8930a44b258447152238bda13f2910c6750e5d116e17480e909a213ec809803308b5487e00680170d0640a434382e92026487627d80e8a4371a0c36a52198daa485e23d92159e4e25c2904c02f2411484e1818262a42319d43cd520f887e1a442b0845ca40b09ac13384b509761a6c37182851ca6120480c9025240a40ac80c86b900be11047fd920f08fa249c4c68885010e02240158003005e47cc0928f5903fa3c2c901820b042a06b47d2520fa032017c7fd858f1f4a483c0438089005600bc8f981251eb207f478582152405483e35c805f241b223c905c917126211ea902ce53204a017c2238ffb046e0cac78581250112223c446891712c224c448592070b1e16347d2902f240a1d6c81687fd078e0db4904c1cb1eb1481e2208478a40b1f64391867ea4073fec08e81251e16448c19584e90a2e18e411545ab888224b423c45a98b5217ac2d552018aa6169a8ffc75b0d4a19fa8fec1d51eb147ee2b1845ca2c7111c8b151f980b606bc0018086a3ef01248fac1fd224547761cb91dca3e700c40168eba835b110423e81ad071224b28f8c6bd0b2e11f28f7d1d100be47b64ba91eb810e0eee4b0888c87730ee41f783baa3d3010409e91ae978708b45e151dd845e47728f3c8df113b261c44e51e3845e098c8efcfa3010d477635a806704c947663ad88090fb9475e1178163072209940d788e1071325ec459419b84a2066c1c2c38907ce0e128eac63d0b4546c621b91b0a3a712ac34d86e48f4b179c2f08433109d1e7e26285188e2b1e94333879e8e231c54332871090a30fb41f28850932f265c475c97f11d51db63b6876f17fd02b628f8517015a046a8e8c6b30da9473e1578314a39b1aa412c45738ae617f28dfc0a701c906263ad879c81a3111c35482590312066401480d108e544c621783b2a19346fc8649131224943268df90c8a2631ff489851cb90023d228e2c91712ed47064c6892708f5091e1168037059e091a8dfd1bf22561fec86351bf900a1fe486651b9814e) (ReplayFast.packedGroup 6 0x116621f845888bf10fc22f421183c60842107c1e3041d0986117826088fb110423e4263845e098a422c81d108911fe220847e8503127414048cd92322332460c9191181229e48c88a6922f25a449e4879922e21e2447c917111d21d64b08874925f2584497489792c2225a49dc97f1275228e4bf88a290e3262c43848fb931623ea489c995122522a64ca88a89273265449c4759933e1d6248ac99f122905964cf816491ff267c47f4911930e24424a0c9871281224e4c7889290d32634434475993021d62330c96f0cc1177e4af85de926b256c2ef493392ba177a48ac9570bbd244e4ac85de898724d426149119266130a1f1c91507c5243e48883e29157244c1f148a9921e0f8a0b2c8a902c921c64558164801721c4005486990d2002a43ac875001521e643c800aa413019445a51fb80d649428f9c49324a5473611a91cca213209c88442478d1e091a81ec06b2079214631d88509d6300ec758464183d21902374c8230dd1255611a89548633111c18c432580ea0c920b8c1eb02e11d96413876490972094425484f904a213a104c1e70411096611a825888db111c2364473888e11ca378c8290de120ee411883a9073208c41c4837904620da1afc23b06bd1576225855c843707a410d483f904620fa237c44708dd11ae223846aa3bb190c932486f886621ba077c82501dd46a622391a8a2ef188c8bb501989de11ba7f8c3f707e20ed27d2c5530b4534a60d88028835734a40e781aa84cb1ad41178ff104c906ae7d281ab00d2406217ec4cd0bf90bde17b83e905f9051e0a3811aa2d7028c07f4281807a0a02816c01f01c940ae375870aa04b1a848155013885e45aa472c91711c906ae69481d50355402e3c08fdc835706ac0ed8d289eb3131428149278dd64532238c6b3241506ae80c81ab2016409440284911eb21acc2208d2923ba3e942c7847d124e26344a885c70abe15942b1902d20261a942238047013e11c28eec1cf1a5140be8628402a0531bac33f4ffb8fde022c7f8cf610da9394e26285169a53394c0d592310005250e4ca894286f720241bd497b8296046a140c43f0d0e47ea001c281000616248128e5303561b4480c84bb08821acc02f847d125e249c4b0898d12ea22149429283205a3d6469491d116aa1a04809844700a225ea694d2831eb206ac3f187ed205e0dec80989778066021a140c28120152476105822a911b08dc1534281a04a394c0d5880500061624368901909761104359805f08fa24744978927202625844c68975110a1b5490d80870d0240a481591f28007000c0e88fa500060a047f892091ca6409402d926903561ad4447888d122e25844bb88e30daa4774342902f1a5240b2140c00325020a047fd5209a50e4092694c1ab1a523fc435a888f122e24c480c91ed888249e2694c6cd0742476248ec03323da2d522bccf010bfa05bc2ae45738af215ca001ce532016406402f80031f4a4a2c90440039ca6406402f81ab0da212ec81292811ff6417c2c78ff100062e7418e924688bb10fc22e45ab845e099222dc22f0d6a16aa001c2ff03561acc2208e5300be11f4493898d110a24a44c7891d0002021c08e802b000647cc0d6845b041603ec6945247863e146a917c22f116a0c34923520d8d66483290fc11f0109468603b82370762468222dc11d25023fec72981ab002e487c22d922ea517223c48b893103564a26359847aa50f1ffc0d552858d0a1fe48e85283805e021a940c74f035549fe0888028a4134824043527d87160f1293dc6150ca549e62c7847ca42708bc90952778d6a492a93ac12b010949ce34287f323a149c6359921686f71d6c352837aa4df46248e851c5a38a223a932c72d064147f67c6808691b7236c4c688850101475e0928080a04f019c8eb497b8af611c24b6c36d0fce242228fc4c50bf9146e28d85ed0a3d24361c9808b11b6263448283c492130e4c490808a835740640d5902712124094249829f1ca522664c68898921340640d59025201624247f884931ca625b4360806b0b1e475c8fe4909a04a06ac81384930516394a459c99f121a0f8a13bc081121225ec44541ab8356409c13b81db1165498e0b18563007a0602459d027116606aa18dc31b0805492e117924aa4b718e432952438eb61f5a459c27703a222cc7f8827700ae3e9472990190d821104812858f08fa249c4c6888524d122ce1448277a03209dc0388ff10d82402c0378fa50722110402b88b2a0bf163c82f52418d2e022291fc88f122e24c490342779ca6406402b827700ee3fc40e58f59247b00bc8fa505f8882417a23cc41706fd09de80c8fa51ca6402c2208057204a163c23c82771fe2417e360905f245509de03a827688f3163c2208057000211e4447522b872249422c3c7c70771160e2c185e30b0d26260358988a44f01ac913808a916740942c7847d125a25ec45981af02c647f2194c7c70b5106ae81381ab1ca6076c19452258d8a4762901c44708e1417e274847c925703fc44e892a9e1717cc2f685a286530ca480c4ebb923a263c035905e9a5346e4785432985160ca44b6c1cf1f491ece1f4832c86533fc4360806b201611041c88d2924a106ae81381ab0651196e32d86550b570e4413241ab83561f8c80c805f204a16ac405880d205e1ecc81645aba03216ac8f98eba8b57402c81290190b56))) (q (q (ReplayFast.packedGroup 6 0x4c5623d9120a62705849878ea6a62313942fe530f8952450a967d2cf04914b262688f38a29345249649146a61b1a5479c8f0909a20b148d751c1a382233a4b0c69b09562582985c05124d125860268960a60b00cc83052ff89c224ce49d8932a5ef09fc81c52138d76484a972c36b2609452697290ab0e7e4522979c16101023a9a972d2f325ca4482979d149050a41ac35d81611d4e4bcc77e802d25ee4bfa984c4d1260f1a5479c53058d260922981c6b92603122423d52ffa45a448297ec88f010d4bee0ca8382898f131c37852f992d60f0a97bc1611d4e0174142906aa59f4b3c0c052f58ac6466a979c28520d60584753805d052240e4018912125a247d2978d29d11094b460b08ea725a21224026910091fb23f412152ef82c23a9c976c4a522854bae88092e982c23a9c24f9142a5cf24bc23d52e582c23a9c24991429eaf1ae402f802d025a3d5a968c1611d4e1204247848925a123661b4839125b623641e0522989a211ec9148f38a5c7018c96c52e1806e0b1c78452df807a0da412452dd8b1211fa96dc067072216aa96cc0a3024245b28ddc03f090e09248dd91d0a5af17842d352d5832a4562966c1b502e14b1e9258f6116a9499e2a9926682c302640b052c5807e1a5494c8369124a21ec12452998ac611720b0c1cf02c12bce1b48bc308b725ac1e34161a2423fac0b08f5100c22bcc77e91430b1e4b1494c906b0516451c143827d0d66124486d903908fa2014344845aa533163c0308041258e42ac18086c1259a451c96a893111ca4a6296ac58f08fa06bc24292d1a26e440434d8960a59b1b04248905f08f94b162408feb0b1e3d4403092c5228e1acc23e8929233e4b3489b84ad22020a0496852cda58a451c963875121554b162408feb0b1e3d44030920712622394966929992324b1222dd21523a105868a18af31dfa4b144018160835f163c245847c82c33fac0b081af120e2414804915f2532116c8a3828b20d647ec890445b88b640e294cc06d258e42ac1c5839120d60a2c7d492d5228d06be81c81af07164a641c89147259b0a2c8355299877a01b496390ab0da20a8c7d492d488b72f0c96841af87860da49684161814e01b4149827d052e436c835914700ce1ad422d8391100a23848af838912e22d5488091e502c206bc2c7912095e73fac8a1809f259a2bcc05892c7215640e417b8037058e2ac496b9101258a011c0ea83bd20723e7c0b183691556090c1c288d50d4a469c901855f03012bce94c9101008e076c0ea90db1f3e058c01a8af3259a40e41b4824311aa469c0c0855f0aca480c352914aa59b09f483592cd22412bce02392c721560b14163833b207209f414b91cd20d6451c1b086b5100a2bca94cd2c7215600e496b92d9058e40e4149827d052e4a6486d52d983b6075486d8f9f0ac6466c81c827d052e4a668359299228d466e34a8f092336117296bc48522414b5639d9148a58f4b1c141906a90e721cc49652d38d6a40244b99232a58f450c96981d51f3e0a7414c828f228e436c81c86b5178646ec96352d3a2860a748a3849122414b460ea8f9ea5974b2c8a352cfa34e2352966c6c103b6073c0ea90db1fd64a2c7cf529980ce0e4494c52cba5961d363a69136a5971444964c73722914b1e14c828f21b640e440286890da94b160ed90da8a0f017494145018a02179428352b38d8201ac18191e2a4df00f495951f18d0e49bc8f84fa986561b2c8d94fa79f4e163c7d451ed80d247b2961c77d0cfd4b0647588aa92570194904830512554afe1aa837ea57b0b0433f52bb8be217ec28c52b98af611ca90cc6b30d0e486295bc66d0e154ad6322821a835b1b042208063045e058c01e839f01e606b2959c56308b14ac630b8652a55f131427e52ad8866100a955d1bd12594a9e91d858d254d4aa630c8836a54f24b48de85c8a54b019c22d495392a60a02951c8031fe94a8630a857ea53f25c494ecf2720794a6e3758956a5331a1c4028264a52f1a143fd86d4a3e300e48f852958d221172949c5ab09d211f2948c6450862086a44ec89d01fd4a3e023928d8d3611ba8b6c30122d93ea62cb90369f4f3e9c2c68fa8a517163c8135287958a06a456e52438d8a201c92152858caa3ce244ec89d00154a0626284fea4f31b0481352778d423d62934c57b22c5499632585caa4a7191c10d52518c76194a692cd231a4a17f2924c87511c5491e434891aa463018c93b522f8d6a098a915d03d241713a48fd51ff8d2e1b928f8c4d51e0947be40c875b102d479e0329152a3c7417c81e51b58d4211ba8c3c5eb0be614628b6c0ff23ce098a8a9d03d0d820c0482fc931203323941314ffb9ff6406c24190149ff7125c2459010933f17842f28518932b01ac9244579a2e615e24c7c6cd230d06b603481ac931b01748f1498b892a47ba068c23501a1261e206915293031ad47fd497f8d7248ba484c05d12111ed603487b492df01ac82f496d846e46d24b4c40f22d92586223901892bf1244942495d80b249da4adc05d12d9256602e924a8cb7019c32d4957888e47fa27cc06b09f124f622091f0923301ac9154009845a0022458c823116107de0f081f6841b078c106421383c6084a418c81b106109161168244848708b41214249845a09220fcc1e103f107ee0f081fa83e707840f941f583c207d222bc43f08ad) (ReplayFast.packedGroup 6 0x3e7a8e2c95d1c3a12ac89b8481121e058475391c51c4302147108131215547164ae8e1d095644dc24081611d4e00c481c82912156451e09880009f5301cc0b391e49ea31b041314e1d890205847539101006638748558e2192ba0a14835890f02c23a9c8fa91209c3b058475391010066257437186e10902243c06291491c3e144428a8513226e4484098808520c2221c32a86c1233e402479c845d20d6134426a855f04fe0a2477e903921b6029c784824925ca4b7c162836122963e7c3d080491e02081c0764c1fa5c204ac7c7490f82c2243c753495da5960312487c05f224123f603a8fa891b71a240188887110a40248af8009049248bc20382af11b5239e018812b1f1e4c8a003c007010d236e35a805d245e16ac1a8842311270c5447988aa90e318ec427474d806647f49074659842a07222c5c56725290d4e2c4838b2525031e35a880516a903168a180c7018a307c83581d70396436c7f5896f2241031e97580c722850c2e45988e705ad031e0638efd1ea20584753830b228e258489b812725de162a185c30b018e3bf40628c1f20d605847538f5109520d4c2c5811d024a049c855913703fa13bc07582c505c240e401892d30011162e185932486a7031c77e80c500a23d440b08ea70d021a24342903922960df412c82e121560494000430b983e41ac0b08ea71ea20164442915f0b16451c35a895d061616ac855932b06a6436a2c5c8851e4e031c77e8c1f20d6258489b92ef26610c2e1dd8975183e41ac0b08ea70d6a12a491940c7818a014460f906b1ea2058475380c7228e1ad4185926922961a148a184a90ff2487c8e286d48617450c60f906b02c23a9c06391470d6a3d44240921f110a457c02c85ab06a60c2c86d4353983e41ac062839103963faa185cc1f20d605847538f51018e451c35a921f110a457c4ac90ab077625d49959232818f3d440b08ea7023e00b460f906b00b2450c89086c10926031c7a19314818f03148a181611d4e44842498c1f20d61b04220869b1ea2047c051802d00a205cc11780591c3a388423784d1243e221c4428893073e457c79380c9018e098c8fd91ed08fa1034183830b06a6162c438890e818b307c8359239018907c6017849f253103167a881611d4e016460f906b1f3e00bc46d90db018a0474040888522be492c85581f1228e1964880815d226e126c8a192c5052240e232ccf9f183e41ac0b08ea7005e3d4446d90db018a016408e8081110a457c92590ab03e2451c148903906d21a6c8a486c311161ebc4428f27265d07c67a88f9f183e41ac0b08ea7018a0164017811d010222148af924b215605743a640c583e2196432a8f9f02c23a9c46d90db183e41ac017822f1ea2016497490ab11fa021c4c6888705fe224c804834d058a46b481c82e104963bf4051811f018a0e7c0ba8abaa35b0da412148fda5d242ac7cf81611d4e236c86d802f1ea24c4c8a392d1110e2214148900922be40e499a836905fe23f20f8cf9f02c23a9c0178f5100b24bcc8a381f1261e021a0f8cc1f20d64bcc8a386b525da4ba48558f9f02c23a9c46d90db005e3d4402c91490e2e38747108887110a224c804915f178648bc2d5903905fe0c1c185838d069a0b141708efd0146047c06281f1115621fc89091ad13154bce97490ab1f3e0584753802f1ea24b4444388852012457c97b82ff26694b460b08ea700b24bcc043811f1dfa4b448905335983e41ac0b08ea71ea2016491c8262a5d33e7c0b08ea7183e41ac0178f5100b20494040888522be4ba2976c1611d4e4bb460f906b02c23a9c7cf802f1ea201640938081110a3c9c998d03d22414bde1a68291058a3c2481c48db9f3e4bdc8a3874d02c23a9c7cf802f25ee451c46d90ab183e41ac8a184a90a0e221c8048f5100b222148af922f05fe05741a6828d058a002481c532b8d120a3481c53178d524c5a46dcc1f20d60584753802f1ea2016409288db24614c661dd8080a5ef0584753802f1ea2016497b8081024a0a6c85552f7983e41ac0b08ea71ea20164442915f053642ac974d24b24731b048904c1fa656451c7a893192156452436593351fd6307c880828921b64bdc0b08ea70d36049402c803126620da4979836b1f3e22148a5857b00a23c9c8a19203090248e48904c1fa656451c7a8931921564524365828921b609fc81c933102c23a9c0198f5100b24c6485581252656451c9748083110e402413f90390d2a4b8477e932b228e307c34a92f6983f0d840b08ea700663d4402c931921560494995914725d2020c4439009233e117479c855f09a2450c94c8f9f009209fc81c8f09058a07f460f819ca66b4cac8a38f51263242ac8a486cb0512436c13f903926620da40e58f9ea6671d7c1af533182c23a9c018812500b20204443900925ca452c34c888b0f5e221479382490caa4cbe98a86e50fc60f1a98ac1611d4e01642409314a65b190c427532ba6324caa102c04904094cae3a790aaa65301342365327824a4182982c12526094c960b080011d4d4c8e34492e0a6431aa40298472a6334c641429146a63f190c98e53199ea205847539319261e0584753805904f240e40188086a63305847538f5100b24c64890531d8866213a98cc8851e4e058498c8ea6a63719d433287a0a6331254944521f805a016490f4007800e000298bc0532405)) (q (ReplayFast.packedGroup 6 0x34bc05e80c127094e5e4fd81eb03da07a44f49381270e38546978303060a00dc6a88cc9046e046c014811d27094e1e9c885fb0be213649ca93870a2d4e562fd85f10a414e1e0f581ed03d2046c2a19395005219ac2379386a72b111c9c3c7351b794e0664b91c38e6a326a4fdc9fb2702325a4edc9bf06ee0fac1fe82f90bf607ac1f985e903da140c2828447005208dc19789db13be27a44fd9395192d27ee16382cb1a5d277e4ef8305060235524efc5fb0be217a42fb8cad0606470a4edc1ed03d2276a4dfc37707d60ff417c85fb03d60fcc2f481ed03d235f463e8d831a3626fc16785030a0a111c0148237065e34dc4f4830d1966276e29f811a86ef0fac1fe82f90bf607ac2f481ed06ee35f463e809d1a360b3c4df85030a0a111c01482371a6e091c6b488cf0d8201ac8af826303d2277c288853f196603ec4d549bf9a360b3c0f581ed2722135c26c8d6d1aca111c01482370cd611bc25684ab0549027663e8d7d07d60ff417c85fb03d6079c2f481ed046a479401485051aca136434680391ad227ec4ed80bb137e4e5c5348f39013a2494621888f270d4e5e24384891aee0a5c621539598f231bc63b8301059227a21bbc74906ed4e4e7d18084a72307ac0f689f913f600a29c4d38909ae134c6415389991613646d6437787d60ff417c938903d607b46a8837700524e446dc8dd30d82325c11a8d2f058e079c4e480370cd64e4c4fc846f017a12044d59061013a317a9c9cc97046a34bc16385fb0bd2140c29f851113560484664539187d60ff417c8d51046a34bc64b82c70bf617a42268e210a0a233c4fc915f09aa37a49c7cdd30d8201ac9c7437787d60ff417c93891aa2325c2fd85e9088e14146dc8dd300721b0403583771a5e0b1c34a89fb1e1213544678de922be4e3e925851119910dde6a88dd30d82111c6dc80390cd209641bb8e05052e317c09592e7891241821bbcd511ba601ac36084471b72121c1bb92e700d61b040f681e911c648c4131875119920bfc6f481498292046a1bbc4471b72374c24386d11aa201ac01c8c5f055204ac1bb8379010a33bc70c8887233e162a9c4c5fb03d617a40f682370052111c2828749192e36e46e98039271234bc13e827f18be3814095938d89424e2e3599060a713111c6dc803903ce0b1c4fd89cb017a4e169c48e05088e36e434a80391ba60a2c62f848927094e264d68dd3088e36e4243800913ee235c04e83bb18be4e1e02f8084a70b017c60f5383888e4e0c16589fb09b2348413f87451b694e0e63b827f0e8a324a4f4c1eb03da27ac4f48028a7030b2463b537f810e017c64348b18c3e105c45848738b1a21cc91d537d818607e29bdc267079e0aa29bcc44b0b494dde350869f0af94dd641493738dde17f29b8c239046e0cb29b7c5530afd4db61be9360a6d71e143ca867ea6d319bc33187a08bdb181c9b342d98be617b42d342d585b20f7416a5367881a02ec0fc462d8c5a18bc59d53658c421e249b1c41d10754cde3139336a6c31a9c12c535f84d20a829aec3cf04da0a8219ac7bf0c7e213a198c33507e20cc29adc63d036a169a8eec7bf23b94d6613383b8a6af3c042ae534b8fa64d2a9aac18f0afd3fc61338ff1065d4d4e21b91b6a6a31dcc1b8534f8ab605c29a6c33d055e1be406182d6a69707041db5349899a02ba910c66f24410c2e157830aa68f1d842ae5345a6820c529a1c7c1109d4d0646588f4a67f099c197533d8d4e1a8c41f533b855e0cf416b53398df6183c4185337883a468a99ac26900514cc63c5883aa65f1a7c044532b8f5a0e6a992c4cd020a02ba98ac25b0f4e0ee2139c27322614c4e43a8660a61f206497bc6eb0d3e1c2a8ebc619083618ec21991a3109e46dc37f91d6a5d7035497552f385720d1c085872d086e0cca977c24b06fd4bb636386e4a5d7032c01452e98696092c15052d38f124b424a3c6a12405220e4418946a5a3106c965c61910754a560ca8580a527185430c8be10ed62fa2934c903118d48e6352846ea3af1b2428551c59182251a8cac18d0705456e1258380a297154c2d248ab915623cc18851498d921f5a8a1cf010f4144de1fb82f4a243154c2be510187e20bd286dc5d709c142ae4a28568a0d70d444595039880e182406181fb82f607ea7f5c2f31f3f0af43854f418b0215f477ec0512369396e133832c915f02fc07d833b042622bc725c8a31191391e77e8e4b00d601a47234e4b9dfa396c0338e4a9dfb016c02e805f1f5d3a9e02e84930d82388e0438f4108f9388634a92e09c3b158c01e919508b92576972836b25f1243e02c91d68a2b4b7c4688000840f01240ce81e7040e17f20b0c3db0dc9031670e895d018a45240b08ea71c46387c28a8513121e00ac0188033005e40e48808f9f0d3a15cc901490f9dfa4524062912102c23a9c2889137091e243c7104efda292031470e912102c23a9c2889137091e144c28a890f12ba388c70f8887110a467c8048f27207a11ec8358655046e01d4142827f051242ac81c90db25c200c49728f0904923bf48a582c506d2029c7cf804924d2440479c84d101da081c8b985fd02d600a270ec90f12ba03140b08ea709023874223912122864714443888520123c9c81e847b240e41ac32a858f046e01d4142827f05123fac855903921b64b8401882491dfa0da4053804d22b6) (q (ReplayFast.packedGroup 6 0x2c649ce81d119fe07ac0f681db250600a42238d6909724b9e2c78a6ca50708d411b82a4a467024c58c81d103d617c40f69379005208d411b81db05492c666b980931aee31f404e92331a6e4a0c6c58b19092235a258cca11163249b2941ca1100560a1c3668c4309524b9c6b2928303a233fa9cec481093a128c9cdcd651ada4e363508218a46748cc254849d18864e1e0238d64a4671ad45088c7d24662c66015897312ea467c1dd8b19000e310a973c27b000e346c443919f2012483c22e82491b0e157c1b0869f10121f7a941c05b0952284401580130be20fcc02980511a36335c9418887077640244ba824906de361c9368d8b10121d6c1d089570fb21bac8db526d8d621fb436a4b19808e010c6b2828119ad284634386891aca014c68d49f780a6014468d8bc319ad0866276846e812731f42fd81eb0bd207b40498a110052111c6b282191ada13fc26a8d731ada17c42f486530c9629e210ccc7d03da07ac0498a110052111c6b280391ad219dc10c809d0d2e0ff41f58d73090a2c641798d1b0e1e1a542688f39124a223c4fb926d188527de0f581e703da12c44eb89f701763c460ac89ba963335a42238d651ae6121401c867b163212c46218f1100be0a5413f8d5f1a6e021c4c488851b16457c79389949e2335a42588c4300be111c6b28d73090a00e40f381e9162e020c08e8b718a8208aa58cc4850dca09fc14b8d37188601ac58b8086942335cc63e82351a3600dc1f583fd05e619e40498219013a1a5c50884810e1e13445b88d6d1e2212bc6b48c4300be2c64096888501092dc624082351a3612ac6b28d690d2a2c6448d8f38942308dc69b82351a360fac1fe82f30cf21a5c0f581e707e617a41fc870d0dca20ec40688070f121e2c6af83b51b1606741c98cd706d228425a4c78910752c6611b8d3700d61b040f581e922be3c9c8f6847d19fe16240e4838b23f508660f581ed04312c5e24f8887110a467c793925523e6361c4038d8a95ef19b43894093962e3594015809d0d2e0ff41f58d7301261bac57b8c43008a010c1798d1b19ae1c3c34a856309a2117c492887b053e4b7c6af4af781261b0c04e869700260054375867f1ae62c5c6b2802b18fa127c6b48007156f017c24f8887110a467c79392552476361c3ad8d8a81272c5c6b28d730126310c24f8d830056027434b8c7d07fa0fac0f385f107e62adc02782f31a361a540038887233e402492a8f3908ba3c241248d8709a2030c2af83610e1e19d43d091b7100e362c42186e316312ade58b8d651ae6024c621849f005631f41fe83f319ae01540038887233e07c432a827f065e2dc46b440939ae62c5c6b28c7d07fa0fac2f485f7008a010c1798cd70afe158c973828b1b060ff40f383f31a6e0cbc0a48cb3061a2d2457b809301762ada973cb171aca010c0228c7d1ada3c4426a938696e32dc497353879a36335c1fe83eb07e60fe40f681e901260a2c14f832f1abe0dfc08d83691966048c55f4b17813a31f41fe83eb00a60bcc58b5381871625725b8c1ed03d2047408f811b19652c5e0238c43005635cc5b88b170d8e1b1469b8d691b1616347534b71808e310c34b848108c612ac6b68d691eae02246c14b17808e310c02885e90bee2c5c27691d306321c445b7c7890b012c5e6b98d6d025a12940008889128235b46b981e70be217a43258653162e2dbc0618538813b02749c68d7d18fa2dc46b28047188635cc9c084931ad14e060238c4300a6346c0159381048d2dc69c68c7d1afa0274015868d16e20b3c68d8045009e310c66b8d73093e07c4492888f000d2dc62f485fb089a14149c68c7d1afa136404e83eb07fa0be49c3804f19ae11342f485f716e235ca9c3c5e90bf61134282938d18fa35f426c809d00560fac1fe82f9270e310c68d84d90d1a091c46b89231e724e6624f8d72a70f346c0218cd7270e0da40ed8d5ea70f0fac1fc938695db2ac457680bd16d14e5e2428df8a71b1d2404e938d012a317a9c6c749013a4e5c6dc8c97005604ac9cc8e05271a374a9cccdb9273636e49ce8d2f273222147938dd3207a09fc6a8539d9c42235c1dd8007273712246e95397992e00ac029804700a227ec6978c5f19de4e5c9cccdf9000e124c6e95397992e221c44290091e4e3c2499191ad0caa1a4c7028d9b1c3237e46e9805f092647cc23e8e1f079e16249125389890200029c3cb5103b60dfa469c8d3112a4e1c064c0a3024203229c3c51118692dc62bf856316e14c6698c88d6a70b3e8c90f5383894e373a9c0c8d70776001a6f0cde11b8e12946e54de1891e124c6f04cf58ee605ec67a51c39906122464349db9a42122469149bf829a046a0a4c1ed03d205221bbc4a91b5d02760f581ed06ee26fc11a91e5013a00a44ed93810596470a9c0c5e90bf614141fe81e707e6325c70a9381065e35441818a09018627329c0c27f0e7638124edc3eb07fa0be44df81ed03d608d401485e90bf64794282809d06ee079c1f993911396276c64b8e151b7202f426a89ad1bd24e044f4814d06654e06182814d1991276e1f583fd05f217a42fd81ed03d626fc8f28505046a00a404e823d06ee0fcc9c1832f270e4e024dfc37707d60ff417c81eb07e607b44df89db13f64e449cb8333065e08dc0148447270a4e248e181e7139602f40a689aca70b27ec0f389cb192e) (ReplayFast.packedGroup 6 0x34649188d2c94cb07ac0f68447008e00a24d8cad91542030c55846bf858e348205bc0b70d7e371a4d7c235008a00a235fcd451916020c049809d0bf60ff41f585f103da07a403586c10d7e04740908cbf0236145c39582ff0dd626bc17981ab04c623744719009125e4c8c71092e1207a37946d686810d2612043728047128e1c343c48df0935f1b0403581eb03da47944d78dac8d7f1afc04185fb0be2051428c49ab85e61c3a35fcd45010607ac0f681e90d7e046c17f89ab23ca36b4360806b135f098c4718297125e3794243903c93571b040358c8b0106024c1fe81eb07d607b417981ab058e26ac4d682630052237402390091c4236b235fcd451916020c04983fd03d60fac1f981ed065a32fc18089b1135e00a402282f303560b1c55440838d7e02dc6298dc700be2994049926d1916361c0418bbb24c2351413f8e2903552eee35f80b71bc2314a5b4d2611a7929960f581ed18ee47944ed4a1587d617a43728a15054112de0428887233e493479c40b78ea6024a041c5fb03d6079c2f481ed1926316c6f28dcf005a49b4247844100be3bf404182c71a5a08d48f284ff096e36d45898a6514d202dc014804f19d648dc8cf839f02ee1162041cc9318b637946e7926d1dfa017c247802d0bf607ac0f385e903da3e8c696823523ca13fc25b8db516262da45348029009e09546758bbb02f6020c7c684589f47017c247802d1c513bf602f848f005a07ac0f684d51b6a47946968e29a49a307a712c77d0ec9376e329822a999f02147d1921291a71df441d46bf9b0e1afc04988d30e7e382235fc6bf11a64e52650cc791aaa35044958cac96df320c6438c8f24aa48ec64e88071941276e016803319051afe0f683eb07fa1afc17988d307e607a40a6811b04fe0cba35fc09d11a6024c5b793a10d7e04ac6418c9b0066321c02f84890d7211ec498888f26fd1afe469809d16de4e8435f853b01260ff41f98ccf065e0ccc0a6827f1592470c4ed82c7155d333e35f80930a7e2dc655a833d155d1afe04e83eb0bd21c4435f883a931f376c7129209199d1afe0f381e90d7e263c0a68b709a3f1ae483049bf9902364c6c78d1f00be1a5460f498f8d7e234c1f985f1013a46dc0f681eb0d2e1c3c33b8679005219b433a8b6f0bd217dc37189bf0fb2490c4c785a507460a84027825126de1e824dfc3fd11a60fcc199809d03da07ac34b870f0cee19e4014866d16de17c41fc85f703d2168c4df829503ae01526e1cca11b86388469a49bf937e0ed415081c9009e07724dfc3f307f209fc8d98e2900a91afe04e81ed03d61a5c38786770cf200a4015866d16de4e84469809307fa0fcc1fc86e5100e203435f827f00aa26fc19991b31c53072c1db49bfa73a05345ac834115911afe04e8b6f2742234c04983fd07e607b40f4832f137e483c39f8e291aaa332c35f805912b23bf447180a30776323c641849f01093bf602c916c96df1a5c2f485f709da12ac77e846b0e1e1c443368b6f23a54e864698c630e7e024a9b6c73f18c52856406883a91a7024c04e86eb142a38749b6869701121c3426893a104fe4e946198c3d18960b1c710803711a54e9604e8e1d273a4e9263bc031005a31da9d2c09d0d2e022429d809d0dd61a5c044870d274208dc36183eb0bd21b9441d870d0efa28d433f53a18d860fac2f883f30bd229ac29d86e51076201c427536d813a285470e8d870126324c62d8db5005a04ac9b68d2d0d2a4e7c9d08c1ea73f12246e7536d98b64e7c9b693a180be373a9b6c6a30112134470e8db5010a221c8cf8f390caa41846e74cf5809e4db250acd8701260ff41f582f327422854649939f03da07ac8f28db5087e04ac01693a51b9e017c67a808505fe2214288889922d633129d2cdf51c22373c7a1c05f1e8647ca67ac02d00be021444288991e4e221c2888cc520c2481c81e80a301fa197c6a6839f2342068c6864a15813a0fac1fe82f3142a17c436186eb07e609fc4278a6b87fa0fcc39785110659285636193a1012602741f583fd05e61a8c0f681eb046a2854372824d005214442a1920f136d28561f583fd05e64e7c0f681eb23ca08d42f485f7100e15f441d824d005245d40f581e7033a1b8c5358a71142a33d44eb53a18126361c1f583fd05e64e7c0f681eb046a316c9d088c318ae0a543718c472747200c52b53a1846a0ff40f583f303da09fc1268c3f0a2200a461a832d060228129cfc1ed03d647949ce8c4f1896121462b539da73a122424f8dcaa73b369c2498daea70f1cec631437789420dda70ec6a11c394a0e9c58da6a4db04c40958c8aa41f04940958c6ea05317ec2f885169257028c090892a9c3b13b40444007805a001a6c3c74f0125356e6c386cb0d92356a6c3ce290d9a355258cc05f08f927de3758fdc8127027463e80931aee35cc58c8d5f100a3874621802d0952001c44383bb233e40244ba89f7088e35946b486b316a927de40289f71aca1a1c90780c716aa49b46c38d370d5a1abc6c5869f0eb608dc8148d8293ef07ac0f691e513ee346c0148689046e1b5435a8d369c3b024c58c8e1d246708d411b82a29c3b024c6bb8d731632357c04e9233250620140f581ed0052111c6b28d690d0e07540e78cd719fe163c70e5283808e01140218d651a364b1466b5233893a4e1c9ce4b19a466024c6bb809d1ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b7c1628cef009203924e6cdd3028e37a404e8c9703da07a41428d5100d61b044e6903d12620574472888f04c60bfc08d8cc9243e239a4e5c9cb18bd27360a38de91396239e4738c5e9397124c6fc49ab9d764c1a473c3fd07d6079c0f68297053a020c17a8151008203920a3c5fb0be2148c0a3851891b707c46fc41df8d2a00fc7c78f08828f051c64b88db1afa050429188e700ea35446e9852311b635f40a38c970282239c0368c5f03be34bc01880731a2225ee0498df891cf17ec2f881ed03d2046c191851691b7077c0a38c970a460ff41f5833905ea04fc2fd81e70bd207b407580e5009a13f20efc147192e148c2fd81eb0bd207b402581df1aa2236c47391e51b7213f48858dd3023a273409e8c5f00664982473c5230bf617c428c8147192e012c0f381ed11ce35f40a082e101c9239e0368c5f03be35446e988db0262491246dcdd3091637e20efc5230bf617c40ef80750a31077e29185fb0be214640a38c9703da012c29185e90bf607ac8f284fd027e442a0a3c0b113ae33240a389ab1396354403a82790139051e0a38c5f005a04b44eb8c3103be34bc4f48e05094e25ec6a8805d0e72021447388da92f7275c66480b103da07a403a809d063a25ea4f4c9d7199202c44f48d51050a01d404149e9939626ae0a389ab18bd272e0a38c5f00ba00b409689cb0109051e4eb8cc9016201b40a3809d0646385439c89e8935f07ac0f689ae93d30a7470249d781e2273629192ba93972214793903d1ba526ae2528df8923f18d4109414783da07a403681470139224624793828f6b375c6898d55012637f23a5cd77092a35a2165cab3154504be041812f186a01d461f807318721ed448f8295188e0e446198c431122317c16583eb07fa0be41fc83f3076602d4556814d0e95247e0418c43025e30d403a889100ae317c6198c3f187a091c467915f139a1d2e62f874b18a52246621936d0dd61ed43618697010604bc61a8073187201d461f8c4f003600741fe83eb0bd2224414a82f30e1a285424084f90a1631aa448c073187201d461f8c4f188e2464471892f0d82015c23f858f18ad1ed60978c351886316c39d875118c61444629412f989e315c07885fb0be21464041812f187e01dc61c858f0be217dc2d28c3318860ff41f5891f060a318c3da82f918be0b2c5af47b5810601dc6198c4300ae0ff41f587b518b609fc1798c3d058e22423dac6eb00ee30e42c78057003a12443599207125224bc80489752646257c61e8c670d4609ec7ee8c470eb6201463587b50da9247e041812f187e09a44d548919c3a312c2428c390b1e17c42fb85a516da224492084b8912313442768c4b007212140648891112a3c9c48f928508f926ae04180771872163c2f885f70b4a02d455c89ab18b612442a18b9c9357079c2f885f7010601dc2d28c390b1e2be405a8ab918660ff41f5853f04fe2e7c17980c3169504be0418c430d8230cc05180b500ae45b205bc7bf0b4502d605b89ab016a04840928c32816b26ac04180b5186631bc03a8073190e31e463a812f1902323c4b7c49312dd04be0978093191d04be01781d718e102d64d580b7025630d44d580b70256315c05b812b1356020c6278075187e1b04117844100e630e40978c5300ae00341fe83eb03ce17c42fb858f0b4a272c0eb8c3702c600d44e688dd11c622b41cf892f016602d423e817f15e21204242855f05f2251c62549cda426144463149cb816e04ac4d58c390b1e30fc360812f18a6020c02b83fd07d6079c1f983f9188e0ecc1c889191602238c05d80bd125e2d5c5e9847d05f212142768c4a935702dc041806f00e201b44e589ab139a163c0ed81d513ae048465b8cad24f232924ebcc8118f249e463849cd990e048465d49cb98ea048465449ab991e048466040b781060ff42f883f30bee31f405b8cb3023e310c037807119fe0cb46b48d730b4a163c0ed8d3719fe0fcc1fc81e91abe0ecc1c88b2b01f62e0a05bc06d00ea01cc6218d691a6e33fc0168d730127163c75340838106027c0498083016e079c0f481590d7f14f411540938106025404941498d7e0524243849d1b951afe6d38db5092236ba0a4cbbb1b9d024e0f581ed012619a433580288127027404183fd03d60fac0f68cbf005219dc04982971355024e64181ed03d632fc014809d010602dc10c809313ae02240a4827d13961afc55882c71a5a121c51a49cb83ce272c9c880bd02b226b20a4c3fd03ce0fcc197814913be27344f480c31411275e64181ed03d632fc014809d010602dc10c80930bf60ff41f585f107e60bcc13e8a0513ae369c69e86b300d6299410c8d3d0a224b6465c4a059a9a373c360806b140a144496c8cc4940b17ec1fe85f107e629924ebc3fd07e6275c197814913be28142438a698e76375a4ebc51113ae121c6a08cbb0d6a4b8a4ebc1eb03ce07b44eb8a69017a3c42641c1ed03d632fc0148677013a020c05b821901260ff41f58c83190e1c3c179827d052e0a4c63c8c9319021ad4035873b193614446478c6f100a4b1a65fc09d07fa0fac11a8679135508663508047095a08625ddc4851be9299619781490a4102de04180b7046e299404e90290dd617ec2f484ff07fa07ac1f581ed04fa0bcc04a80290cd21c3a56cc73b19351afe35f8c82956317ec2f885e90bee321c1638d249553) (ReplayFast.packedGroup 6 0x111c69584a9046e17ec0f585f10bd217dc0f680510052349403b86b319f2163c8f6892d237a07644a3847309da12ea0ecc55f0af6171c3fc8d32829f053c046808282ef13d488541478d2e1c3a04ec3eb0bd21c44387869f107501be0f581ed0cee19e4014404380de051c6f4865f18be374c2588e050d6637e404e8db902ee34bc34a84810086246c8cf8f2712e647b48e88d11100a074c6cd404380de051c6f4865f18be374c2588e051bf202746dc81771a5e1a5401f848103d6079c22e92990abe33bc021819d03b20d846cd88052375197e6fc8dd300be02746dc81771a5e00fc0378481010e01bc03d809d0972374c6dc81771a5e1a5401f848107d617a44438885233e3c9c92a845d23e638642af8e1f0d321d6c403865e82ef02746dc806f0902051c6f481771c0a12c462f8dd30066017c13f808725e2354232fd1a30f3506b63f8887282ef01bc0bb809f18bd05de04e807b0da212e4037409d828e37a404e8c9702aa26ba04ec1471bd201bc2568c5f005a374c02f84ab1c0a1acc240922c80df02740bb806f199201b40d6431d8d260dbc967406f82ee027418e8d1100de06b218ec09d011e067c078831d00f2027218ec177013a01c40d6c9cb1ba505de04e81471bd207a40d68c5f063a01d403b8cc91ba634440bb811d02aa325c016921f0146221c4428f27165a110402b86bf073e197c83046bf8346481a0bbc09d063a374c22080771a2201d466481ad18be05dc6dc8057028e37a40f489af192e00b408f921f01462a9c4dc888704da0e7c0d08ac4863b06b462f81771b7202740a38de91aa20c74664814d00e626bc6e98d11192e00b44bd431d9aa206b462f81771b72051c6f48dd30d820c744d78c97005a047c830431d828e37a40ae81551afa325c9c28958835b07a404e8057028e37a42f885f700da01c40378159199235446e98d111bf21694360858f23da2cf456e893101f640620bbc09d063a01c462f8033035a35f403a8cc9024a374c0bb8057001a0ff41f581e703da0214443919f20121afc32a86b31e723814268827f1a5e0bd478480ed13f51afe04e831d1ba601d46648177035a35f4038930518bd0c760d68177013a0c7462f80331afa354462f8dd31bf2015c36080931a2201cc66481252726256218ecd51035a35f40bb809d07fa17c41f985f700da01bc664832d1ba634446fc85a50602163c5ce41ad82ee02740a38de90be217dc0ae831d18be01b4038806f199235446e98d111bf21694360858f23da2b7449481ad03aa33ba18ec09d063a3544019817700ae021c4428f271bf2027403b8d111ba647b435982851c090c760198177013a015c6fc831d1b36021c44388850776467c8af8f2712ea374c92a808b018e386470f8e050d8a1d6c4038994863b05dc6fc844d0bd217dc0eb8cef0afe158c5f04177a72e374a04ec6bf1c0a05dc6dc89d511ce325c35f8e05013a236c0bb8db913760c7466480a30d0e00e421f85e90bf614141fe83eb03ce275c62f811f13622a844dc82fb009e09546778abd02f605d422e8059248d275e4dd81771b7217a42fd88e70a0a325c1fe83eb03ce17dc02180451bf215fc67782fb0ac62c5460b80c316d50c760f681e9063926ee0bb8db911b6239c04e86bf1c0a07b40f489bb063b046c6e9831d0d66121c6a8806b13ad26ee0bb8db90d7e381466489bb13ab121c6e949bb82ee36e446d88e7013a325c0f581ed1376047c62f81db051e07546fc8d9b1a5e4b14677417791b6239c64b86bf1c0a0ff40f583eb03ce07b422391e505f605dc0148df91ba612444dd89d5017627d20bbc1ed03d64794697804700a2317c67789e908d2374c35f8e0511ce325c01b822d11b602740f384410d66125402f89d71992028c08f921f15422b6c4438177073d275e0f681e913ad27a60f681eb23ca1afc702804718be0ff447383eb05f6236c04e8c9703ce07a46e986b3092a017c4d8811f1992275e08d82ff063a11ec82f8d50921f2aac0618abe91b7236c473c1471bd205546e986bf1c0a051c6f489af1b721a1c0f381ed121e275c47384d113d2039416282e11a5e282601f8a05a60e249443d8f0893d3275c0a38de9135e36e4343802b00823ce462f892500be4bf2473c6b3028e37a44d78db90d0e079c0f680e701d600ac020804b058a317c697805f1e12239c46749af809a26ba4ebc1471bd212542438c5f1b7201044d7c4ef2215243e35f8e05028e37a44e684ef1b72121c0a38de9139a13bc6dc84d10d7e38141fe83eb03ce17c42fb81ed121e317c02080e51bf2073c17a8d110b4a4b9c4d7490f8d0e1acc019890f1e7127361fe83eb03ce07b407380eb00960bd2487c05f1236239e793930091b702740a3815d1bd11afe0a38de911ce051c6f489cd12c236e401986bf1afa275c67789e91a5e1a5446d8d510512366c96f88cf11ae3c9c1dd890f199214446e98e1500be4c0a46dc9cd0d7e275c67789e91a5e35f40a38de900ba236c48d915f24264e3c70a48db828e37a44b08db90d2a236a4f4c1471bd225846dc803313d1275e35f81471bd225846dc803307fa0fac02489d705ea27a613f8d5100ba374c24491f493af079c0f680e50a7e03b235fc1471bd225846dc803303ce07a40ab8291053634bc6cd869513ae235c49188db19de012435f910a93af1a540f381ed1e12)) (q (ReplayFast.packedGroup 6 0x34f468c8d4100be12244ac86c311221d2c6a2832d021604c404281df110e0b148cf930901d525660068083009a34f46a084890056355443d86b9264e32b21bbc00d01060134004804304b601749ce8377112221ec4ef8925110a457c90982630d82375a492c02b010d224600680830dd61b0c535872d0e950dde0068083009a4e7412d804b0086002434b807b112212d437586c3142a0dda468c6c123c5224612d802b001a21ec4488cbb2566332a448c05d024a0214442915f1e4e484c81e8dd690f70ff41f9832f010607b40f490290286046a3a5c013002a1a5c1f585e90dd61cbc4f483778e16038438640fd8d2a4b7a004c04301fa0024240902506ee002407e8043090240949cf8db48d1305540bb4009801203f46bb86891b6a00cc02181e703da373c02f887b1a5a0bbc02580ed0e96134425b487b80be1a246da80330086079c34a887b009233ac448811d026204946f28cc509ea14440758e09058a1ae48e08f0891231a5402f8033010a221c8cf92991be921ee3448db50d2a00cc02181e703da1d2c04281df110e0b148cf92c901d91d2e08e813102ee3792344c04303d6079c0f68447009a13ec81280ed22160b14177811d1a5a00c43448d4d046e00a46e7805700ea01dc0428cc51a1a221c44290091e4e3c24904893d0d2638247088d5b13751a26018811d00f601740428887110a40248af8f090caa256466281430975162e0ef8d1a84e332ac97a8cc083b3335c0928ca4813b162c6988d351a661bac3ad869f1fb9002607e80430e961bac04e8009005600cc018802f04e21d4403d804303ce07b44dc889101da0bbc6908cd30d4211cc2bd8d2b03b234cc5548f6112bd002603d804303ce07b434489d700120474073817701ca234416282ef124a21ec001400993ae1a249c5800891a313444bd89b88013010c0f381ed1b8e13d40bb814301da32ec16282ef00b2348c04288d10011275e344813113ae221c042805700be0164495813f1975275e09880430bf6079c2f885e90bee07b48cf900913ae4a0c78284d101da0b141778009271634924ebc52300f6010c25d90248d13010c375800d13f61a2426880d713ae467c4bd8751137127ee025800d00f617ec2f885e90bee0b1406a89d720120024692938b024a04c465585110005275e4958887125202140928131251232ec2888dc6925707b40f4805f00ba01646a08cbb0656046a344c04b009201340f380eb023a1a2444380008d13010c804892b19be348434482490e1e0dbc34f8dbe9257467c9c58ce30502372a04ec0431ad2017c49587b5010a221c8cf900913ae027426884f509f635b47828d6493af010c16282ef0012346a3dac1e703da1ed2495c05f0086079c0f6811d125600ac01980e709f63592495c11d0086079c0f6892b01ce05dc07284d109f635b416282ef1aca3c1468d892510f721ec004492b823a1acc0f3804b1a3624ac0268d6514221acc914474b81fa010c3a5811d13ae35a46c1805f14ca00ac4fd4a658bf617c40bb851693f71acc02181e70096346c39c8d6d09ea24ae07582c51255275e08e804303ce04c4534805f0d661cec6f684f502ee03ac015804b058a34c4495d1c100111d2e07e874b12564e2c53449cb858a03b2448c9b903ce07b444880e701da050c17781aa937313d427d8dac9257010c015803300621cec49542718bf6079c2f885e90bee07b469282711b4d24ae0f381ed1b7a09c4698489183ce07b465c827119551d2e07e804303ce07b43a587b5805600cc0188d651a3609c627d80ff85de03b207ec083016a015c07e807500e603fc4dc82710f6a31e46a08cfb005a1acc04288851e4e47b46a447b5810603f403a80ff137209c43da802d15b231f23dac6b50106015c05a8085110a457c91787b5060641846b447b5810601d403987b484e3020c02b80b51aee324c6a68e09005a333a07fc0fd0a22020c07e8075016a03fc1388dcf19263534016926084e303fc05a82710d6641840168c7d0ea2322a138cd690ea2371a07fc8911bca12546e340fd8106015c00e80b5008609c4351892b1b9e35a465d8c870146272c90f888522be22649188d4100ee341c07e80ff05fe0c146eb86eb0d963f7413686eb00ae17ec2f885f7244214644fa89d70e1616b429f853b250d27d6375801b003a0fac2f489e98a1617c41f9884e9397129c6e384810942236c6d3492b8106015c05a892b0d661254860497b8d0e3ce2495c08300ae02d46bb8c93198a00b44bd8085110a457c4958d0d00ee353436089589257010c6bb8cc51926020c4bd892b1c121bac05a8057005a021444288991e4e028c13886a30036007403d83eb0bd2067c49e80791c221b2c7ee89cb05fe142c4ebc6eb0bf617c4397870b0a3214ec3e587c90a7e4a1c07e49cb92f6015c0168085110a22648b542718106015c05a8c7713720214443900904e2272a4eac2690659272e6e78d69156200246914271816a31dc4dc938b010601ec152827100ee02d402b8c77008626e404288851e4e221c804801b1aee34b46498cc51a1a388460f892b127a36d43498e091c2226ee94d8e0c937325ec6e784a91b9525ee24a84931be925ce65592091a611d2e3a58d691aee360c357906091cf1aec9098263061a32ca46dc4ed23511afe29d85188cbf328469b45c785d213d407541d98d42) (q (ReplayFast.packedGroup 6 0x30d461f8063189e310c0978961189612148a94143810a000c0978043001a1a2202bc003010a04bc021814f001a015c0a1817680af000c042814f189e315c0398c390b1e01d461f86c10be217dc2d28057188617a4629848b256606bc27c8c63126224bc63588e512ea1b248fd89190716311c8ec865318ce192c4af87f5183a316c3718c2e829f000c0428c57025e07a40a791b905fe077c62981d9187e313c24580d483b3077c0a7832b03b1077e0a78003010a315c097804303ce13d40bb89af01d600ac024804b189e312c1628c37187a121497a41d9810a000c6318c430e82314a0a7c003010a04fc0974085829e0214047808281ff076c15140ed8d2a2822042c04301da02140f385f10bd207a46ed40ed801a010404140d580d6234204ec06b12fd02160a88176801300fc34a8f088007010c004809d00064e741388de08007010c004809d03be03fc138800303b2369c06a8083016a015c042888522be03b403a8d41242614446eb40ed8be2000c2f485fb0bee010c004809d03be09c46d380d5190e076407f80b50106015c042888720123884692888522be0ddc6eb88e704fe350206ac04303ce07b427a8177028603b408e8cbb05de016406a8d2283bf076400187531b8d03560188085110e467c0f381ed03be03549834377810614e41bb4003813a00240f581e7000600b401784b7016a31dc6388295191e3204000888b0f5e14540ce836106fa32743fe83c68a2b002425b8003005a00bc63889db191e02d463b82951902000444591bd0086027407f8c8b0abe15ec64e87fd24c912de0218009013a000c07f8031006617ec2f884b71a4213ec492910a896f010c004809d000600cc0ec81e703da0bbc13f80ed01ca13ec69e91e7027e32e207fc0310066079c0f6827113b6348427a80fe8007017c04e80090086079c0f68515000612dc13884f502ee050c076811d058a0bbc04288851e4e25cc0ef8cb9241236f225bd029000714540ec804300121a5c2f886eb0ba21c2c38684d109ea13ec16282ef01b6000c3cf832b096e04c46a289ab137112de02f81df16d10cae0f681e9065601d408d400380be01ec0018d21026212da2e8c09d0a2a010c2e885fb0be2055449245d183ce07b4073870901c9162e00e90448a2b020c02180090b16145429c807300ea017c05a8085110a3c9c02f9261240e33ec2c78d488a73020c34b86c30dd617ec1fe85f107e614e4196872f0a3214ec4fa870a8a7317ec2f8827f1fbe1afc920451580be02d404288851e4e457c0ec80090a2a14e483086550d72326c60f827f12e5162e041800900860ddc81480430012020c1bb805f016a0214442915f03b2027434b82710a2a14e4363805f010a2214793827f12e6221c804919f0dca0a244df92e5131e201c5b78dc31c423d0c6d745398cbe277c7a84515816a020c03a926120c21ae46aa43778036007434b83fd07e61bac361867f0dca145439783770a22275228ac5f107e617421bbc5fb0be2162c39741d9813a00240218d6903b20ddc6b685150f6a22246c18891010621ec29c4891808614543da809d1ad207641bb85fb0be240946b28891124b04fc28c48918086079c0f680e701ca134416282ef1a361a54502488980861ed428a83771ada02746b481d900be079c0f686b91eae418423d8c7d023a049c494902501ca32cc8cf90091aca0bbc9868d1a90f71b1400d801d1ada1a5c1f585f10bd21bac33f86e51ae6142c32987b70c9620f23dac02d0f6a31f229ccd8b0a72049c659807500e634dc27c8cfe8a73493c6c5451586ee35b4021809d1ad2076402f80090d2e01ec1f585e91ae612d42238515010602d463e801b005a3d5c0428f431b0622246c586eb0d862504285864b0e16134429c458b822e146228ac043013a35a40ec805f03ce07b43da84fb01da442c16282ef023a346c0428887201249347844377808602746b481d900be00240f381ed04e235941bb84f502ee03b408e82c505de162a1bbcd73006635a402f85f10bee020c05a80851e86221458b8ab71b16457c79386c5132a34dc13680770b4a1f72138c4ab271907662408489091e4e6a06ac4d1139502760068083009a02746b29399013a35a400680830092027466b804b1a3601346b2802b0086002402f88911abe0a2469b80d50d861d2c17f88d081ab34dc6c1887b12fe32ca04ec00d0106012c024804d005600241bb809d01aa09c4144851500be24ac0ec8925010e22444428f2712e524966de8925197107660068083009200ac67881d91a3d24ae6cf8cb7124b1ae4993489181fa47ac46b45159b4e338c6918cbb1b261a54092851484e3010c04e80d5001a020c0258049009a00ac2fd81e70be204fc28b84f501d60b14138805f010e221c44290091e4e11ec32a86b91e1234c2138cda719c6348c97a8dca81ab0034041804d273902760068083009a4e74021800906ee1b1c2f885fb001a020c3a5832b0d2e146427a808901aa24ac162828900960124026802b124a221c804809d19be34848d68d8e813b010c00483770d8e17c42fd800d01061d2c19580150d2e146427a808901aa24ac162871700960124026802b013a049413881d8813b02740ef8d22813b010c0429061110e195435e919f20123c24690809d19a50dde1bb800d0106012c026802b008600241fe81e707e6) (ReplayFast.packedGroup 6 0xe4483d4b1798a62d845268a5116561c8458b4b2b86821bdc5ca82af18fa231464180ef0f7e2cd45958c0298fb103c45288e915b20b5c37d8b0b01622fc420a818d183d045e08b927e98f307ac1ab916898a72944629872118f2092c63e8c8390be302a63ec09f0dc62054153878f2015314e63e8643082646dc1f7824b18a60dfa640c30f07c20e7263ec0ef0e42250463cca4d14a22c5e42f8c0b162e139a089c6dd18690436089810c98ef09540c8838498eb231447488a905a20d3c11e837e98e303ec2148b1498df23ac45e4c6b81e21002633c1b90741043e087802892db46844b680750801318e47e896d00ee086a62fc2ad08052c5e3c78b1698a70634115410d821a00a2623c60b1061310e1ac8764987f0d643c08326987b132c3784c3986ae00a261bc647036e086a618c647186130d63c788109867104c8b4917d06b219fa618c1cb043530965b68bb2983f18941044b69832a2da259ec7d1167930762f98516982f45f495e840297a7092c1524bbb81f6084a5cfc1a904192c7e58f85151849199e33386630fb90e1e55e8386973b01342394b6f8c86212a5b6c85f07b2302a5b5d1b117292da6230858296af191c21c885296971ca433f4b3d8f9619fa55bd1b106991bee37d8ab6965703ec58a4b179032204c36e84e6962b18cc10948778a7621da580c723098d2be638b80ee95e306a456ec63304212b6e0ca858295b3184c9b34ac58cfe2ae413a83b4957f0d545084abd87ee0bea55cc7bb0f8a19fa55bc0bf05ad2ace0c6841504112ac612582aa955b18f428e48af885222ba195c4870655076601d81d89557124c7a14aa9891a47c24a9c49d12a52a9e243921881a3014406849ab898a26aa4acc62b12b1050e3428142954310cc9a54a6b8ab64d6a534c08f26b929962a99354942b10548ca4a118826456a283c4a90a0d079601d91ac80c7018c925416583ca05923acc81f0eb1244622189108987110c26149db868a276a504c40d13ad197e31c865e924b105c49248d188222342444c64311111a2630b86888b8f055c2e34a0580d63d424fdc49f24a926be2079338927b01a449e43a18c8a26ba1bac6a3074105a61ba8168835f1a940d749f58c4e4d8a4f4c4af251d277e02991cc93b710dc394826b2305275e308937c93ab46a481282f2832f065c10449cb882e06543cb8382937f099c89849bb8c764c724dcc60d26cd14563088514935f10d408c821a935749dc27f4995838e4a424c7c35508264bba436c86d042125fe1098e4b027125ee28e85e50ca525ce1a0898692b316bc8b74947885e396a4a0c6470872213a495c5e10bd61e4494a4929837210c41d949258f1620e2473c3f707ce092c17a48e5882644dc1c048d18c2607e2444c7270f7a212a344c4c50a7a140a27bcb03017a2f7a25bc8890d1213dc5f2863b086e10e4596842107ca468c25b8be8912314bc09b44b7971a2b2407d86530a4614f41128bdf096e2c0c37a887a911313dc5f2863b086e2e3421c8b2d159203ec21085e30bfe186c30b861916062f7c5f480bd082207e445b915704260834319819f17c6169c3df86bf90be2f9a344c4f717ca10dc5c68439165a2b2407d84210de61a245ef86bf0bfe185430d861917c22c0c5f480bd082207e445b88c122ae266c10988310c661d9c3b9929317c62eac5f383d90f6b1efc40946bf89ee2f943da868917be1bcc21b8b8d08722cb456480fb084212dc35f887b8c2202f43f2c137113e22848ab893921b6084a3dac4f717ca18ec29186528e9701d48d546bf844a2c0a344c4f717ca18ec32fc6170a7a194a2e8c0510ae6251a27bcac908720fcc1f288250c92197c32185d109ee148c2968bdf098a1894940850304121a842b9818b2405197e21c84ea8ba310e45968421086e2e3456480fb0c5e084c46488a3118a22941f284b7026e174458185ed017a2d645ef886317d2192e38486e88ba310e45968421086e2e3456480fb0c5e084c46488a3096e04dc058915712c60f942e8864d10c621945f48be70c4e4d8c104878917c2072c2d78be30bf71efc2d445f18e4219fa2e8c5ff0c0208240c78be08a73063c1044515817a07e227bcb2d084210dc5c68ac901f62f9431782131192228c27b8537159113de0588ac9086e12dc09b44e78f7a497225bcb8d067e2b22200c43924a50e361c6830e8743012c177825886ef139c27b85fc865700cc34386b3010e262c4438885233e3c9c22e85b31631081e09f91f683bf207c410915c83b315941b7818082d305a499941af80a24ae20bbc61d098a499a0a7c69f2421050e35887e50da904be29d879e81131fe436a408589da1c2a02bc0730391000e00180572575000e00180850112316c3a78c428113010c02b83fd07e6022419986eb26e20cb40a18003010a04bc27a8c57080217ec0f585f10bee07b434b827f12c249043858c3d1896313c162803f090a466c2af85610ac6319c61b82890092081c62380290f164e8a044c003010a04bc021814f01121b1c0bb874b0d1105de9b68c428113000c0428c4318b64e1c001808518b6053c0a1812f008613d402b8c3518ae17c41f986eb0d961cbc62791b300ca1244359847b125e25d44af8c670d3e022417782ab0742213a0a7c003010a015c61a8c57188630fc0318c4f029e316c2489152829f000c0428c5700ae)))) (q (q (ReplayFast.packedGroup 6 0x5c45ca8273014a2cd421480fb02e22d8460686f7055e0d8408e818d154231f45f288a1118a14d41068139033e334a37dcc0f0df602944fa878b142b216460546fb8df6087405245699272250c26e85d90ad11bee0b880a5172a2d0c5b086fb166a078c1578a15181a303c1a7881b081e282c5dd427384e62e5237dc767014a10540b8818d181a2e545b08c0f1036103c13982af08561bec5f88625043a082459a80b103c631d45dd4a0f81f6283a5a6c60f0dea20c2507cce31775282e46583e2935f0a8c1558071236502960528b0a922f245c270427386762d82052c0a504e6105c4d788b1107220ec37986231b7a36fa44cc0fb0fc9115662f8db8814b05c45a68341017610345078a0b04e6105c4d78361116220e441d8ba30de617fc31189b9174222dc45e852f114623ac49d897309c204ec26f82d705aa17640528059006211541f0823d070a0e040b98355170a0924467889910d204040d081649b7b103405d833b055e36f46e1cc6f05ad09ce1398b0a98c70644631425d84be09749894db9881a0e041c1823d02e636e40f9427383c226bc0b88c0d172a2d8440d840f15b202ec19d82af116e22f447582d1047a0e140c881851b860e041f28a4d14a204741394dc78f820eda6e1c34f06aa22cc2118bca935f2c2c4d78dbf017610343cb8417172a2fec4dc88bd11d64cec37986f90dd22fc26dfc17116c116763d585510b6618c42ce49af82e230345ca896996c22b6419d82af017625a24cbc6f91dd9071e1aa81c68df7103c4d789970df52f76211842b17b936f620689b9163d0eae1d5808692d322f447589689b7331bc168438d918a232445488f30719366e3d388169a9b23046a64b43885210ac5a149db8bc215fa2eac8bd11d60b520b8c5d502e227d42ea84130496366c13686ff0f2a1e143c58a51149a302c33f89db1b0d366e2ea879702e2189c209821d031a2fec5ca8d55166a08245f880fb085202c419f87e50de64cda0b8c24b0baa0f545288a4d161605c48bb8a1118ee0e145f8835902e606542978611017a07d45fd88bd1276366c37987050dfe137c239867f089e2f9404f86db0971366e2ea81711b35363e3d68cdf8aa230f6319886c84db0ae41a282f482e3175466f811d045607a42ea8db9181629342098d8f16162fc405e811d07aa1754297822b0f2e2fec3068db91816092c209817106fe05cc0c881cb03ea462c45e8339114604dc07884011b0d05c62ea8a4d14a20f54125841307de0fdc473834510b2303c13683d51ae630f4153809502e135ce3908d72987b2d5c3628c3d26d536e61ea824b0baa04743c58a1118ee0e141f78357149a2944139c273045536d65b9813a9b5b46e400691229b3f03c409b4d9b882620e26c9cd87181509ce0e58d48837b06f41394d8f8dfe20cc6c38d8b9046250407786470d9233026c3c859181d360e0ea82a09afb1b2c3974d778c8646dc4278721167935ce393936a984b104c3ca8705107121ee297887a83eb02f40fa4b6d882214522eacb6d0baa10dc41e45d586c230346128b6d07de104c1258a1106fe1d9c0b98b6d107a2e5421c8b3501f610841f88c0d08260d8408e8aa1032a06346b98be517f62c2c45b88bb1182182c2089157128a266c10988310baa1bcc2b7856d05ea0bec24f8339016234ba6b9c173031a2c2c6b6c41122cd35a62ac87b90f02310a6b2c63f26a5357e36688169ab71cb419b4d558826063460f4d5186aa0eca6a6c99b1061352608792b49a6b104c69a4d45898a14826a0ce591e1e047c75f4d3d8c7a145a69bc3f705e5348e07d8b34983b18f460e4b6d9a462db46064d3584ae1a641c04d338d8a1f62698c55d0bf934be4688b73026534b63d388129a57190c44485f1236d34a642b8a949a4b314c4a04c8b857a30f20b8c1e9039e075495a810f06ae05c42fa840284db07a4412896d131e0d5413681851915348e5268a51181a217c41e8c0b0c8646dc427872109ce34863c78d1f8dbe206268cc6e3054d344e3718be49a231e9c4224c9781f62eec38e8c971191322e2098403191606448624d0d84ae2392683d269073933fe7638e63023e3c6a67dc2ab054601c48d54c33886e30ca67cc7c11281071e0e383b699e3461c2d24cefa0421de24b6c647087225b2618c0ef18621c5c078831499d71f4c4294ce38e3a4d1266fc4170c95335e3c8819507092af62098abd06fd334e03d81dc999f1ca41904c338e521c8c61947a58f821e9441d4ccb8f1627d2664c24b070933161608c3c983b30742d247e58a5e18243f24cc1a2e6142a631c251070925b64b68c6316ad1c6615b8719062932fe1f882fa9977099c4944cb983220dfa65bc1d1074132ce0e481dc995b1b8c40c4cab837e16a2654c44f09bd30e611d8c38994b06ec1d04ca190520af42014c9d8826095c3c78380977718d45dd41b7836e34a264dc7c12659325e4798316983f038c60f4c938f020e0a645c41308060dfc12a90c4990f095c3c783849173190c8db411591722322087c115021d314e35b84e6962f04741154aa1976620f46128b1718a62d841a086f716d60d545508c03055e31f446288f118e22cd4077892903721c5c12d840101e20c4a595c42904252c5e5e591b118a62d8437b8341172a0d34157842318fa23144788b171656250459a4b2b884603ec106830f072e) (ReplayFast.packedGroup 6 0x155c2b880d32331038602080e681a7038406981c31a910b5612d831280b301645b042b1814a2ecc1df8351116e22f447f88a3026e03c42008641033e4cac6014205813e077202cc0591615040618f84e680b3081408e8c9b056208ac6dc820b0176103417f80a51766292c5278bf117960d444eb86110df214bc45b88bd130e228c475893b1bf20b5416b84e100b208fc08042b1962e0814158831b193602948d88cb71b260e840f488230c46131432285fd02de10d408c937122e60c7c2cf81c506be0ccc1f48c168b3f1df43b0881285630474158822a86c714d45f242b1993608148d882b0863f188c63542b1840a10d40f483390636188c4118645074204642628ca5033e17f42a7831f181e02945d98205103a02ec20682ff1496293c5e58c0306a2109c3d886310ba60e6c1ce8363055a0ac419b8717108a26844d188a510fa07cc2cf817502f2320a1b1c0bb03c20d8a2e9c9011206174c4d182ad19b33364422431f863e3512022c2a3008a0aa2675c7891025326e08e8c9b0455336638b83369937319c1024c7f83721002637c7c506c9226e3ad87d882030ac42ec81010742226c0cf839f02cb05d40b24205840a2c5a635c7030f0e20da5eec43319d50d9631186e910761bf438192c286c70d8c1b24a0f8852283a57cc17b0ede0dc2102c20516c123d63c4881886cf1e2441b427392ae1402102cb0b014a2ecc5ca820506ce2204078827308462f72139c2af04e6174c4788af90629174e05d88a51936174c9b3488183a210021b3c205023a0d34139836706350d9605d840d03c24d9c0f985d306c90d9e15780bb081a07a4077871706ce108c5268bcb18de14545f88ba307ce06e4494840104b603c418988f111ea23a44408c6a98df0d9c2118bcb055e02ec20688bd114623ac635c2d70e8e06e4635813686cf25043d380ef0e2e0abc05d840d03c20d9c9b381f30ba6326c4788901062a03c4200819f03720d948b28bca86cf0abc21c88b7117a23bc4758c3105a233641b483671ac222ca102c0a517660c6c10283db1b252f761e78bca840b2c2c5ca80bb03c204741a68273055e31bc6a6862317ba34b41028c7f06c63b02696cc6f055e02ec4dc93670b9a174c64d89a11a5a2fea1b2c36906ca4b041684d2d98de303c6c9871d108a1e2469642058176078420380a5023a22f447582d70de620dc6c98789040a33640bd8bfa99b33d9466c8362840b012481682049a9b31bc15780bb03c2101c08e80eb18fe3b041b1851517e10d8e203836298df10ac6074bdd855e02ec20382730c461ba441d86f305ae23b445f89b917f61e246c94ba7a67631bc4eb4b8597ba2e142138ba6993710340f088a511d222a40f9836705a10c6e18d8b16990701ac9248a0495b31b8c15449bf928e0fdc4df49698866326a18dc31b1819195e3b38818883f0a8c154804510310d6e1ad89be86372c2c64183db0636392a1efc5570aaa0d7a18dcebf014a107c0f4811d107a10e407789410f6e0c6c4b48db916c2195c1ef8d4c92d320948be8db912d22e545e58b6106a2104408e80bb15b23b0445d8e0d11f6115436f8e5b17f638a440c431b86360d3275fccf910790d8e45b88bd116623ac1b14045808a4d821b1c3e106c60b426f2c8ff11660ab41d08119033e0cb412d839890f305d40bc887887bf0dac6f243a5874a0cb218bc77f22110c4e18b83df06253aee34e82f69c0b29445268bf117f6139c233878d1c09396e0bd93509c9702945d94e298f1a1dfc22a4e218d321e8a70fc78d10313866204860d02f607da70ac23d0de60bd2578c42515e13846331879c863710d418d80ef12820c8c3b1840103620d7a6f2c0bb15b220b42ea4d87835218cc1cd92690421353637b8b4a9977463c1b84c638f1a19fa5a5c61308223534468477b8042004c07347778896111c2be465796c202ec585459d8ef6195c3bb44558e462d2a0b8c6ed0a4102966f28171014a27d43c58c0b2362361a0b8c11d014a08ac65d81711b722f2c1ea8b61161602ec52884351bca105c41181e922fa22c45fd89b9117a23ac2ce883b18c620e422a85e10de60d5c16a810d047a086c0e583848b3b05c45b08de511622fec4dc88b7129202943c58c0b074232948d8819f180616746074cbb87aa32ea6dfced30ffe3b5260bd17d023219148b98dbf182d3836011801501c932e61288cb89b7f07146df4e098c6a10b4108491f885a247a702c61d0a0a17cc2c24dfd9182253a18dc1e9104a0c6c0774df98a5e02fc09d4df18c8e04643968d449bdb1a7434c83849bcb379441e4cf18c7a33c233ac6750cda1f726f4c69f0e1937968d880a49bc30afc9a44ddb8996499a6ebc117065a4d2499a4dd38d461c326dfc26b06612b161aa878f0f022b126dec82924ad0716392872b0cfd070e0e281c3005132ee1aa8cba9b730d045b04ce38092012c1c24cd3882e4cc263ecc83181931d630e91e098bf45f431381e7266e362c37580ee9747188c37486fd1b1502961ea80a49543156c2fe47e58d460e0237dc0bf0fc90296052841503ce1bec4128aa10c4e4cdc5d1843901de45f43758d8a97472a8405289f5266e22c437d8ab302e209cc5288a4d17f6190c6b98ba29567189c5594ba3972a2cd421480fb0de602c43f28bf1098a13d428b4ba188664d0a5a1c37f0d4e0e0a550c0a5043a)) (q (ReplayFast.packedGroup 6 0x266e0f081e315d10d6e30f857c836706cc1ad49018f224bea47fc2b9085e0f4c55c8275065e0ee417488d3839608220cbc621083203740cb48bf817a36d428a489381f625fa440c42b1775219e3b383628df70ba4104464b872e0842318c53518310f7e3dc85590b450e76157840711510e6e20588308273016441e82e71b262cd45268a51181e4cdc4fa869f083a189c052877d07b604e41cd86ff068a19fc36c826b05520a8c1ba86308737303c59a842d266e27d434f877d02720e745e583db083a0c6c5fd86350de62d846dc83df17e21c3c37d866d0dd61bb4078839b18061f843d881a90aa221b42d88d13102d0f7e5268a51266e27d420e862706ca09ac36c8db907b62cd405283df04120dd427a82a70e5601ec04f8be50a6a25fc078851a87bf075467a82a6873b107418d8bfb13ea1df459a8a4d14a24cdc34f8267085e0e741ef81c5074118c60ea820887bf2fc43798b611b721c3c37d86eb058245ea1cec3db083a0d9463783078db2205a09cc3db085a29345288b95067e03ec5078bbb192e0abc464825b16c2228c37f81390cfe1b64183439b8c7a14821a7c0dd04110c1e15482e3054d0b9e10e805885cb106c46942df8836100a02cc34f23620162139c1cf08010166585811d00b208aa069c33f172901667258059069e034c13983e50c8e213c0f0841b080a2e54606881b05ca0e745f8896d179614541a88423116e22cc2028515117a228c05e841b149a29445ca833f0a5e224463e813b01e20c1c3db807b05be3502172c41b1ac225b420d83e50c8e213c63e8a4d14a20f943db82df05ca1c1c69542e58f6e293452882f7049e34aa16fc3db07ca0bac15186df1a5509ce0528bb301a6016417382df05ca106c1398c0d17e202f437a8c7d16963af41ed836b1dad09ce069805905ce0b7c172834f07ca106c6be896d18fa293452883db0c8e46dc42786c90e42349436f82a7039e20642cf827281a7034c58541df849e0a8a069c11d04560e6c069834f00b202945d9839d17960d442048bf10a2a22dc5ca81e1023a0f7c19f81de87bf25040778b951796108c5d98351087207a44128c0d103622cc15684030ec60d7c00f801101ce0be417986eb0d461c2a1cec90117290e6e08e822b01a60d3c02c864b07350d8e204836287372e541cd8bcb084602945d9835112da191c21c81e914a22094606863117f618741ce80f1186e220420081cf098a0a840d885fd049a0f7c817439d814a2ecc1cd8bcb06a22e542118c0d0c620e745fd46318c26206c20481e10ee638640bd88b71176230445988fb13360ab45c2439d873618740778717181a206c5ca8bcb084602945d983510c8e10e40f4840903c2209419f88bf11250e6e3258d6081a70474069822a86c7070c70c42db8042006c08d40d3961602940698bb2856310e441281e922fa34b48d1413980f6027c1b1813881a70b6c0698059069e0ce42048b9517960d440efcbcb084629445278a4b03c210e441281e922fa20ac42080a50c9603bc4a08bf10f4e02f428a852f116e22f447f88a3112203c42008721033e0e6c1ce82b1163e0c1c12f886709ce22cc4d3868103bd034e02c8b95069e10e441281e922fa0b6c19c8631079e2d245fd80d31c312d2621c882503d22d22069c1b9080203c48bb876719f2302c21c88b7117623bc4a280d317f605ec306917118061f4c5ab8c67077130c63df920085b704741158b0b014a2ecc1a78d7d05b6016245fc2ad08060f7c28f42db981a250463e840903c210e419c80a510362e545e5842306a2326c15682dd057a0b6c1f188a9117e23c470c85151862381264dc3db12821edc4b68439104a07a48be840319360d7c0b6840101e234ac12786df054e01ec6978d8b903202c434f82fa9afb0d3c6b0ccf918f9353639683a09a5b1bfc6c54cbb884641aa65bc6430cfe2cf4393885298cf096c38b8312962f1f4c900434f981e0d3c58b4b1f9766302c1df8bca93470d741da43a1868a099c2179182869f01641a7841b1079046621a811926e10d3e6c9805913462c2c21a81e9068a0ae441e8823080645f41a782f3049a0e821a7c83d0c960c6c0f08c67014a2ecc2048b1f069e22da64dc67b004e0d7a1d0c435074205b45288dd6869f2f2c0f484350572208c201864b068a04741a7835f18d7007c00880e6869f109c1a78435103a1df43b18de5077a204a60bc3f92211224619f8890941f0cfc5074b1f8812386458f49a393462c5a5c2c8311c2a0dca5a4d17d01a5268e6c98b95181e268c02c8b0b014a2ecc204883d0836192c5f88515117623ec45e893b1146078440e8bcb06a22e1445b88b306362fec0bd80bd0c22047419f871d0a5e04dc09d80f1060e01ec3228c1716921b8c18c8be50a9a113c83f4b4987b6106c3258b4905520aac37f83751afa3b2a60bc41b06362fec3258bf117960d4460b82850dc60c645f2854d089e413260bc3db0836192c5a486f305c61bfc27082a71afa12fc2904b4987b60c6c8d188390bca1d9c3c38373047a0a9c28c85210a9a1b2c8d984b9001a11ca4ebc41b0c95268e5ca8059107a106c3258901867e18c621880a516162ecc5f88409017a145429788bd114604dc07885d383724ad22cfc51125690c6e30f8b4885af0cfc2978d9e838705ec65d40d383d2208c3228623098a17f48b991770e12) (q (ReplayFast.packedGroup 6 0x10e452543138c3e190c35b88372346138c1f28727236d0c1e30f836685cf030c37c85d5141109be444864304de1bf435b42dd8c6a455c4ce88ef04222114188819f262909be1b2810107ca213a0c5c0c30df22e9a0bfc9f5265e4cda09cc61f09c620ea091c76f06c502ae38e863503c60d44213881d067a0e7415789a1118a02aa069c26702160cb2055c8f1108a192c188405b8d2e1a7c4084019803204e48d880d280b309bc1544019814a0b9c00c812305ba01640c589f5266e1a7c0f381390c86189c8d8811d00b6212c3908727015630dc7928f1b0fd2302a055c5131e0202aa02dc69f0c4e10740f7875b0f42157c0c7820906ea0c1c0e881db062630dc77f8f031e0e3c6c71c81630076016c0bf88ad110e021c240849f204a3c5a189c74b22964894152430799f61b143728b49013e46840ee42dd8272190c02c81e7104a10cc42791b70fa21c840c5841d0c4e45f46604123814a062c00c8139062646c402c89f5266e1a7c20e81e70272209408e834d13ae195c17482dd060e06bc0eb81cb03aa1e849b4875f080610cc58f805913ea1d7499b869f0c4e0b9c0f381390c86212c78085a70a26142425a86e5064a36fc076812312f10c965a08c2f17b606a41d4431380b2062c4fa93370d3e006409c811d0eb61e8455b8307831e195a16ac6a70f3907fe3108a648317006463e4133864a0e9a076c0ed1e5a1ffc79540ed9006472a055c2db183219fa00cc1392362006203bc6a304b1006600c80a502720164076862713ea4cdc3c3877d00ee2e141ed82ad023a04e402c81e705ce062c07688250db207fc0998643015507fe02c81e70272209478a8f250c86212c8b9872113ee19fc7878393144d062e41282db0c862224055c84b22e617c203bc77d0f0e189c20e87c10f7a202440389af06ea08240ea8cf505521bfc2c591aa803303b41738c3700322e145e583db01563c547928393072a3c3c7818077060e46ca055c139003204741738643109e0fc41f2884b00b203b461b8b850e42144c38b888905b62f2c1ed8b950846294415686e30dbe19fc0ff860f0b521bec46488a311e60c541578b61183e1c2c31882f88033047417380ed027201643e087bf17960f6c37d88c71206232447980a50f4e300c5288c37172a006478a80ab05aa201c7918f1b03163c3c1c88f0303962ecc1b68efe85ab1ef43e092331e3a26bc39b8743049e3c8478f86eb09cd02ae65a8cb107b63c5446488f3084602ac4038f23181a20bc5b082af0719062e211825b1902163c78c40ab9e3a062c39b82d480330f6c3df87b70f82079c41282db00321d2c3218763062610642b780ab05420aa412786e309ce1534056c721229902ae3218825015602b442384028627190c3df87b703ce20940c586e30dbe201c2738d2b0d6e132c1f287110c4a17f42ae818f0b064094104418b87b6107a076c139236203b20b4cf4706e63ca2076c0ed05ce30da099c9e701f62832076c13301da2e14189886d07b6016408e834d0832079c09c88251746189c4fa93370dfe195c3be82e905ba060c0c58169102e100c36c88490b164d248b98a4d005121b609980ed07b6029408e834d170a0b9c02c813914a22f2c5ca8423102e1b8c148829d0dbe23e419a863f07e2250c0da872110d9250e40982d903ba48040ff87a290db10640cf81cb037e307c385886d05f6227c06e80cf22ae00a410689e691f30f6c09982e7102e1b7c14886e3172a03b402c811d069a106409c88250df6190c39088c9109e228c1f8886d183e13140c181ff0add0c4e09c80ed023a0b9c39088890c86144c16d813307b60d345c2805903ce209418986e305221b7c47c862722e60b9433f48f9827204741738643109e0fc444482db00b210645288b950cfe183c2d486fb1192228c0ff8c1f10db1c2c17d8631816204dc448863083ff079c0ff8f011025183e1ef8056862704cc156c3db102d04ce1738c3701da04e4423882500b204741a6841903ce45f43db8b850e2e294469586df0c1e1efc1ed82e717962e5421186fb1192228c4798313062a096c15682a700f6362c09946fb972a300c6388b348c1f08d412782e318a502b6047809f0a9a02b22b7c41903ce189460f84c5031e34c202bc01900ad03b609c80ed16dd0dce1c98f1281db04741a68b8505ce016409c87b70f7a0dcc61b80ec86e70f6c20c8ba313ea4cdc37f86570b16201c17181d523560a9a076c1390f7e2e141738bcb180603b40d48b3481db2e145e58b95084604e43df8c030f4e029408e834d058a0b9c02c8c0d0c1e05cc0c78b3517662fec638863306a2102c30587730aa2231443688f91286264c2d883730ade2d3407646578832189c37d93368c1f016408e834d0832307c09c87bf0f4e0f6c0528b8505ce2f2c5ca8c03181a108c40d8b3517662fc40f18c7106a2102c37a860f118a232446389a71152264c47989031062320432b836b06da0c241488f5c986f348c5ca4aa98872079c412841d18bd0ea67e08fbf1d6e3f1c5548fc282db0ea40b64019803e006408d487b885203ec43d4c198b16008c08d4bbb8d4a1e8a5d1c7050f0e20e25c2c96902712d2615182a1013e1b92574c36b06d23dba525c1e9104a45f45d14a0f9ffa1ffc7ff416d82da1d8a128c3d504a2025415047638ec60d7a4d3c4251b0d07ee204860d03f5) (ReplayFast.packedGroup 6 0xfec1fa83b3018e0ffc2f78823104a17d411a82a90d3a0a4c3d886ad0db21b0c19785ad08fe36946ae8d8d1a2e38ac1c88303170e2e2442a8b8a88ff391c1fa83fb0766288c23f8a6d87fe0fd419788251ad6350c6ec83930606289223fc3ff07ea0cbc412847f19fa355c1ca8597144a1c745ec447f904a022c1c988e3125e11fc68a8a2506063402512cb8717061ea45c54a2387fe0fd419783fb0766358c69d8d031b2a36841cb85971e8d1fb61c987eb17991ec611a83fb07ea0ecc06382a90d3a0a4c41488270d1619fc1fd83f50766115c3d886e31446312469d8d031b2e36543f68d90944717bc2fa85ad144633f46a18d4b1aba16341ca8a249447115c2f785f50b5a288c68b8d0b13123422511c825072228b45128a290f5231b46ef8dc51c061fb601980928f6317bc2fa85ad07f60fd41d98825144629b453987b11b4a35741c88d1688af115c62c8dcd091236ca22bc457189a124c6d54457890a127c62842939052209c2f788250d8a1f849bc867e818f09f41478293018e115c0e787ed07f60fd41d988270bde20942fa85a50fc21b245eb8f211ad52f5e2488f50923734ec6d0891b24251fb60e78457018e0a4c147827d052e17bc2fa85ad1e4a0fec1fa83b309023d0c6f18dcd262e36546a18d091bbe1fb41c88591204e2f5c672857b10293d466ba873b1bfd3d1e1818b828fdb1fb44028da49bc712442468d750e8a378a7a1cf43090e12446d94f439b9a12746d54457839e0a5c13e8d4f052636646878dd10d8207546fb928b19d9031e14b827d0526115c063915f1b32353c7a181cf1a1d3d0e48c8dd088af09f414780c70e9e115a48dcd9500d634ea22bcd391e4e40f46b540c785260a3c13e8297046a25c422b8d7b1a72358c48d8d8d1aea1ad494b8d891052031c4028d672436255c6c086c90432361439c8d70923735d44c48d6a88af0a4c13e82970e9e36646a78dd1244e0a5c13e874f1a9e246c6e880d5052e384c13e8d4f1052209c11a83030602382c66386c90a22379c6fb868b1b6e12cc51a867f0d461a9c70384571c1d1a2e4148827046a111c354867e88af1a2c2b084d308ad3cb640287ef1c053c9635986b51a853c8e3a88d469e431cec6ec4f1f8ea237ba78ec8011e09378e6fd82191bc5333678e873b19993c76793915f2462355c9048d429987352c6ba923119853c566e88db709123172789c6870d0a3702788c6c100c645840044f0f8d4a367a460c93f11822822782c687090e4742781c6b50da911fe034859708fd3bfe4038188874b0fdc1d24c33904a30ca77ec4170c324cc24c1c4c5238d1de6019868d08b9196e2f0914a87870e441e189050ef2457c32d4779920e24144c1915f0ef1237e01b82c70192225444b865511ae4b8244ac0630192225446f414d829a085402b4921924247ea76ac02d24e93b2e36090229d8342e424290ae8ef31de432e92da9d7f00fc9724dd7807e15841b58dd725c93af64b582489d6f3c9c23f4e5b86d643c2725c749219538e631b914a9c2b18542be85eb8bd6194a702c61d0af937e60ae81530a01379687c882d21e9378674d882d1d3d375e810859c9b7325343264db58c2e488c3294d9f8c2a45626c5cd6d24b20842080c30712821bf4080484d886e21326c3c7270c86145a263c6fd098d35f63818793107d358620481f683eb18440fa4d4187b632b2698c62126a90cae02f832a9747106c5d14b9f884a2e7a0d9c3cf03652c061608b00998b04446f047258e4a33121fec3fd00061bcc1f582f8970300c40d54427884e2e02686c6991a1934be73b84991d3134b620681f8865307041944c67881a319a66bc3d919ad34962da85bb14fd348e008800d19652d4e5048b5286af06141ab4d138d4a11ca595c0fb165533fe31e85a48a2717ac2894ce397fe16bc6034c9b99fe326c71f812b1d59211e27d884699630b0c3784387870e11b260fcc191cee307c74c4c9b8242049471a4c97882e20fa2e9cbeb0b763002218c4310ba532061f783e5070130de11a8c3698df189c41f4c6788222d92631c5570391317e25090ea98a7181c4c34c19983243cc244910c986f08e417a4c2f983239dc60fc4871d09306624a84a121bd2f6e301860117d92e9e67191ae86af156c1ab4b9d85920b1c7764b858d36480a5a0c6050c022ffa590c7ab0f62301258fcb1117ee02f456b438780a60e1a57bc41726d620fa307c5e10c1d09ce139822a911b08d444648e7846a239a55bc46f002619fa532d0a3207e3ee47b685d520e5292e5f185c11809289e5788a44941b2c945048ae693cf035c014435786ae4b324d7c66315ed25e6023846e9287003c006811a91f318143038601164123c65f98b6314122c32473c237054121b68819125092a3a42424c6a108d5211e3508b9c905f064c10847d1904a0d5495647bd8cce46423b1c191030a043a3afc6a50f350e1e209804d00a20e1a37dc8e707aa28422b7c56f180a16f45fc46bb817a2baa32bcb9315e22e02325caf1158518c6302860317e9183e2f2851680db01cc03681dc8b17162c5fe85bb17cd17c681f83911f71175635d90268b1717042de8be08adf16dc2d78bfc8a2717cc290441f8c561662201cf2b1cde047c769405987a6026436c80588753178c3b2438d9c320dce92c8af086cf1dfc6314363898a036c29f90ce864b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49bc67642e1818e113478a82e116aa381a170ce0f0d2205041f683fb05260b840e5838285c31bcc707844d0bf2179c2fa8259009e012c6768585192a14141b6856709b22ef2149c03300ba0b8464a84d923fa3ce20a0c05d018e209c41286630d5236dc0198dd11e2a1b040a085ab07161f842c48ea71bed050601991de8057024c0ab802b0d16353c0638dd11e2a0a4c41388250fae1f642c4838b060500ae04581570126353c06382a90102209414986c91ba2382c01587db071648ac068c4931bed00ae2c48df709263a9c04e802b006600b40178cc71b6e3254676807305c2050406891be8527055c0498d4f01aa0fd41fd83b50fda384a049c08b01aa0a4404986d90d8a1b6c361829306a6208c274c85f17d10d4e41188251842215c611429387f60fd41da85ef0bea0a4c6ef85a314d90a4e1fd83f5076a124c70187ed1a95024e11a869d0522022c06a8081018e20a4413868b0cfe024c6d5803308ae209c412829312360d4a149cd431bbe23dc47183bb24d5024e41188250526122427480930fe2208c41286b10f562a6442f8a9a8f57208c3d58857152d1ac61fd83f5076a1ac2049cd8d1aba024c9598e2a89d30a4c2448823104a13a43f8c6e314e2215c53944e9904e20941a9c7d703821f62181d20b1d950a4e41388251a7e1b041498dc506061f5c3ec85890716115c8fd84e916310c0e371845714690a4e1498d3e8117055c06a80c7046a3174148869d18a2022c345835281173104360806b188a0ffc1fa882507f61b6436286c3076a31b41978c6501160e4c18188e3144a24bc96e435398a2310441488270cfe1fc463684570d8201ac413882512361f5c1a987d892371b8c51a47f198820a4e1fa83fb0f4e0e4c1da82928d631fac5144293904a28b441188571455055e06a80c702ae0a4c6208c4d0d623142398c141235d1ac678e848700d649c2149c157018e1b4415486b10526017c55384950d661cc43f7c49500be49c2149c157052636aa398d21b16aa36ea149c6b109421a1c0198d431e0625d41dd82931b991ac640080d489f347f41a14157818e1b4415480d509f21ac40ab8731100a1fec700473181aa031c36882a909f21ac40ab87310fde1a0c3428b551c351fbe016898a82af055c2bd891a8e63031c36882a90e621a2c41186830d0a327c70d82e109f626ba398c0d5018e1b4415484f90d62055c3988495253e3c0a398c4950d16352c398802d18f60b844ef8cf51ab2257c4b889751e4e0eec8f980011aba04743648d5724121ce46578d4709de2e9a398c7f113160b8c3428cf51ab1055e0ab8d4b19aa20140178b550fe1055e24a805f0d16055c8fa8495005e33a4673898919ee1b2439c8cf282af125434580530fde00bc3988ce902ae0b842778989235e33dc65386c9013a33ca48dc4950d161ab435480530da2031c413882308e64c5c3cd87a309761f8c125837d09de13b42a487310fe2263417f834c8fe3354c341898a8fdf12549024731805a00bc63946b189f2031c36882a901aa3104063868b18b212444c48c6d0d922e0c63244f9818e314406a80c70da20aa43458b551a86375402e86830e6237643648ddf14462602149c4a924d503566ca80d51b221a2c0638c490526366414886c50d86358c6d2891b11c624bc8f98d968527031c36882930551035606380d505523664149cb550e86367206ac0c7189236542448d3b0522358c14986c301a90a4e6b18d3b012603569598da0812720a4412872f05fe0352040c293010234ec0498d0284cb25d41dd83888127031c62482911b32099402e8d9524e236540638c490522366413286b5104e208c27c8da30126092c17182d51b3a1f8c90d44f992be365a049cd9519ea337401780931b2d09962548d9681030a4c14880c704ca13e43588d4f00ba23dc47183bb010236dc0198f15010d02061488d4f11ee238c1dd87a70d1602044ef8361121204b63f88df681030a446a7805d05c232540168081023e04b46638de70a221b3a358c265052613e43f786b116aa2e246a98cfd0d062e2c36a89711e4e24f46a14b8b892a350a5aac82910462d525c4c05d0116457c4b888e307761fbc358890906c22e1c4c08087000e486c340802b04b20b8c1708c98970f12a424a8dcc89f30a440638c5d188230ec62884f9092231625c1c82910461cc46308b5585c6374a4bbcf0518a11ec63f18b5518b10e26250897684cb0a4c14883fb07ea0ecc06387b10d16115c7238827104a2e1c1c48c5d188231b462683910fb21a1c3f1826487132e1c1c48b82970f209c4128d0f1a2e34246828f250fc21f642c487e308fa4854782438987220e2448c92a51ba10e26413882511c2238c1c483bb23f2021c2c480330fc237125c1c827104a353c6a18d5d1a7e1f64343803310ab1f8c4c547b1818e391c14982910d5a1ec46a78c4119fa350c24a8b8310aa22125c1c495000e021c63d802f05c2335467a8d59252e25c442acf2723da352a3d8c6ad018e391c14982910f621b247098c6d1a2e377c24a92a511c6457c1dd8971000e021c94b8ca3005e38b41708cf519ed1ec60638e4705260a441fd83f507661b3c3d8839110a91ec62f785f50b4a1ec2511c4a91b991ec635685ab11c21ebc3d8447f98ba124423f48559a1e1cdc68a47b1904a1f6c3f183c488ff37dc24a8c588527) (ReplayFast.packedGroup 6 0x438488d855f008e458a042c085058a0b248f4808989ea445a042c04106d200ec0f288d5234e1ebc0be808503de23f4891911909ea1cd488b408587160f02040c57f24721602039c7c30b4500ae8ce864c800f20a4411870a8003001c000802b04fe031c6288a231ba1001e00380730002372401582791ad609fc6e88829104e208c3a2873b1baa3764351870b13ee14fc29d89bc800f01cc0008dc9005609e46b5827f1ba2001c4148823025632243a28dd50d4613d43854073800200ac13c80d5000200ac13f8dd0800f00040638c50800300ac13d827904fe031c0008c5d18923114359800718b2201403989711e4e0204626868b0d9a31b42c68476810300ac063800118b2001c13f8c5d04f6312440285e70bea113425c80810d4e31a42be85611032306a040c0c7000200ac13f827b089a12e400382351892317462c88051052209c51a8be71abe19fa039d1d11e0a1a0404e8c4c800f00ac13f80c708fe0006015827f000e0344015827904fe001c6bd827b1b32017c039868b0d9a384c0408931111e021c0168c951bee06b4000855f02624c842778de6810301cc34586ad24bd01ce039802b04fe001c13d8d9900be36dc0198087110a222c79387af010222d4705408180be209c41286cb08f6481c35e85891c2649f43f04073805609fc003805f0fc6020435686bd0d16384c6db80730066162491f808681031f8c015827f04f6001c6cc805f01021a9c3548e0f1b6e1f9c019808881031f8c015827f04f6001c6cc805f010236dc01980851c1e1f9c044ce1300e616247114085806600ac13f8829104e208c16a879b0496157c0438887233e1de422c8e0709a21c4a040c02b04fe09ec6cc868b0d9a04b47094007805609e441488270d66125400384470d521a2c7ee86cd01021fbc79688291046486c044808b0e7637bc0428e16811720a44118d81010a35c2044c7510e723612040c02b000e20a441386a9088e3f7413d82791ac61cec6d04007810200ac13c800701121d3c6c440898d0e00cc02f882710461a9c1c4898b110e1f8c8cf879b0abe024a003c0811b8200ac13c8d67092a1acc02f847b1262223c04380070e8a00bc6428dbb19c20df41ba4081892a1acc02f921724e501ce413882500a71b343eb402b818e01cc0408c41005634fc6a1832b1a9500ae0408d43010200ac1468d3900e63c8c040802b00e60a3469c80c71882352c24a868b0d5a0ffc1fa8053005a00bc63d8cd509de06bc6ac895f12e23c9c58c91f323da16246ae8cfd0d920e8c197814d1999014e040802b00e60a3469c80c71882014c14a88270bce208c2fa8089023a04ac0928c7b195e13bc8d7820726422f4c17785811aa60b543418854811302040158073051a34e40638c411a961a2c5558d5d0d921cec6ab408180560f6c0638073010202244b8915f01160e2c7938c5918a22094035849124763b2c6938c6c811747ec6284089818e00ac040807301121f8c04587f318d1022e41388230115027641488230ea21d1462a808518c1022604080c701123134354802b051a311403986b51052208c04e921b18c21d4438584ed18a9027604080c701123134015828d188a01cc24087510e8a315446d8c608113031c0408073011231a43f989768113020403986b50056031c413882306f21ec416a408180e60204044849500ba11c2044c08122be25c447183bb11ba467c039802b051a0504044809d1e2601740a183891b821fe46d9414394463c0a04ec82710460de435387a30abe024c3a78d6681271a1c25083428113022404e80928113022404ec74f0139022635a8089028635aa044c8db1bba3734240808882871d146ea41419b9203563a88d6a810301cc5c3808081271a146ee408180e600ac14680810e9e1ad402e8d6700661a1c0498d8904ca1b543fc8d7481271a1c413882306f21a9c3d182d50abe1f8c22e91891e050206039802b051a0204049805d1ad649cc6c4920d013b1aa4413882306f21e8c2bd8cdb0a0e35d2049c05d12e23c9c9448d6a81030174039921301023c7c04080730d16017401586c90126483476a809d01aa1d140a1814102ae0dd43a88c8c82af1d446f541418d5220a441183790496386c64f84fb0e250356039805d010249c4049409da28e37ca049c7511b91022e1bc82d4810301749098073246202044b8808b0126144465e409380e60174938808081174a746ec408180ba484c34586a900e600ac14a828d018e20a441388230e8a02043648e171bb213b46ff871312be2f4c713880905a902063a292310d5220a44118081010a0312040c1430d16014c02e882710461b3c8ed85110abe33441bc82d5198632f43f1887280e70204039802b052a031c62e8d4f051a35ec41388250116379c09880930e82382c6e8922b24c20e2c019802d005e25f46db8c9519da384c05383971f52343a049c02b052a0a346bd8d4f0102022c2fc85ef0a31022e6e892b323ce0274705408180560a540638c5d01a23742039c3db0057031c04080d502ae022c04982a91a9e00ac0398816813b144466340739ba203440f88db70d161b247058141046a20a42238dd10f862ae402e8293013a331c03981670cb10a4e91e8cec83e30504063844d00663c541708df724d6221c8cf82e31c0e1a3414981f119ea33b2171c82910460b8c3898cf509a2)) (q (ReplayFast.packedGroup 6 0x190c31c863d0a1e19141328ef11e9200e403280a306b63f8c0ea8f9502c60c3484f8121060a26a444e430d8466009c21e828f050640c4832822d061a320a1adc1cf004d0996013871704660a7414b828b053e0cc41328709039e07541ad924313ea08aa1adc35b06ea3e9c1bc82c713d60cfc4d643799df2165c75c437593820d044fe435b818e29921a1c6770cd2208c1f683ff000237dc386829d05e504b6013844721e63b74096829d052e0a2c8409015209e237c1a14353865613c41198027088e121c096835321020a64147828321624054827850d21ee143c79a830d140a23748048bc303aa3dfa1a9c4f10466121c09684470e76143487b43438a1e3cd2195c02702b21bcc1498481000d0c0e2238f431bed001e334800705c10a4e013844702920a740014233804e08cc82b8287217609f480d828b221a200457982928467009c11981db217508ce11980272036111c86f81cf03aa3f5c7c3839101fa0da44b583c085c745845e142e182fa153216ac1cf1fad0a4e0ea8f868467111c86f8027052e443424c910302b21204013844721be0a5c886849922060a3c8458dcd1b9605f42a6873b0e8a4444887850d09e245ca0f8d09709064202068c4471ff606aa05bc0b721d6121c89240b7891a120c8794027888e0b5433480b704f219c424086e5273a03440f8845710c60b8c1198a5d046225a451080270c8e45cc311821f0a99009e013801d039227940d48293016e111c7eb84891f990b560f88a50852702dc2238279090219a433886e503e20a361218a5084f71204334867102c109e660c84930952127c87041d98c7e17f20d6c485092239e20abc7890605034606881d8816f07c424086710cd2111c0ab827b185e076474c86e5100e02dc0d6834310c62972132c2031a522a4a101c85d10c62a6a0d6cea11d0a19dc33886690a9a1c2c1498e9b051a165c72681ad0e663a74397834906a506b6013801d128225a40e440b784f6111c6178e9902ae19a433884810dca20347378807035a09940f88457004e007400a87890f16080c16a80b705c245cc3138279174225040ce8cb284f309e4227832a85c309ec0ec848103e2111c22b8265035a19a43388c2f1d321b940ab8807101a39bc3c4878b04060b5475086430a1a09e474e844f108629f216ac4490896188c2fe8669002a275c12c8e550fc60b54721836908b603f216acea11d0a072c2d48e4d0c86165c1ba420382ae19a4338848104f6111c6178e990dca1e2c3c4880d1cde09940f88027002a080c5408a1b089e29e44eb82591caa0da47218223033909ee0ab826503e212043388669090a127474386e5100e09ec3c4829305c109ee0ab867109020994242849d1d0e19a4372880703e209ec16a885d10c62a6c1188a8c85ab112c5448a930b46215c31f8a9484f716d4528415784ca07c433b866904f6162416a84850b6a0b840ab830314f21c2c54986f51d110b560f882d506b6055c540837910c62a121bcc447035a07c422b84490896188c2fe864304f10d6e16a848103b207c42a6835b0606290a1adc6770cd21c2c74d8de114f61be44ff834b06a71d247314303888e112c1ad42d585aa07c452882e390ba298a16ace9f04ca159c721855f090219a43388447185e3a6437281d9035a07c422b82d505c6190c8b984f11bc22972171c6690ce212042238c2f1d321b9413286770e160c0a16ac6770ce219a4013801d002a27d40ce83db124a334c20b86230f4a153438792f323664ba213dc26503e2111c22b827b035a0b8c1a98a8914fe113c53a83790c8645cc31182d486f307c4544837590ba2a3a1a9c1f104ca09ec0ec8447185e3a6417180b7090219a433886e504660d0e29f8202816f19a433884810dca18f405b8279089e29e4195c85d14f909e613c8a8086073a7c3348027002a378418189f5124a20e40ce89551c8639542b3836f142d0c0e542844f14f50b8e3348671090209ec2238c2f1d321b940f886770896055c2be85e10c3e1c2c74d828d016e3784171427b84ca07c433b8669088e112c242827b05c2055c2be861f0e160a34744427b8cd219c42408265090a127474386e51d1a07c433b8447089609ec0ab857d0bc2187c05b870b1d1220b4171ca9310ba2a6a13dc265090a19a43388481093a3a1c372856103e209ec54042e19a4a2a242d88a8085ab218c546429388964752146ca750dea2a3213dc63d016e09e642e8a8684cb07c45288447090219a43388e771ce6124473c86e5048716d4119c85d14c62924118c643016d080e00c89c683e3111c22b81f101a2080c2428493189605f210cc49d1d0d080e0f880d1088e115c1018c4f02f9080e0f880d1088e115c9ce817c83e3111c22b81ad03b205f6224844b02f9076622381d91cee3a142418e9083b3111c0ec848f0936437a0ecc44721d6122488141ad888e4e7462b417d8ca2193c2fe412d888e04b2068c0d1088e05f4739848b1ce905f624b84851d05034624f80d082cf08c411988a8816f112c05b41578c3a1dda0a1c44702831b8c098c09f097104b66d98daf22e5035645d89450ad5034622384a509264372063d0a70b2e3ee204ec6630cda1c3a049c55313b6452a045c3690076092407e868f21c2086488b4085a21a0da401d8163011602141018ee511ae0b1c121408b82c600ec93181d90302) (q (ReplayFast.packedGroup 6 0x62a146c115042509ee6dc8e18848706a466f409387a6024a11ec93b12cd08ce20d91a2846310e419a420fa2ae2bc20c9c1930c99080e214889283e318343b7917082fb38648e2856c82b7084492c8e1882af189406c82088293189c0aa8143883a0822096c7dd109d03463118cd2818f105c1c1409386aa10cc6e3408b86a20efc3d689a680cb0f5c664403981e2083a00ec79115b5001e00e8007146a2944432814314ad008e30c925a803b022c31c801d0892008c01c85410a3201948d882210235019601c85410c72194c30c806510ae298a032c0651535022e31c80070892111c2a28519028a12d451a40898c324942042c6f5017a14bc776406590ae297201cc007146900de3d18818804f031c84540158c6e1692003c037002a00e401b8007090a0344013844700ca29242dc85b10b1e295c521823302ae14f40e68a5d147a1bd47e84065804e112c31c80848073009c22580390c7201945248085839e1692032c03901a200dc33b86690b7216c452b8a4302ae14f43854039806e00560458a50800f034401b84810ce219a404286e5000e14f414640078902034400a86f30526009c0ac8006802b009c042829d0072005414b89f300ca0344013834102b226da032d08f1ff20b3c761401580ca0344013801500460544074809314ad00e6013808501a20a7409682f702a2019401c8a570112024e049853d14a104b60428297004d01961a180848073021413d8037088e42b403288030071019603280d080730344042827b088e42b4013829d20fa369c240828b052e40440968fc9039a3dec1b483c7120e40240f282c9058e438c01c8ed8825b111c825839100ce0f14482915f2426098487283010a223cc2042c0d1088e05240428dab025a00dc045c5b50b7617045248a430116295a096c17d14a1024e1218036811708c40ab8202810b00dc24e8085203a009c13e8037093a416401b849d03e242f46e8844702920344013817d039e07545288fd90b6a17041c88a4901260ca45104089802a111c2258023147a039c2278d311485021601b849d03e242f406880270902022c82c8159050642344db80851dca0224162812c8113005401189f305920224074412d801223548d381cf03aa3f647c4836924c50216141908d02423cf40e781d51fb202147c4408b84b600fc34a823d006e009c1de808b11aa235c3d78923025a117c15184d1006e12746e8844702920344013848102b60b82096c49d0b7e158c1e28f89072207347ec408b806e12740688027011607547c440d1806e03440968485093a125c88240d1806e009c2238303090a125c14b828b053e034482a8ec1092e12140e781d510063f547c2839101fa25ac1e24303888e0c0c013829705160a7c068904b215a0c1422381cf03aa3f2446c8f7a860b111c1818027053e0a2c825829701a2111c32a90ad039e07547e48f7b072200ec1b48ebd07810c0e01b8027088e122c145904d0d8200dc223848b004e0a7c760828b209a073c0ea8fcb25163df2119c44708964a82049c037088e2a4454585bb01262a0a0f8c1db004d04b6223812d21c2128c86e412d8922122c87640b78c6e194a031c391025900de1198447004e00dc05b806321d60a743a981f080c7111c1198037004e02dc14f8063052e034414e81f1090219c433484830dca1f8c1459063007e0c0c19e8a0511ba238480487af25ca44ac403912d07260f12181c009119e457c48c80c9839e3f82031d0b10906431a01bc233004e111c01b80c9052e0a2c14f830d00c642c482390d3201a0c14181806b119e3cac8af921306a5018e186874906b608cc195806b00c6032401b848106ea201c48680c486eb19c433486e486b703241a1c4810ce219a41a1432b861a009c064828b052e00dc24086710cd2111c8278ff320ce0c1446a87af06560d0e3f186e486570a5c1458ff3078e0da40ea8f6280c70c3401380c9051600dc031874920cd018e1868027019200dc19588dd00c50cae14f8297088e40241ad834306561a4c1648305048a0dac858435b8e9240ca195d0f51d7e434a031c0c9090219c433486e504661b04186806300d6484c01380c9053e1f8c1958f2b06a7144486a432b84661b04186806300d6484c01380c9052e00dc223891906563c34288903486570cac1e3890720120d0c34992e5048a00fc16490f4868743e4182914086570da41b58f99039a3f9a186c02701920a7c145829d046641cc81f830d119e457c8fd81cf0be10c36223802701920a7484082971ffa00fc01b90a10d1a0a7c83986690cf6002407e824725ca09241628f6d1d8e42941b081511c1a4cdc0c787a2860b0b24004430385923c42064c0c9046600dc22384870e8643d2096c1cf1f9903260328303088e052401b8233004e43cc89c868d0192427c14c828f050643448189065007e1b040968f09119e457c96d8265839e3f8a096c0150892112c01182c5059e3bc407484f30bfa1434399913a819300dc3a4913881471ccc89c4037804e12043798293006e054401cc4f5000d00de1a9832b09e213443798293004e1124223844b068617f401c850d22763bd414e82970516428c81a80370a1e3d32032c159004d00de01b82c70192225c46b8f090012195444a904e8073009c0ac8449065613c422586f30526009c1a983430bfa1344119843d025a) (ReplayFast.packedGroup 6 0x3ec08a47c1847608d4209837e8f3b02ec05e89f88e7315440be46d587921b5235ec41305f5196e08c873914a507fe0f481fe872f06a435e41198f821f8c3ce865b023219ac33e89e1079e0f540e88229143a284c3d08a4d011629141cb863f22951f0610f879d8bde26ca32dc7390bde046452989b3043e27841de83cf07aa07440eb8223143a284c4e883510116048c5228a3f0aa6196c2c0473987b604622f7c11907b604b20ffc825087245f2096c11907aa17bc08e8119077a19cc33e81d103fe294c5098a1d13a20d440918a3f0e7208ac526885b14be10e4323914b02591ce650e8a1314a608844f0808b1c7229120ffc1190bde087411281d7023a19ac009867d0042294c5098a1d149a27840458a450e721e743d0841d0c4e4cdc0ff921d04111ce64fa87388bdf0f3c08cc6730cd608dc11a81191691142e42c8a5e872f216c52f41438c4e050a08cd2330dc6239c11b850b03aa073c2fa811914620e5c11b8235100e1f043df8385143a291401285e90b6a17c483941198232201c2f785f593660d044f745ef846e0e5e1dc83971439046633c8673046e19f411d8235070a204c01287e713ea08ac49481190fc217bc3978589142617d483c8ff506de3d922facae9046e08d47f68fa1200217547aa45ef94020cf44f743978fe60e5c2f78fb0872f0e5c2fa903a8fe741ec2fa8fbc8fe33ddc7ce836b1eb51fbe384841b186d1f9e52c885714bd142e1ed80e78132239a012c3db01ce0754012833911cd009611489b3004a004c0738225033a185411081730a161f6e52c89d113c235b445e88a30c72197c3298a390a4602f409b885701f6297c8d88a0081cf142c52c8a130452142c4d9822513a21f5c33c866b0026008426886f5017a039c3858ed71d660db45a5408593a226cc33c866b0026008430b865101ce28e438580848faf197c51c450b844a142a3d8c9c9017e27623bcc5470ca5161e009802101ca275c3bd450b8442161c285471f8cf219ac18d830708361c3a285c22907b626cc4e886190cf219cc33580130cfa008432f867101ce28e4518850b017a3b4c76784851da1161e2c389e08da3027c68c45879426161c3eb863b0b0a0cd48db884f0e2e1f6c0448523077a19ac11b8013046a231446488a510fe1c7c18387890ef223d43798cad03aa1b443d885f88faf161c1148a130c32004c11c8235004226cc3eb92d113ae106c3c480e723460bcc37987e68fdb067c70447e78672274452f8a39147e10b41a280bd113228023ebc9b3046e08e43eb8a5f0c6a10b44e889ef143a102405d87e7116e455c4ce8e09123e22041ca80f119b228023f3c3bd00261c7c0f981730ef11f5e1de823704760ecc1da81cf0c3219e43358237046a0a9c40388370fa3197c38745879426009400983e50636067411483e50636161c3e887d70fb7289c50e47d7885e29144d98c7114011f4646288a50e3d161e30c83e523460c6c31b86530e3e22dc8ab85868e3f274470c8a3e8b0f08dc1de8587084219ac00988bd10fe1f4450e89d114be28fc31a817b04220e4432f85410e3e3d7c51c844f1461161e0e085868fa3148c37983bd0f7e19ec40b87170da216a40e788e70f630ce43aa47ab8f1245623bcc619060e1e242c188190b0209c42f547778c7e30c23b1c1e7104610748be475186d224823a0c36925f22f0a39dc3e507651ce652c886114a51cd63e7867a8e63025412682a08e271e5c96a46d584ce2c6a22dc33308b60cb2367c1ad1ce5005e00b800d01cd04be31e812e8d9706a41df87ad084a459235ec5b31b1d1ac600e91a919ad1a461aa83cb07051a3e7b68f530b1e3da2263c2c1098d1a3629f8f588307189c0c182088d171a648c846878f9e1f241fb46858c5e2caa341c0bb1b8617b233fc7bf0efa195433dc63f109519de30c86718a82496a334c4171075196631d8619109e0ffc8db417d8c1a05ec0be46558e4e1c841fb45f98d8a1b9440582a08beb0e541c890428bdf3ef41c98faa8bd300644e145e7907617842f4884f22fa11721e3c7f7078d170620d82e51746468c37f83f687ff1b248d186eb07fd16163e089ba81bf118c06f84fe8adb18dc7d2456b8c5e20bc326450f8c86132c390851c8a1b1f743e887d68203013442384730d4a20fa003c0070201142e0038ab68a0f001c57b44fb800e30e227ac0070ec504e6003813884df001c1374313800e0c4a1b3c00706cd13ce00388fe836f001c0db44f1800e32da1b2c00706c9139e0038ac4838b001c0e24455800e1152271c0071c5113560038d7289a7001c695447f800e352223dc0071aed045e0038116821f001c087410d800e0432238c0071865117e0038b3c88bb001c273445b800e27da22cc0071571061e003818688af001c9b5444b800e4baa224c00723ad111e00390c4887b001c27143ff800e142a1fbc0070cfd00a6003802887eb0ba439843c58c7e1efc42543a3808e11b21c4c6970e150df602f8493254d0de675b88ce86eb1b143eb435b82aa03aa1a9c827104a34ca17cc00705f20bd405388c286870fdc1f4837e819b001c06689e686570cac1a18ee909a63b721a1c4d709b243aa195d1271de6135487a430d845a1a5401f931283a7074c40b43058c76212a181c433236d0b1e16782c721350b8607d8eaa8107052c09f8082852736e40fc418b881a)))) (q (q (ReplayFast.packedGroup 6 0x29023bdc445088206a42cd894f119a2bc238fc7ad084a06a461e470d844a274a34ac60b0d291af6219847e8d2b10fc222844310361dac85589348d0f105c3c587a489f31a5424f84f88437043410d467f817a2cac07d833f0229031e1aa80c68cf3110c22289128cd710bc7f8465b90be2c3a32cc619107d19566408d508c8b2c3c42b8b10858f2e7416345e9868a251a2e0c6d9049645542fa88e5057a1e04073450b8c32141c8d1883707ca105c35287df10e1141e276884889eb0fbc8bf44f38c7214f472941718dd605c20a8c1510082089489144f186de33bc12442fb8d3e1bb4073401380260bea190c0130641139e009865489c7004c34343ff80260ffa26ac0130b81134e009867e88ff004c32c42f980260be2066c0130199001e009800688f7004c283445f802613d209cc013027109be009826e8627004c189436780260d9a22ec01309e506de00981b688b3004c278436580260d9222bc01309cd071600981c488ab004c22a444b8026138a224c01309a910f600984d287ef004c23f43ad802611ea08bc013022d043e009810e821b004c08642398026117a11bc0130c8908d6009845c844f004c22c41878026061a0ffc01308ad0576009844a82a7004c224412d8026255a08cc0130879039e00983f68053004c0144025875a20ea00dc5650076216a009c01307b6006c0a940138026039c44988990037009400d8119044e26ca08cc0130cb600943f782350472106c17982290ef503960ea8ae8804b225c009865b046e08d401281191b061f02042c4170f41004e33c866b01ca004c385865f1131004e04280130452142c52640138c8602140a5815d0f3e04b4335801308de11cc38f87b102a729344328a5281cb07fc042815301ca1a34311889881cb07fc072889883ff04b4042866b002615148cb81531eb21f6c237412d8e1a02142f48df901cb02140a980e502ba1af409640e5847208d4072412da66e28e44f7812d03fe265a35ec229010917a63868085047208d40a98df90fce225c44c91b1044e009451c86bd0bd11c36042815d010a0d2c3864899913a2932386c08502a619e4335870f0cf219ac94086230e191f6e3d884728bd327444f7818b140107fe526852b147104b64f789d1018628e2042c899236222642f4834d11260ce444b812d004a104c3e081ff02e626cc52c8225010a1f6a2f4c8930bd222764318a589133224c3f3489794b2217c529489590c6006228ec5410a39224e00d89b2911f10d40a3488d849e09b2443c5530c7a01ca439c16300c221a242dc1630639215636191d2876f1eec1ae83b6908f15544c1482f8dbe387a406c41d18dd1f5e34c8697106d13e601984f88e9b127c3a647d18c7e1f42163c2c71d89139e1e684e681bf189406f4397884a0e5a0f8c17b03e106b624981ac874b0fbc1d247d183822c5a069c42f01a502de30a80b68f63185433847ab8c3e1eaa3cec61522411d8e3118d7c8cfb1a6477f467380023472279c66309e50b7621582dc84bb08bc12e464590463302273c42f09cd0e1e424838681a70d2406944f1886613c22fac6971a1917be1ec89008563106c158458787aa32e223dc43308f511e629f92bb02ed0c8631f8321098e1a1a17dc63f0d0e213a16fc55319fd085e0cf8cfe82d30cec3f9414790460b7a096ca5910be218c5298a4d02330f5c01240e588360bea010c0bd0fe5006e2c380e50836046408e81ff025a10dc2f48537003602c4010401b81ca275c20d81ff023a0464096822b0bd214dc4fa8437003610cc33582370cfa050c0ea81d7031e063444687a10dc6201c2a689e1143a280407d8168825b039420d81ff023204743b1822a804328044f0833f0fe5006e00d8021042e046a072c12d0bde046400c811d002600840a380e485c30744153412d825a19cc08e811908f20b8452689ef13a217b445e88a30f6219142fa850b18a604ec21c8df101e201ec1a6821b03a2239a339c1190a6e293223cc119023a08ac170c5ef023a046400c81478ec60d3421b850a825b0474096858703fe10743ce8417087211e42f78339046e08e41708537026e03c46ad834c825b04b408c811d0456050c0eb81471119161e23c850b90ba297a0a3c679028e4cda23cc119023a17a2096c1d50bde076c03d8339023204b40a1879d05c204ec23c8a770a66027c53344798a5a14a404f8a6e85c31e7408c88a1114a11e41708a1913da17b44e7447994ee27644fc86071a590b8645088a50476274216dc62f115d08ee2048514825b08ec11a847882330894417811d0b0e20344e88a530f6204b43398119025a27443d8882f14a604742c3850b0836275c1a28a39140214bc42c8a5f03fe278416d82e08a170474417850b14a519ce4178a53101a18648d1841b0ce6142e1a691b10a1519ce76287471d9104b64e887b1105e294c08e8587101a08d4339811905ee04b23d8c0bb017a27bc4eb8a38823308e411a8ec70fea3b3441a82f3023119ce41786730cd61ec42a086e48f6320bc52989d1023a161c30c87b12346106c4f780bb0fa21be43eb47d19df61ffc77947b18fa2106c3d847d18cf219ac3e847b1905e294c4e8811d0b0e197c08e86790cd61c3c51c8345017a280428581ff13c20b6c07d8ead0ffe3aba3cec79d0f6120be77e8024901b08e411a83390bea106c17947f38d0a) (ReplayFast.packedGroup 6 0x24be1ea83450496023c9af40dd837e24ba067c0cf01b924d638287a0926330a4610844f185924be0da802885e70bcc17b86971f3d23de8638801224914761838ceb0dfa089a120c51d0cbe0902472c41b06351cae37c84de81d3107418d80e88a3b23dc49a8bef159e06e412088f712622ccc28e8b5f0df202fc472852f0c323bf48d88bb118120454078872b161203ac11d82e7117a228c49d813b09be0f6c3388be3089e127c5fc8ed30f120dac77b472b8c7227d499b878702e21c3a28ecbef0836225c604851d125e0ce420d88971812186477e84d517621cac135833101e2247c46288a504760894584451d8836225c6048bef0a5e24bc20d8897181218e430c8efd09aa0c6c8d18bb10e562fe43798609044a2c2405e823b022a22f4078893b09be138422784bf0a3a2f8a49ad1b1126724bc60448f7959e2fbc29781b90482186447b8b9312622ccc1128b090c22062c3058b5f0de608ca498c221048124be42c8c04921b2e8c11a423d8c0616ec227864d047a137a330c2351099090656782410031037606e8028848324343c9423f847e0904330490d83722b3c49891b116122e4c4328c05121a2d7c0c5892e921b23dc26e890c8c8f113426f44dd8872191c26e4931837208743138acf16662194602844516be24a416d892f84de2fba494d1b117250cde19b82c10e1d248e4328c0482df1d840b7855c92371c1437f80e692270f443c58abe921b2e4c5848b330042275c5f741b98372301a480c42f267d23fe36687e091cb0d045af41b991ca2b3c47b81b891fb20bc11a48f7867e2e4a0dcc1b9180d239e20481f8804314b401041b9837223968d8885718112386078897a837323845848b9303722b3c47286130dea14bc30582211665239632f8bee91c308940dc48758fb64dea1e6c583104a191c42383cc8cc321d433041b9912a2b3a049c1b9012521ce413913290d321a44674007800e21ca186c00706190eae00383aa90f3001c43c425d800e0972005c007001521a600388688cc3001c3304875800e21d21cfc007073d182e05e88c08737182c3b9839a826b23445b98134822b045448f48dfa24e212487548c181f604dc44f88a122ae24e486d8b2a8f272174604477b813e4dea386c41b08fd166e5d1843d8c8610f226ecba3087b213c3db843c89b70f64643444591121352221c55901cd110634d84e6887f0ffc2d140138c7e154c30f8823106e468c3c983e507d6004c9b991b6883f11ac42486a510710526352846a800f001c2cd84dc800f001c26e885d14c1001e26e814910c6001c19a83c50f7e296c1f78437140622241378a3b031627c45d184d50753134c1d484e6800f1374431800711be291c4f18a5b083e1dec4b48a1e883f291c26e85b50e1a28cc015c7891a81001e46f814909ba181c21f844312821e9c5238a5b083e00ac386861f060e001c15886f3147627c446084da883f1374295826f147500ae0a484dd0c0e1114220802b083d237e26e862b0c5e291c11889e286bb0d7471248db8f86204a46cc7c30f72039a46bc53f0dcd137626e8a4e8d2b1e2c34a4877898a21da461c4330f96214a45ac559188522be37691a282470d441df8122914f1c1441f43cd88ce11a427383cd1a89216e30e88ae81bf189406f469587b2204a06fc54903ce131431e812f01be17f408281090ab600a20a4c4dd02921a544ee47db812a06cc04780288f4b164487441498292274a17dc79116d1052642e8a6110c61e940a48a5a82d7072c0a141498b3603a632186271046079c13789f5266e222426a877d0f0e0bec27384d30bfa157400f801102d6050c0748149027e146a3d2c8630b364d9452d470d948e16bc52046958032088c4e2418f831e050a0e3c4390fa6071a33cc4390c810dc61ca83708b37219452a43cd9306155c0874101883a189c080814300a206bc23986a11019031e1e680c689bb137445a8a6089bb166c4538a470f4a28cc2d8870d0442078430689e30c66137452d881b0d2a19e452a81a90b0a287a26ec229136a08844f1859b0e1a229c52388c32362280c63888c5114a24e44dc84dd13e2275c51d459b8e1a216c5208615116a29844538a470f4a28cc11489b50b3616e452a858524a2287c2918af1118a24e432f84dd1475166e11489b5114e291c31988b514c2111422087db0b32166c3d381a91376287a3edc7a5146622d453088a70a6a291c4a5894f1272233426e8c710fb5137621f8443017a184426e48c38f4a14d451948a78452197c51d88c3116a298421f8443136a1c341108611017a278c26e893f114e46c450180fb1121230e31b852311864ac451d48c38f4a28cc2948229136922d632f8a3b103a1e94519870d045208844da89e30a5218d4308843f088a110c0f080bd0fdd19e622284410cf122be26292670aa607b40f5857f037e452a2bfc187005211a42bf489d88d62124352883691330fcc1f5847e912f10dc23f48938c32194a0bec76f02f919e633c894b0b351e963d2885b8442278a3d2c6770f491fbe49984dc8fcf18d442247df8f361d748ea47db8cbe46c450347a58f4a296a3e0c7bf23a91e963d28229044a1c344da87c10fb629823bcc6170ef11f6e4da820b08821504338865f2362267c51d8dad017a14bc77047c18c16206c0f18445088618d448a88b716da197c51d47a58f62)) (q (ReplayFast.packedGroup 6 0xd0a520cc251302212c51ec7c909c6246c35b49818e42112427384e311690d0e12583d50685243620d80130dfe04e215dc2bb2649203e19a87bf078a134c1f2880f248220e2419c32910de364a2cdc223043e28f459a8c03181e2c2c5e591b1172a062c5b0844518160e5c0458bfb11622eca222cba3083622242cd844507de1d9435b898110711d962f186ff123620cc4868764947f0fbc21e4a3d947a25a46074a3d8446302c6018c0f161646c41d68b950cc619940c58b610836309409c8bb302fa2fea51dcb6101862c2a0bec5510b6605f251cc1f1238a40e212ac255005128d607891ce9467105c23f4a31a4b22caa4d1c42f04ce0f4411389a28b0318542c049f18c6a27c2516c4cb0bf922368769125093e3a4a382c41b0e0a2232367cc1f04f21b3a305c6110c1517362e6828c8d27218c5fa44f18d2613c2515c863161d28a64318b38944f218c6034a25939a2dc2511c34116c5285e4318b648bcf104c412878b124a2e8c37f85e6857f0afc50b4a21955e282454f40c78f16031a3d4cb210f522f3250fc53117bd28764fc823113f9286e30f9377002528664438366876b21745b343a584ce0a9a01cc26726b20ed40cf80390749285e2178fee9427189c99b809d13dd281e42e8b3a93db27b45884a05929a27da501ca090186370a500c54319e126063be80e6907f014441f45c18aa626021ebc3d70b8127fe34b9180908f209c4234741900a1d024fec58b18f927e64dd883c8f770084120435d8f760d722f4c2b90bd11a2e403868a8dab10bc36a40b5823a02d222ec66d08b9060e20e8182863b00ec18e4683881a1a0a4fbc6070c9927ce3fe8dd693e310b431e9157133a084c10880f1033e146c8c387171a2216b24f7c41703fe20ea4f6ca0916cd134e3c384d293d7150c28d49e78bca34f24f2c865172d278e0618aae93c321745dc49dd90ba2f424edcb5315fd276642e8b1093ab21746004939882e1e5441c415d82ba45d22ebc6031142228c49c896709c2175c32649d390ca2fca4e8c85d17ed273e37a8b78939b0cfc1a08b4693930d045ad44cf899e32c2025c259009e012c0a149c78c7a26cc8a149c598ce07e24e1c1cb05bd26d600189b507f911ce4148dda80e301c40e78472938346a44ea82f48fb31f642d449bd81ba33fa397c6eb0d861cba05ac003016a26d637989cc9367208c30f926683b320940ec49af8d2e3aea4d4c63f17b91f662ac87d886870d0c8ba483fa36a4c2c41f485b8c7a216a3e9c7d30b51093e12786aa92f70aa44bd82a092eb027c56c480d901a206249fc839127e204a406c4b3101a12ea4b5c8d906ce204a4aac9550ac2158c0ea8f9292ab43c40ea85651ef923e63618d3c90c3073c67f480d808e344a39ac663256d16ee7f582f688e746ac2d441938c5e064c3424037a3de00da21fc4bb096a1b7c23943a982e21c2a11bcf011c41074e5cc8861172d05de30385bb04f5038e254849d1ce9008601080e302d7219456940e38042025c42e8ad7019f0cd41f783c50f7e0ea204bc86315a9008601089d70b1600844eb89bb104a08c43df833507ca0fcc4aa809702ee23e429b81d2812f038c31289b2804300842a98097136e162c31f841b0c3e004c41d86ff023210fc39a40978042154c47287c1137501ce39387348043025c03989b70b1646c461289af101a0082039c0970c7a35a406780731375033e4aa8097812e033c4db91b10b1605ac010c86517e62e5c5868b37067e00820b5c981104a18f40f384190c4e27d42fe9369046e05ac2d6458b90ca218c60840cf812e2f6c29b80cf03a626ec5d1885d0c5a14dc31e8bf71622262c59d867f116e2e6c8ab83df065207145e8842504260844078819f1351074e3df8335078a0fbc1d483c50e420cd43df91b10c7a162c25b83df0dae074c4ba40cf819e26ec4b589b4937721744318c148b17218c5cc8bff16721a142dd862f0325025e29b89bb136e06ec04b898119fd025e0dd80ef0cf2144438a876d012e162c89549bb90ba08c44318c15037626e64a384d50bc633fa4dbc85d10ca304a406c80d13ea4cdc39a86ff03fd01ce66989ad0bc601ca1d4cba3075211124dac16b0b5126ce10481cb0b5126be07789410f92139a389c61f0e25255631e8d690f7e19ec427895509cd26b648d89249353144c2d249a78d8a12ea1c3c46b0d4a0e1a4c6c4e30cf511ee311847a915f11541904237915e08da302c6050c0e2c3a300c6070c022c1a0efc6df03bd262e6008bb91c322c424c4cbe1160638645d549818836178c2ac883b126a468a4bdc69d0dc9223e15c888e92ef2fcc05e8b0c83a7074c2d4494f808e46d22cfc1eb1541025e67f85590be603bc33c84390b3e253c04b844092eb203c5dd84b8914f106c3c388a692e3418c1c890c6888334f425a84410975234e0e88816819f1efc5358419195616a43e080cf0bc6234a0b5c1bf036a033c0b5480d8c4e10642248727101a246c1ff88b48b7b2e5c2de8b908edb1db45da8c110ee62ff23b6c76d176e1dac5d7496b8c4e1f0c26a495f8bc64b5a2e8c7070e02039a281c4ff0ba2140a4abc0af05b2133c46c495587de10ae1eb8c9c884f10ac213494f821e252e2ad8cfe8daf1b5c36e80e6928f1f0c2d4421b886a086a4a2c5590b4d24fe3dc891a88cf154c1b388d908ce381249ec51319fd) (q (ReplayFast.packedGroup 6 0x19241398c9b1e36398c05881270525043e010834d038e25b433c835704a2043a2dbc53712e5166e4328b0c8aff1e3c273445988b227f22bac5751305143e29b8c52898f087c2634505949616dc2da8be689fb26ec3118466898f26dc1ec84c703de217456b8537067e26ec23388b1124a1e2c2f085e50c46300437989d1163e0d245b387bb0b5e175c09b80f110321cbc29044fb92e23f82263c21d13b111e619d834888cf334c4dd43eb882e0faa0e3c3c9038d116620b832487ef16bc6dc437198ee0dc41c243eb864a26da1cec34d19f50dc60e583f686930abc341433388720f64193cd210879066621c85e680cb1e440cc806480b7016c8c2430f8c3a15fa00fc21f003d0c2e1b188470ba1007e1a5804f16c227f44fc8b351766007c0a5830b02ba2e52185c04f181a1bdc41281e30816206c157842912d22f2c1a8839d116623144c88af10616300c23c8bfa81b3189406c430b8ee6311a12dc0e304b50726008800d0391038e18580e311190c2e24b84a3094a39e216ece9310da1244741425b9a5e3a4212cc05108dd066e36480e6809f013c00f80db0e12188c346415787ce1cea08cc40d1405035e26286230a7e13f2055c40d2699016619e830a809f087c5b08b35009e0164068801e80b3013c00f853f1816105c1ea805917962164607866118060e5c5fd8797033604644e58105021213ea02cc01f06e2364a027cb35061e02ac00f822316160c9c6078bb307b602641a480591796035c1f283e904b6277c18f815704b22fec027826b8f12160a12dc3e907ca0d441a4809907b60c9c607842d04462c2c15582a10db2096c0ab8bfb19d60c1c3d386fd08ce300c0d48d0715e1055e1a88635085a386430688b70b36455c108891f01e20ccc38b88450f4e0e54433881281af007c1a483db0c460d9441d826b02ad01661a4809907b6188c133937b00b20a8436f89df04b2035c16e84c70dd61bbc28242dd9346039a055c30f003e2ecc5ca8223067a0abc585826f181e02ac38e8bcb07a60b7445b8e1908f62fea187cb35061e364c0ae801e861f208c00f8bb31816088c58583eb17960c3c6c943eb8246022c5fd885b18050c3e5ca801f04462c2c214833d18162ecc2878bfb0fa2300c38284330c8614fc311882301320f3c18783eb1306155c22c83d7109d116629f92af0d1a277c53480cc861f10cc3218429055e188c08c876301e22c5446488f3239e0c3c38b825b1186214c150845907ae277c8a747058c8614fc0a5879e8a1f38640be88b7180623bc4d4850f0e2e28d20abc6d90089036606c81568a3b1c8441c86670e1d07fe23484fe83f7188c1e581fb192e0f5c36a41fb882e10dc3ca81fe83e307c444181fa84eb18f413a447b87a60c7c28e432186421bf438188af09c61e1445a43218c46325c580847b0f2a1ca419046618c7e188c41184c50a7e143c2cf8109019a3d644d586fd13022632287c63f04eb14fc3cf4239a682473a0ffc7850472115458d84c704ea07fa281c53f0a2d04663b186430c461b9c287872707fe139c08c8c17108d0dc620b83708473188c1ff84c704710576321810b02b90c9e21b831f0a060d941f3832708aa131c07343278efa0c9a281c66d0e5219821ebc6fd0e0608e21b8c62301bf20ec8d1869f0759036631e80d903ce131429f80df0a050d76381847a82bb1cb446b404b883a189c99e804a803f007c5f840b9821200a200fc0b91082007c4fc410387b20e1200fc0b9043e088c59a835d16160d241eb870502062f2c50a83db003e2ecc472837117f61c5c1c68c0302160574198877d04d6039c48d87248b3726844d288a511961fb42cd43d786922c2c3088b6114761be46968003116e22f40859157127638240cf8a1507b626fc5e58af1180628045f28527073213845fd84bf13650d761118b0b01722e540c58b61172a1c741118b0b043e2cd442080990696364c5d183db06ba2f2c1b883d717650dc64728bfb0c6a10b41a88e1902f60e3420488b71176300c8ab899d11f6057470488450ece0dc21aec8e517f60f6c5d1834b0836087c59a8635085a088c5858059122613545d985e31c320d7445b80e71236455c4ce82bd1c12211417a819f0f4e0ee413f88168b3735840b981dc82bb106c2cd401f8f1624bc0ae8065003e09721ebc78b020e2ac450886ff0db20d6407341fb88122be20e1c40903f61dbc0e1434783f647140f8410787b20d2c04c810682070d1c13381b30bd20f3c081410787ae2ac2046c08d0051040e08381030e6200a22cdc8db127d05761a382b902b910ae2a18c1c8733149c65442b786260c6c47a83e5248222e212ec185032200a20aec92f02b907662a98a1a819f11549a940b9843e088c4cd80cf0b36303459a8c0f16164bcc5ca8a43179602e4601807313fa0cd43df83c507de0fcc3908f0b14822fec31481d90ab2139c060842b1765030620887731c3226645a640b988523034208863315e206a446288c71b1622944c9890302e623445a680c1017227f43b381751766104c1ec84db147e0e0a0bac41110360d440ba876906da1dc44548399056e0972521c96913f929063df877706ce20ce0e888128b37290c60740cf8446166c31e8833181e2c2c5e58a43019e302c039890d17f6048c5208bb294872c2c5b0818b16d526b66b4878b07b2236c4d643438696) (ReplayFast.packedGroup 6 0x1cec4ea898b0b5e13f409740df9622181c31589d507ee262a015c865015a088c0158b97161a087c22f8643027210a45e683ad02262ed415b831301be1c0c5b1818b17e50ade303862b0b121b9c2b78e19116e22948ab89650426193407885230a561e7c4e9413990ca088c58686070c5616242118af1035223148ab88a512c60adc4588bb511ce02c404c813910ee14145f385310c9904e61898643161a181c4788bf308361bfc29581390ad61c9c282884b0a86269a15bcaf122ae258c0d486430c0e219431585890dce15bc1c68cdf0c9a2ed43d3852b1096274c39087270c4627ba015c969015a088c015821f04de1114343867b08ca19940eb82b688cb162409785af0afe16dc0c58b90825f181c315864d0a562e3c5f68bc7085215440d4838d187a2eb43d38694805702b4111862b043e09bc2228ae7160a19ec301852b0c9a16d42d78b0300562c1a089c3cb06aa105c49c87950fc902b632489f91486218c08985b50b1619244fc858919c61dc432188890a8602b42c583671a81044e10f8a290ed22bc4463887d118a22940d48425044628ac303856b10c6088c515858b0c9227e4097846508c209cc3218e1912b20fe43d383d90226212c409878109cd1d8e3b18c130f5a2f4233dc96312ca455c4528af10cf51dc64318be88ed3218c5e746e790ca2ff21fcc863176d0d8e27e89e0825f14ac5fa4011802204ba18bc64301b614fc30e836303d626ac38081ff046a1b9c39384e706160fe418b4427884e2e6c2118bd0802300441874765843e2cea264c42517990e1e35883868173032c05c430f8ab626f206fc41b0c3e037a0dac8250c7e154c3bb81b5037e132418745258796149227ec4fd136d119e23389b68ec716243d4467f8a5e19fa39dc9b71b2507ae30e81ea84eb042413a43cd83d2223a15dc3610799032e06582ba88bb106422e4025904e0092278c03b09e10b1e16381aa8acf43d47cb856722811cc62b38f7482b718bc0ad472997fa113c5f343df82822faa11ec63f07be08f238ec6f718551c2626289c68e0b00f4116886901f907fe29f81fe8ddf10b42148b9a8db744bc87684d91dd51b3e262859f025d1a461a88a0b15e1199618d83e50cc913260f684c88d0f2b9c5928b2f03162c9a341c17b175919ee4ed8bc68ccb1e24189843d0d42160a165c86b0595132630e85fd09920c3a2eecb5b0dea2d922a4cfb7212e163c84440aba1960b2483840598c0e07845fb80c30df214ac055805911da177448b4461813611842a484b48cc30f3c9ac41c381860d441df81c283e30d441df81f08aaf02748ff41eb83d6155c2634657999608aa300c0eb1989179e60381a9179d115e0c6841503ce0d5421784570d21175e4e78b748b6f2d742d78b5e818f0f6420b88230a4a031a2d2c397158515fe5f785af17d914961aa81bd04ba0afe0f682be8a3f1e0428f426984d20a9a1aec9ed17ed0b5e5108aca84f3198c332835c84330b5c4fb41ad983e1b3c13c81ad0431147e3c7845501dd1476247910c88af36f422b45198db61b84073450fa1f6165c7e644dd8fb216920ffc61d098a042408280cd03fe00a2263c8250c86147a232c53117d1118e4328b6288bf219459b44318676261a048c33b239d0236048808c879b066421883cc88930f146b48448886310c43c98a27199603445848bef08b3062c2228b5e886335a422c83d908be26ec21883c488bf0f6442e878b135a1ed44fa8b6713a2062c58844599ad213f41e2844987b210c62bf87b4825f14fc09743eb898a14fc69e423d8f82150c2f9823c879b066404983cd12450aa604c82a8879b19244fe89b710ca2cdc1e68223161a19844e9818b16c601cc6128981147a19ea1e6c02115a628945b180fb0a6e143c0b48b0d01622aca1b8c0db05ed0a4e2a9863d0a86026c25a8465137a13340828518825f026c09784b50212041414943498a56287a0ccc19916f5074e21281a90ad5066643189e50332074c5cc429388c600a211ec09b0881074e1ec82930f16334c2f38925174617841f786ff0eca08d440886c3109506664f2809303322c9c5cc84170f1620ec31183d9168e2bd45c7885d14122e6c45b86870f6a455c32b41c78a4a08f20ccc9e519962e62049c21f01262dec14989e5038e066419941c793ca2ad410e8af503a62e3c3018b4710c610345cc8417063608c4512834d1722090428785af0c5603c40e341d383a60344199c8631731074e1f581d285af25342f6429390ba2e6a049c21f0125095e3378e108127024c55d825701262784324810f112a13745db425781262aec049821d13c20cfc3248b4f15f6043c1a488950df22edc1378bac84a3181c2db41b1817a02ec5a8410f90ca2ed2049c21f0126131c08788b10c920ccc4fe410f90ca043c120862b0c920ccc2b78ad317fa14dc10e8b0d13ee258c4b38949114627f422c81b113a625dc16b41b1882610e4200819f0362072c0e889590f4e2d5c22483710706095c1ac84e681271924263809304a20d5421883cb08be27f420b8b4307590946324810f0126162c20b845901de2504224851c812728941a6810f08720f64049896d043a0a4c128878b1a3e10f2149c3d903d206543c88cd7003a0f344ba91a884a30904515809704a216bc139c86317fd094663386010c56071c07885370c92314c44a8b64838f))))) (q (q (q (ReplayFast.packedGroup 6 0x37e10c84790b7a0c842b740d980562472039c0ef0e5a024a02cd1b10331012e03989bb10ba00ac02583b500421e4c3158ad70c921cec47289d50b5e275c4e8852d00b22c4499b862705ca13545ed8ba30c9a258c8ab918d03262bc45cd89dd038a117202cca051c31012e039804b140e087442e807300562b5c29b804b140e101c324873b13760d844ec86070bda25cc45280f112ca036406f82410c8206ec4ca83e5084210d44ee8b9b06a2251c1b2805881b300ac0398ad70c921cec4dd8789063635041f28beb0c8203643c9404b858a01cc324873b13760d84015862f10ba2b5c056841d13ea4cdc025831b0d3e1bcc0bb89d1020202fc0a0813882ef01cc324873b07b626ec18d89d50dfa0d9436c816513ba109440b87a70d9a1f0c36887930ba6090a0b5c6c7077102b610580ac82cb1b64048415b8d762d6a09ccc0117ee071c5f54113994a090207cc62b02b5036631585330b6a1932048c3d3044e205a039d1b100e60364015809101d210e429b8445087a0d345128787087210f436f802b0462090407780f9042a14442a440f98802074440c40e980561924074822a812301cc06c802b156a01de074826f088a2a7c565818b155d01ce03980770872036410e8a2b00561eec3158021012e14dc43180910c0e044a048c43d07b620ba03bd1b1145200ac0398021012e14dc4318333067e1fcc05880ad083201dc5a08ce3032501de310853880e703640398077043a218c01580970a6e192450e82410c5603bc50b8a2b04a20864078809119c501de06c807319f2218c5e7802b012e285c077871700ed024620081d101f101de1998091043a28aa039ca17080e03641b080730ed20d448d88a290ed210940158097142e0d0429b862f03c60d3419986430d0a03ec10182db055e04e4465807b0d260f8c38b87370e6635bc65a884b1af235fc29d89430e961b7c03b85f882b716bc10c41398d0a03ec214823881a710940d480d2825f454447340f98e46112c47e881281eb078c34840d9805619244fe80d701b22aa42cd860701ea09043dd867901e214dc432897316c503d68d8862b0b12035c32489fd01b22aa42cd80ef0e2e14dc4328b97025e187c1588b6304a202440788c7f179903668d8864913fa02b44fa93370d3e189c0f3845f01ae0d8401580d904821eec4328b9716c60b6c38489d281b302b422f80d70c9227f42c480d913ae274c296860310ca2e5c19f87f3032602c40c7856e81b3162432489fd015a27d431381e708be035c41288650a6e2e5c5b1816905b602c44e981830286190c26284c70aea4d5a06bc02b02d502462118351081207842f680bb055e0cec45b88bd197623bc47585db103e2084048831105a203c407a80f9045e097c200823f033e0592069cc3d0b9e15aa066c5af03a5031e3df8816815b00ac27540738c92290a015c649018e1cec039802b018e21940698bb480e7219406380d708be18bc06680730c9227f4311802b124618fc4128b0d10b61b3c37380ad17cd035e32480c713fa01cc31183610056248c4a087cf019e004c41b931b025a035a067c7030dfa138a066c0730c92031c4fe802b12462094066407390ca031c32489fd044600ac491821f08be274c1b0886f09922c348d88073172e062c5b185c1121a1b9c10b815a819b107406c40c7819e031c01580cd02720d8c4e889e10576332c458878b124a087c4d683d913b2275437983b51032030c085862d2482071c4f5885d17d5033609c80cf018e208c0bb831f0c46088c4ec821f098a09d431e885b140e18b42cf89d5019a386434688b70dfa455c46c81b50b4e251c2214177819e04e4063822313b205dc47289d5043e281c3168e19116e455c4dc81b5833e0704108842513b905de06780c702ee187c3c483070aa60a4c7a041778272274411189d9076a282445e893b0186275442e86f9073214ac32383de8273033c19a83e50f7e031c1e285fb02720d9436188d28273033c0638445101d034e8d882ba819f00ac3c980c704de00ac3c980c717de088c49484591611031e015864913f2289c8ee80c705760fe2063c0c70c9227e40158a27066a108450e8a29078a1efc31f81b504e6088c515815b033e257c2d385590ab6139c29f8275019a26aa063c64913f200ac5138a1d145218bc1e282231456222411e872106921dc40bb8a4104e500ae32480cf0e76033c01582230c5626ec42e8b110c0e034c1b18bb913a222c4063852b13aa27742d7864d12c6455c578876481a7033c4dd813906360fa4472822310ba2c44303821f140e034c230847b17d627742da853103a5034e11180cf10ba281c015835d116e455c57880d313b904e611180cf10ba2c444ea85af06c204e2067d1b10055007621b801d19ae30fc49586a9019d04be30386e70ade09ea089cbff19c609ea056c53102ed00ae05682230c922174015873b17362c44089812f11ca11ec1da818b13a104be42e82231622192439d89d50b5e04bc4e884fd06c604e606f87390a621d9c6a08bea825f192439d885d04462c440c5852b076a244c06f411390ba00ac0568b9b043e281c1118b110c0e192439d89dd15e2231445288e9022622c44728789060e0c6c5dc83b506ba1bcc2028d61055e0cf429f846105a62fac1ed836906de14c4866411393ba2bc48ab8963118a229442e8b110c92) (ReplayFast.packedGroup 6 0x4241d48106812f35a41e28335018e139c1f78d34811b013c0db8223011a025c02a8011009e27e44fe8889018e0f140c78199036a1b7c39080c112d6071a046c04f0119020e3218235099615e202ac055009e020c1118097011b4bcc4fc4083809e040a02ac04f00aa040c00e405583a2076c008804f011a026c0d9805519e2055417b87350106036c35081ac81071a5c0b04055809e00440ed81d1011a075c09f82f701064d3c05c80550d42036e2dd902b07ca22e407c409b8a8633c421584bb027e050c17b408d83a2032c126808d061e150c05c8cf0811b076c00891a903660a540d6401181320042041c3e71a6d0046008808d0696036c111853f009e057c08580970c7a026c041810513f9020e06d83fd0a7e0c2c2e88082820b14fc2628663110e1f0c4a387a30106361c69e81d10e5e2052041c0db0106140204dc04f13fa0234111853f01b60d2c0af810b012e156431e87b90b4500461a580db0a7e026c008815e811b0d2c06d853f0686032c0c88185011a02e40af410387b227f2041d31706e10046027801103fe07ac4fc40118212020c0a5804f020a03c40e38103002227e2081c21f0376042c0c68429009e04e4111818f0822184c06d853f098a140427f86f30e0e1c042f185e102ba2314452810303ee0bb40b9821913f227f410d88890ba10576078891f162a08340c181bd033e138c2d64011838e087c0dd815d031a10a4111818f01b6013c09c8643104a004417b86f30d420ddc08188c5162a06f42ac84e707d5040e2088613114a264c0fb8e19106227f40b981990ece040a008c223262e00441258096843b104c26d84e704370d641ec8c928433063c0b98199012e05ec0e3861d26dd085e257804724050826402820883b3159418e401f893a0a048c981fa8027154c30c88230c6e226400981d90bfa1bb42718fa4803b007400f404f803a013a10ac01d06f9082600e895283f700742e141e9803a17120f3c01d0b91077e00e85ca83a700745e541c7803a2fea0dec01d180506ee00e8b34836f007460641b5803a2fc20d9c01d17c9066600e8bb2832700745b0418f803a2c2a0c6c01d1729060e00e8c0e82ff03648ac4177961e02f45fa417595462b045718adf01822b920b4d0f3001240c209ec13d0bd206cc08b413d874204f41a28267049a0bdc8158697012a0a9209ec13d1a9a10bc20c82b903ce21cc1a283a104ce02b41e881df038904f62f4816905d60d1413380a7079e0a82056c0ad014b217c05240a7814e04f40704169868a0e842f482670572042c053801718d6448c07082f9049a40ac34b82a482cf1f3c66741438d2e40aa09cc01d04523032089c8571671043e413882901cd04361b98b6c8203201c42540e98c32135204bc01d043e2cd40278c0d10362ecc585840918062e5421480f9012e2d8415780e901ea2f2a04bc01d1766300c08080e9012d040600e8b9518062cd45d980e9179600740d484290c66013c606881b081207841c68af101ea362c5fd88c5118e0ad40bc83171326240c0ba8b4d17e103e600e804f107903be3c48f41060d03a600e804f1485038e00e8229009d037e0ed881881b311cc50c40d789de4ca2069c25b01c6034c446849b21e5034e2538c5e81a30b6478040cd8c1215a2057c0af20ea1ff484f40af8ff61fe48394065844a0192056cc1110ae304a052c8591829025e00e8bcb1816022c59a4093803a2b42043c01d014901de240808680e7078c205881b06a2282c5cf4019803a0062032c01d00322b4202cc8a5081235840b388788097192c552402b88260f2c15f852506aa4afc0de82548043108c0ba401d8c92012c02c89bb0e76007466589e0803b012c00e8059140e024c21a89bb1046192439d89e108ce1e2c49285e10bca0f640108ba3079a0ae463c8c7706b2086c086845b036e0ba4057402180b227640258021137614dc4f088b113aa0074503809300560ed407c811280430164015802080b30074025805900ca025c5548ccb1651019600e864913fa2aa422f4059a3620164032804b012603a202cc05900ca007402583f91452285c0f4809301de147c23883d91a3d016600e804b00b201cc5734059812e019405689250de601dc025847900b102b600e804b00e62ca204bc01d009601cc5144077803a012c01580731549019600e804b00e6117a00ec04b003a2784324873b1376332c06c402190ba2b5a00ec01d0a6e01da00ec097004200ac10586490cae00ac03b809701a200843498631015a01948ee8457003a09043b480cd04e50196025819905760b6c0c98a170b5e0194139409780960fe4010820b01d101de010804b0056025c8d880770331034601580d30042034404b804b01be10546aa8625031a285c10480b101ad037e01580d30042034404b804b1456181406f8a170f7604042d785b504e60bec3b840df8056034c01080d1012e012c05d80d782d20162069c021009609bc1fc402181ae14dc06989d30c0619244fe804b021e22c401580d7015a037c23180210ade04060c9805881bf19244fe804b021e27d43c2933703ce274c20b80d7058a0b6c509817f013a06641608d650a1a2132069c64913fa012c08784170c4620ec3c286e90de609e44eb88b10056035c317846301be166c0c68143016205a40cc832103f61154120856f109a1e9c06988651799)) (q (ReplayFast.packedGroup 6 0x2b0c1eb8aca85f31d9c3b7876b157600740f542ed8fae4602175c61901590b9657380bd165d0b76023846d0103185404042dba0624074111901685b33b1c75a858f1d850b4e841908d0446427a168d08104aa41f2160c50f21bd0afe2c78ff88577435c85b8223218507ee24081fa83cf12040f341df8902077a15bc48108f90abe2408476855712049034023893e008a154c4a100450a9624e802280ff01fc011407d80fa008a150c52900450a4e2df8022850314d4011427b8936008a13cc499004509d6229802284e71144011426f894a008a12fc5b9004509762d8802284b7125401142578926008a12ac491004509362478022847f123401142398916008a11bc489004508ae243802284471214011421f8906008a10dc4750045085e25480228403128c01141ff8da6008a07ac42501e901ce212807282ef05dc0f5c13915a905be2d0816e80030fb400040f98d36085a00ec0f90039059e31f816683a7088c03241bd9466007200cc019192d06ee77e801c807310bc01c41b38d3609620d6c011066a0fcc224863f0f7e20942fd8f0b035a07ac26981b30bc6168a0d9c1d103fd06c624b8022835b17ec3df8832810b468c0428836831b1ee44a2413f831a04fc3a78027804e163c2c68fbc827f04fc7f18597227d06360c6874f0325068e2a0899f0ce1064e7da80270b2242520c6cfd9221a164488e417d8972048c2a381ae82ab0bbc3874145840203aa085c1b1047d04262bb814881b721645cd40d38a320aaa043c0d3097a008a02dc5270045013e8da810908dd00760278086803308ac30c80868023004400c8093009e0f6c4fe40118032024c02789f923620064049821f028a06ec08581d30022064c37b804f13fa27e406d805b078a06f40d486431096055438886b7003a08d20aac4c50a05016e0a280110326063415780db0032024c10f81bb0216074c21286f702aa078c40d804f13fa27e4390805b0f7e08d40de86df035200746f48818803b1b7c0be801d0f1e20620becfbb23420aa202dc7170032024c027805b018a05f483b8393071e22aa0bec01d02fa1b7c61a401180320044049417d887a139c3db878119020a44408410b8032042c04941458032024c0278138824712ec0a28022821b1d5c27840b9835a008a043c08701250186227802384ae02e45f4802317d601845f1811d096e0cd435f406180462fac0d980610b0a2f9c05c84e880c32f1409184d1046e2c0c05c8be903660184086824c8247068c5ef402b98f200aa05cc237160606cc0118beb017222c45d5840903462f7c1268221002614545968be3116e18cc8ab8b2b047102e65f081b300462fac05c808917ce048c5d58a33043612da091c02317d608dc581812302fa2f144378be28347197c0d9402390ae2fa412d81b30046040c32f81a2804706cc01182211659018611081b28047096c12e8be3046e2c0c12a8ac917c228bc0d9885717d2186477e802317562624291840902f622dc45e915712762204704891f171a067c03080f30a7a251c5ef84f701d22d641a086f9018e137c01983db01960eac0d08bc484bb162442c8be70366197c0d1885717d1096e42c8be684af09340d94255845206ca128c33f10f508de11281b283ff204c11b8816834708941108b2d0c6a2c0c30c8efd049a2eac5ef8be3047619fc0d188b7171a0e348ab8bc507a6032a0d1cb03081202e40f086190c662fac40e8be1060e4b4c07786f30452153c12181ff0a4628bc5ef8b59049a184497f8a0912e60d0406084c1116e03dc173803122ae0eac0d18e08849b08a4564410d97be043459642438bc617aa11fca9d017e2bf20d8c1b1121d08f65668739157507fe0ff8aec817302e411cd1b1171902e611482210c7612dc5968ac9236e1c3419a833f0e2e2d6405c824082bf11bc787846c82bb092c0af41599c3226641cd4155881e064a085c04f021505160a2815902aa0574742423185564bb4150422b8c32013a0ffc2c503fe26c405d8b1284371514027414b9046052a10cc1b715a5056e05f815b01762c12106c4130836095a0ffc0bf136107de56a885715ad07ae30a9266836f216456b41b5867e2e420ccc6af0d661ad482e40259076468c0128934832310641a740bf817a02fc575401f8ac6007a0c2c185044200620c7c04724690616110821f012500de353803683070f244c7416190b22cea0afc41306b21e041c0415d82b2123474c4159828a0554251848b1d0d055625384a50a39052e41280ac828b0b7443684a90926441209fc58d0b1e3fa2097c3e5197d042e52189f882131a9432c410790be2fca082c85f166d032e133842f1c12032c48f41039c72072c3d541018a9e177a048c3d309aa229c33687c502d6024207cc6190cd1036e0c9833d0319032e078819f0cc20ecc1f383ff09e9031e09d8b7303e5030629788be817310a407d823918e1026e5a286f5167d025e2eb86f90e39023657786f7163900061fd800106fd020e05e86110a5e04ba02ac33f0405004602789fd009e27e402a808d1a42104c1118011009e20943218889012e10f41f783f30bde18a404d8083030a47bc2ae8a2d01cd020e2098d21087a0fbc2f783f3012e22243218825043608741c180e71096020c26581dd0bfa05640a291868137104c690843d07de190c04d821d02020e0a04dc0cb04ba) (q (ReplayFast.packedGroup 6 0x39b2122c03f048a396c85740ab807e43bc3a4907e807f00fc00480ab25ca4274164913487070f948804381a10a423c11190a0806300c498c92e4824b0e041b281250e923a6a1c0ce3f1e6a08dc79d437da14a424c111908686f70ddc1b943799cde42c411b90ba86ef0ddc73f82231d190dde12b802321cd0dce87c9113046e3a7a1b8d06d20de088c83943219e363c5c1118f1880d70c84035829f0d361a5c1b983710e92438a1b9c7491cf50dc637086970d360c8412b90f50e9201aa190c6e100d61a5c14f874906410d3e1a790eb1cea095c86e429b83d61bd4083406b8d3a0a6c14f869b0dc201ac1b2ce63210208dc845436383be2b4a1acce97004644aa1a7c34f1d06088c748434f804608dc881432186423a241118e9a869700cc14e8e508273004434b869925521a6c370834b0a4600446da828100b604e4570434b8dbe1b8434b869b0a4600446da805b020d0d265f6860d16090d1e74d824d221d044e0898b3a868746c45cb4229845200420b0c161166d0cf605c91b506690cde3508e1d066d0cee87b90e504ae39f219ac3350676095412d8e9a86773a2410b910e866b3a8c89c8257222d0cce1928e891d36088c73d4325864243d412b90e28643008c11b910e863f0c4487e431d8cde198c04e8084862f06ac5c0803f1ce9023657586f901190bae437831705d6004218bc7c70382257a188c2a50446445a187c25f03fe427a185c25d0e710c16849882d211d0be6518936685a7095c1118e5c85a30b4c168822b054a422a15fc3e50f65085631b915711c2247a094c81922b206cc3ce41218252048410a42b78046085c76f42af84ae3b62155c2371dc50a267188e33044638d2143c06109bd09c61388f351e7608ac7a4427184e23cc41528f3c84e3088c12a8f36838b142478081c4847b08f476e822b1dc508f612a82a51db1085676d8eeb054a3ba20fdcd9f18c616020f8c3cf04ce4dec4bd86c50d8619aa0f3c1e704aa088c87f41e7a27e08ac87d41df867e2e5a08ec11d02ee215c58f41c3867e2bd20cbce8f1d42088c740417d8d120042099c65f002101ae09981c302fa095c1118e5d0d362584717806b0a0e09c427683db0aae27fc37281971cd61cd42c680e30a9a15b46138b23017a2b3a035c17d04ae070c0198e6707b6095c1118e5d12c238bc34d88551cd21ae48c086e51cd61b1c2c68e59048e01ac1bc417d8386397c011907d0d3605f4405918082fb008c83e8133212a00441ed885521220c144218c1282670a7c14481df02fa04ca0efc1c304be1f8c01989ff03be396472f8e6700d61b041118e5d12c238bc1bc824683bf1f8c36282570046474c83e41c38386398412b9088838708e41378e5e82fb095c3f4909482671fa4735403380d2393c0198ff880d3070c0998ff9095e3ffc359817d1ffa01a47fa880503bd01a615b81c302663fe4257817d00d208f2099c1e71ff204cc7fe86c11fda0a1c95141339ff207c449691bd1fee05f40e18ffd0266158c0fd41e782fa070c7fe8ff903ce077e0f881df125907c60be82af0385079e0e181d709663fe4360828b1fd9077e8de81e683af070c7fe84b1095a3ffc7fc8ff703b63fd41048f5503ae3ff40e184b11ffe076c7fa8805095a3fdc7fc86b304123d540e68fa103ce01a410a41d79ffa163c0e68fa0838700447fe8ff904aa3ffc1118ff713d203e411c81ab09ca19cc68d854b038605f412041c38c6e31d20bec1c3057e3ff2099c1d51ea900ce7fe825703be00cc0eb8ff4806700cc80181df1ffa0aac7d0858f0ffa079c4a88f2705f100ce0198ff703be3ff41558fa1002207c403d86731a361a943ad817d06f615ec25586c5100e3fd4114868b0f4208840d5896f0616022420b8fed2712226c09981271e0d077e7fe82ab1f42163c0198ff700be077c255823c85570bec0e581df80be3ff47aa802f00ee222c8de82ab0622400c2b281df0ffa0c3a155c05f1eaa00bc03b88851e4e0aac7fe431183e201ec0198ff702461a6c008830b061f07447fa430b911646f47fe88030eb6201c0f381df0b12157c92180890f350bee2a0801085f3017c7fe81cb05573e842c782aa802b090c00a42b783a23e8211ecffd1ffe283c35981e7042b4aac15b41f183e23ff2019cffd006607c60f89004806701ec22684b91ffa00cc3f18807200615844fd919303bd00ce03d844d09721b14008803300be3ff4370874d00ee400c442888b0eb63c9c8de80e7042a0adc0fd86b90abe400434586eb0c32021210acffd0b12163c3ee8fa1079e0ec45a441f18fd208520e1c1cf1f41066e42c8bf6819f2fcc0dd8bac805710bc01540c38eb6066a049c093018609040678acb03860c9435e85a51549070e06182410b660be42af841d082e08f454f40cf81860904067841d082e106c54f8abb14722aba067c093018609042a885b308fe1af421c8ac30e3e2a92061c0930186089454f40c38126197c04980c30c3218ec56580cf060a21c41f291a30d3e168c3ae84e6819f024c4378ac3018618642af87e30eb6033c04291a30f2a106c55d81c3155d033e3ad87cf012620d448d8897155e062c55a40c38126186431d8837003a27d441d8abb153e0f9420d884f155e030c120886f019e2b0c0e18aca8187024c30c883b08362abc31d83e5109e27d454f801d157620dc1a381f10186) (ReplayFast.packedGroup 6 0x14bc08a80f1155a050c9874141828208561fb81ad06e60ec41f3818504521bcc0e981130c8a02dc18b82ef023a2d2c4688767116e22f46a088191276091c0a1821518020a1c5fb414186e60ec40c28b39035a305437981d30ea602dc18b8bff05de2fd40bb89f1126e137c226814100c10fde0d68373076208a40fb43ed877e30421e5c55307950fae177831687cf074400a43e3827216a21f0c0eb015245521efc3df047206c483e43dfa112088c83f43d78e9201d21e8d13b045644421e6d08b212e087c840427984f243ac86f823f21e509e613c91030456449213cc21f04f24432008d1a50021005600a80108103020400842dd85ba0042094c12900210f2e9508010842b085400841fb83f600421e4c6770021013e0278010878b160400843b9a59600421dac7790021068e0d180108487090c008415f82be00421d9d27b0021040e08180108027004c00843b191260042074c0e9002105460a88010875b142c00843aba4a200421d4c4f300210e9e9548010816f02dc00843a18f6200421cdc56d00210e663ce80108113022400843959b3e00421c7d2d10021054e0a9801086f3465c008437790a200421b9c63700210dae31c801086cb185400843598c760042197c54700210ca62a28010863f14f400843178ca60042188c65100210c363278010860b186c00842f18c320042177c61700210bae5f9829317d90b9e17390810552398a173c217054a3972169c4e50aed0b3e19c86fa848f0a040fb405b8502016c56540b9897202e2112c6710021088601f86e483fb0d940fe82d320f907f61b282d30046397a0e3c385039a19520e0c799018505ae10b908c81c74c8417b86a1205502460b581c7044a2cc40e380e3159a106c30c8b07012230044eb889717da468c5c881b50a5e1bcc30540919662071c0718acd044a2c1c31a89d717da19fc5c88091116e08ec0e08bae8123071c20d88971802455c0e38e09033e186442c8bfd01d202444a38bc903522fe20e0c1bb10b22ff208cc16b159a2cc4216863505020d0416281c7044a2c1c20680bb022a03c407b80f301f62e4431c885910ae2ff45ff81bb0c322ebc329865f06b62fb437c82e70c2214540608119116e22f403d83e10566455c49d887f07b6084427084df0196176427c82a91792100c3aa81a1072a0dac38d8759061905ae11081c6824b215c5ff401fa16e436486b801f1ef1034617882ef074e0492015c1c1002208a40fe8247048a1f4c194816b01a200ac05686510a7a18f444e82cd08364b2c8d1891b0eb62512166c34d05a100ae0e08011048a0ca40b586510a7a07f40e982cd113a00ac1ad8cc50fb602e2015c2cd00220914194814b0ca20704123863d0056106c2e091a30b4e1f3448d40d183820044122832902d6052c328853d04521f4c0fe833901a20b3c01280ac859f0ce40e9835b198a21d2012c42f136a404c15c841b0049034619c8011048a194429e82290382091c31e8a25136a0b3420d92cb2346246c3ad80d0859b070419487d3015909260e18b4b067e2e62123c7d50b5101a603490a9214a3dbc3a09078848b004431e82eb0ca507f60e082de82d70f3c01f816a83af43e4889822b227905ae09c816b0dc9064e1378239036239ca0aad0bb1f0e444c886836d0ff62ed209cc03f230104965a4803f0545039607281b1054a4262072d07f0402420a013c0270325031e27280510ae62e12055c6a302a9023614e828b065d01d603a8311063e09548714075a1ea44e4115910e80d71d9c1b687f0807f1a5c34c86e10dbe02ac00892a9048a00fc14e806b105a1fdc608406b8d321a6c1bd403f8dbe1a5c34c8011255200fc2a2853d048a0a6c05691b1015601ac34e869b0dc2198c046807506c61fdc401837280eb25ec8d8803301ca46cc03a80c681cb00cc008863906061444063c12505a60ddc18289f320f9023612286df007e02ac03581390e921a6404687f710064292046c69d03ae01ec34b869900224aa429e829b01ca0e142fa817303fa0b3416780c7044a0232072c0e51769091601f86df0d321a5c34d80ab0dc2004495480ad048a0a748d88545048e1fdc4019140848f0d8c1c042458d361a5c19940ab8dbe1b8401f806b0d3a1a6c34b869900224aa429e8545015a46c405590b5201e0e6414e828b20ee412451282c5135e05447978f11217d02ae36f87490dc201ac055829d00221a5c34c92a90d360aec1bc882d0fea3042055c69b06e100fe03581390d2e00fc72586990d2e1a7409c806b007e1a6c05541fd96b61bd45bb40ab867206ac3a4913501560dac46a87af078d00fe09c869b0d2e1b840fe803f002107f6877909b053a3a540119126807f1a6c09c806b0dc200fc838829d071d00fe34b869b1b6a1a64954869d027206ac03586e10dbe1a0401f8229053a0a1418b8245048e4b9478482491dde0b141b480eb03fa3e4a122c8d5130a233c8af86970d361a64954869d027206ac03586df0d020914878904d105a0dac3fb8775178219741c292db03963f2a122c6970d3636d434c92a902721b8436f839b048a20b41ac439b82721a6437087f706b1091670a8930807f41fc84e803f0fee20b41b588d5126226142af859c807f00fc12282c920fd0e6686990b5004639c215fc3e907ca0afc197439395d2075a15fc511057d0e3e85790c70046)))) (q (q (ReplayFast.packedGroup 6 0x1ec004882b071e28941b880330726026c4f9810b1d8d00261458297053a1f8c03d8711058a006c1b880330136002475888d512ba46f42f8856103d1006e403801b070a07dc0da806b0ac21cc200dc807070a07dc00d806b8a4601ec3228099023a04d200fc5a9100e0dcc0c6803f0db2039c161829d035a1f8c1e58725099e20dc28889570162007c14b8385053a044c0fb806b01920dc41c08393064220b407d8b7e819306d42b087490acd01ae1458297053a01ac00dd0b1200e3efc00d8f7080d70e1404c882d1bca3e0c7e8905300d615941e1409b86963ecc7b3801b210102665db8b99067e0e4a00fc37d03ee1d241244001813e073c1f1801f0002027c04a81d502be023c0e781d3045233fc4a585c1019200a200fc00103aa027c04a815f079600ac0ed81d30b121c5404d86f301321db400f8bcd17fa2ed41f681591619026e0ea809f012a057c1e58001000e00ac04781cf03a606141148099129600a467f85590b5201d438a852302ea032404d844709920394364897d0e420332072ccff0be616a403d893d0de203c4088836305a203fc14786ab09c5033612780e68133075404f809502be00040ed83cb0e2a026406687ff100642ca066d0f321621fec87c40998e2a02640aa81d704561fdc86840998446200c3fa90c28003001c0ea809f012a023c0e781db03a606141148357013200041f180e502be0f2c014801100ea0694291807b01920a6c1258413088e2af417a826d070a02c40a883390ece03b409d88a1019a066c59840cd852603320d2c01107960184598807509b202a41ad81510496104c13680ed0536066e07d86f5174903960af801107c600a4064824b08262af4136815100ea09c404d829b01f62e5a000c08f012a0d5c01481db03aa001c04f815f0056073c0e98185045201ec07281ed00020c4429183cb06e60f8c26680c90bfa092c2098559070a0dfc34f879b07de246c0de85a907fe1b3429082a301e2044419c842702c2086407fc97f0c6a304a072c099011e02541ab802903da076c0ea8001000e0c44291809f02be0f2c01581cf03a60614114807b06e616241f184cd0bfa1564064824b08260e141bf869f0f360fbc48d81bd0d5a16a41ff86cd0a420a8c07883f502220ce4054842701ca2cc40308293209e42c47e690271efd039610c897f017a18d458840c981d6331451282cc815302a44018dbe81533bc44008ed2813302540ea809f02be2fcc01581cf07c62f1c0ea83cb17da07fc01581cf03b60a4c8688fe303360e448d8807120c9001e0ea809f012a057c1e5802b011e073c0ed81d3030a02640548007019203941ab80150052028417580fe82430d1430040ffa1d6431c7c88fe102c623dc59f8bd509f6069413e8705035503961e580e51f222fb43418b0481cb0f2c17540c9813e0a04054c09903aa027c04a815f04522b2c02d814103aa0f2c04f802b039e076c0e98229015242bc7be8fcb21d643bc0648ae315462b1c0bd83911582413400a828321da1d1407240c985262b3204cc3730762075404f809502be0f2c04c8bf5013e02540ea815f079602640d680bf90ae2fda04cc1ad06e60ec4003809903ed02a6003809f00c202645664007813e13441d18099012a05040e982a101920a7414b829f051606ac11680bf04ea018407f82c507060bdc0048c6b01c2029c05483e1119e2354050832d033a46f40908f291ee6073c0038fc2824304847a290631f220da45be8301212d04862c4880303d103fe04f81d30282025404c84d107460a84064829d052e0a7c05f806101d60b1c5ae40bf89a242bc07f8edb05ee02fa07fd0ef035641fc164822d18d6038405383e101423ccc0ce8f7d007607940e788cf000e3f2a064c09f054213441d1814103a606fc10280c906560a9479980ff02420a0c07240c9813e13441d182a1040a06140e98141037e032487780ff050608ba07fc141013e0a848778589209a1ad412280ff053242bc0ea81cf1efa409c7e54245851e08be3a2907e8193026426880eb058a03840508c6b013e0a8404a827500c20a945988f4501ee03ec1229063045e1ad413188dd20120e7c00481ab049606747c881630191091689382830e8a425a102c09f09a20e8c1509125013e059e0b390ec837f1344053814f0db5059e1119104829f09e412a82a521b90066129803f054d005600a801907ce37b200cc015048a0d5c05b814106e6059c1cc86c506a6226c09c84dd00320f540a741678452005405b8373011206fc2d485a303a2073c2ac879b070a0814110931702ce0a441258a2503f908161b985a30ab23c2c22041bf811220941ab813907aa08140a7c09f037e053c25a439986e6090c2d1414f86e6168434583852642053c8f240158396005210ac37307960e640e581950cfa4802043c1d5010d05061b983eb0281053e17781ed22f105060a083e704521bcc0a783f7042a21241fe805b010e43245f9872907f62ff21fec3f9044217cc47c43f786e60fdc1d883fc87f7255446f43f787ee0fea1fec69702861c2c3768d3c820b041459c43fb99fe073c09143f986e604e42d143f78ab20dcc4938287813e091e28c84ba842b270c1ca414f82820dcc09980b70762053a0a0c18506e60ec40d68113035a0dcc1d88215182a08540a083f706e60ec41f381d3062e17941778bf502ee) (ReplayFast.packedGroup 6 0x23e1ed835909b605741c3821d01ce0264645406d820e2fd2023c70b11ca1c3a013c09f008e009c036823904024232036c047004e427c11f908a80d31a7c061404783b6009c0ea806902aa0bec0234069808e08a425681cf00021524120404780d20c7c013804680d3076c0194047a12e426412a90888067023c03681d5008e0b7423685550ae211bc8d48001039e07541c28663006608a412080270d1e20bc3ee838b00d202bc1b78bb4811f08a4000816680db0b44013c22902be027c013806d011d009e04f81db03aa073c34780270a9204e440382970fc60a2c019816b01f217c408f8fb504463ecc18f89e881f300ec4ae80f9212505ae839811f1f6103e601d836912ba2484820406d8452148c25780f90d3601b405b918102cf09040e7802682bf0004120408f8a46023a0aad09720fe426483882091ed5054656181a91549053e178889c828f04e40768b6e826b3ab475782551d5104be1b585fc818f0bc406391a28257278c54f411f8b1e058c0ec9092822f08a4120410d9c7638fc1118e3c8217079c08890e9054a447206fcfd9054a3f2202fc05f06e903361e582df039a02e2063c3e5265901b6099805080bf15543ad83c480a3011c1d1928d08de1e3406f4043871e49041d34035869a28940664031808600c401a824d04ae449a021c0350062441c1378346806b00c47448e9504720d1a018c335066600b601a802d00622154194831103a60c7c110813916de086405691a3074e08340ad403192c200c2016c961006a00b4018cee704ae3bca016c051100e042c021869b0d8a043c18680c71016443c18880350fc607740c2802d08d605bc988402da1a6017c8a0802d021a40cc018895d023e0e2c0368f4a821b0c7c8d4410b80861a6c02886c5021e0c340638311006a00b4403880b0fc60ca412b8f8b217e447c1b681dd030a042c27285fd02de043413f829120b6423c02e812b04ee0f1a086d11f1f1642fc1b6802d070a407c55d895d023e0e2c79f806d80da07ea085d11f217e1f8c8d4928d063204a480f93810391014601a8051221e04347cb89611de603143f18329063e46a418c9033073609042cb8fe503a2434c1b4890903a6042c833828505ed04366fd810c80a3014408b930b052a204a08bc03504ae0144062811706520e6c12085911fb609fc82d91a909ca07447c58dd5008642fc4ad812f223d0436021813480a300d412b901f018a045c4b08dd500861b64028928d09ca04d42af87e31f16051c086911e828f3754021812f861a15da028d01f06ca3b9c3f18329008601442348f8b03a60f6c358836b217e0da4409810b157615c41b39375028d045e34d831f08d500d618f8035066a0ccc74d8e8906520c6408b86c51016088208bc0c5073616341204035866a0ccc4b08e371d36318419480431ce200d418680c7100639140e9831f23520c6472b855f06d2042c0978abd028e22e408b8ac082170b2c358810a828f04bc55e88b915f602f40048307177d00d619a833310aa1f8c73889611c6e3184021830d018e391401a831f23524a3418c85091cae00342bb8185031e07ec9c08ea4826b0c34063c0c70365045e566830703ed04460f3911481cb1b0c920814301d203b428881a2806f039401b40ff81fe1d3c39b909081ff446439f908c81db1b0c11040e581ca095c0b540e59cbe095473240e18e7e01ba038c6f517ed01be037833b044601c206ec36b062d00de84f8e6304b6422a00fc01f006d03361739083213e008c73240c99fae3f341158fe2817f1c4414b829d05e5026e160809b0b1a163c7e9409b8f4a3f2204cc0b902e20e2204ac1d301c1006e00d8278811f0f7c1e64075869e064c035c34f00d639dc10f8e8480e308dc74e406fa2220cec0118e8a80d70d3c126827b21bd019e0038f94803f007c86882232165007e115801e806f00dc85e405b86e603742d081ed05f900de85682a5217500a6114805a8037006c100814e8037059c11c81b121c1002605f8bf4800f001c11182a51f11001e7c082551ef50006000831f00020bbc1b983168003023c04a809f003600a400081db0012205c3e188190056074c114800701d206ec0759361198a0e72003c09f0452023c04a801b0052076c0008009103207540af81cf03a6001c08b812119fe0b4428992f707ad007e85882552159006e0e7894a800f076c00080091032075404f809502be0f2c015822900e2001c19c8a250546092c01b4007800206b404f802b084e01c4114800703b6002440c87e30a4602540ea815f011e073c0e9818500f6162400d828f129600a4050806700ea4bdc2e3893d01e201ac00f811303ee08f44bf8635163d01ae03583d100de08ac0cc90bb1fae3e1c813905680df43447f18f95221a419435c902680d7088c15290bd1fb23e2482c85d52231019e035806f04460a9485e8fd91f12416480e816300ce1c12037c74321a23f8c7ca910d24f24192035c743003f42cc7c08fcf202e414487083910ea1006e004809f012a07540af82d08013073c1b98001031a001c188809f012a07540af802b011e076c0e98185045200fc36c810f01ce132c037859f00520dcc0c6803f0db2039c161810f0996167c14b829d035a0f2c2c485a9100e0e141af801f02e203c40538111087600241be82bb144a051c03581f680130a5c4038385053a)) (q (ReplayFast.packedGroup 6 0x18e00482f100c608cc5d180e90dfe0592031c2291596074c582800903762eb420483db085a148c178815b13920a3407880fb171e10bc13380cb118a229470c81f317da05cc1358337060d017e1148acb03a600248d88b8f067e03ec214828d02b6054c2228bc7028e00240c28b2f03a62c1402f8bed071a0e5c067405f801206145978af1118e240c4588bad0d962fcc1ed88f480bb0bec25d4053831646c45c8404f84520dac17d8225076205143888eec808f08a48d8834d144a074c07580271c5e3b1c17d82571d8501161ed8818805f0f6c18c81491031007e1b581710d42011c283401d824a300200cc2f101b9004607d8342800b004400288030fee1fac40080190fc6000400e913d227e02e43e787e3003a37d41b284730259007600980b7042a12ac0a34019802246c400280110fc620043f587f7100600643e487cf003a0bc4044800105f60c7c0a3889d003e246c119401d90021fdc40187e30fd6001400880190f9200740a3913d0ebe000405c401d803a0bec4f38224803b1f2417d8721050d00661b9884b227e45140a38699076a1f7c04480e5018d004600c800506e6200c40087e3077a21640528bd105e20efc18b822903a606145dc8523000206dc58881610e2600740088c010d3e1e14379860d005e2e6c01d8b67068202ec4c380f1034604cc2ab80eb1de100ee37f83450496034c118402f867e03ec30584310075006600280a505e208940154005800a006405287e310b224cc5e883bf030a2ee40b088b1072e300200cc00510b230243f1818502c218cc11481d3162206dc05288030fee1fac40083bd00320d8439c8c01005e011406d867f02662fda022c85903a62c443f18267009e44f43c1804522920d1489d8b670e7a1ccc05d91252272171c054404584ce01143bd841b0572275c4e08002809f490c02f83b90396055a017c22903a62c441c5913f009e2e6c33082670396073c8348f9b1d4201741308369005e238c81b83bb052201dc0f8404f85fe0cfc33f90a717ee275c1a64019800a216460487e3030a0584319822903a62c440db838b014a200c40083bd17720f041aa89cb003a2414600878522be183400c86d501b619fc17c803b97ee275c5b34019a486014c83291fb2219001600288030fee1fac40083bd06b21f8c00c80890076212c063913f01da0ed4072403b85e206143f186750cce00ec89e80c306ee468c1d48225000620fc027894f1a4500ee178822505d9006600c8359104a1f8c89f8df5227a19d433387bd01860d9489d831700760cbc169800280771c2c051401986b21f8c0a383b500120064425932d228a050c1f783e5018a027c14d8ea105f608a40e98317225a0d9426b81270e2a3be47a78587224500661da87e30cea199c36280e70e161d6c8a082fb0e8e44aa002c35910061fdc40087e3263e0c0c00291b1003200ec18b836505de1c5489e912b02861d1c8a0403b807644f40c486a50e2a0e84001403b85f604e200cc229263e0bc40a9834d144a427c1128138800b4c7c3e584330716200c3fb88010fc606f41aa8229000a46c400c82c506c20ef41e089072012092c508868b0ebe05a200cc34d144a427c34590a4800b0d64181931f077a157c0ca801904520d841c5880310021f8c0c183c1069a2894483890b004e427c7b688ad0776398c09c802f00ee00140c040198f961c8c22a82670382094c0e38018806b3f5c72682371f99007e1148034800f007c003825504b6315a00fcdf518b6095c6e740079b96085c627400380360ca412080b9000e076c01d83d70006206440b80670e9e1cfc89d4003800e0ce400d832900760f5c37980030172076c0e780c9030a052c00f8ad3166e0d8c511874f0e7e04fc0d482b922762f3436480d1198a1f6a00fc00700760f5c05c81db003e1fac40087f7022244f439f8067227500ee05c81db039e018c003833904ba097c01d80df0b22042c04783d7015e01a407f40af8dd603fa047c8190b062ff201dc255044600ea033c6eb00d1018e0ea80b8800f02e40ed801f03aa001a01dd0e10b1e3f3a003c0b905a2001c0338063221a43cc01d82db01fa233c8af828320ca24641324063800e019c00d82d10652090403182230b1e3f3c0e780b880c702e4870803b05b60da407e88d5234e498c047403b851e02e2003c0b905a2018c00382a504aa00ec14790108077095400d83290482097405c8bc306d200ec46a91a70302058c047c1cf01bd018e05c82d1015e018c047901b1786233c16a915f01724a941419056811f02e414782d080c708ac057801b0652090405c82d1051e0a0c0478063209d02be7bf822b1f0d023e11586b30436405482782e30b55020642c885f163e0ac40bb407d90be07aa03ac197004608dc88a406b86ca05fa02cc36b0765015625a807480130154114800900da2b2c1ac81ad076609045f6805904ba0a041d585e506b20ecc1ed807d063201ac0a1851680d7449c3a49097053a01aa03ed12510321cdc3a1912925ee449a02cc35907661b8c1ed880c80ab01540c28b2e80ab0bec1948acb03a601b40048bf5160a06b41208969178e2bc446288a511a202cc0ad88c911e606a421286331b1605cc466820b0c26078440d8523236222245c7833f01f6015438c807b00fa0f6c0ee814d0392023c5d6817b00b22fb426181010101) (q (ReplayFast.packedGroup 6 0x2fc174828b00a3074c05880a7004e0cc408f404987b6205c14b829d070500d61ed8817026611149968b6f00470a5c1f283f102860a7417a401d8266074c0118051006a00740d691b10f6e000c36f8235087a139c26586b707ca032c07780be806b0e3c07480c500cd0076099811d006a00043228113001218440f080510052045c00181d5100e1b1414e8583021e02d400e806104ba3b746d890eb062204040a640358266014436f80010005008e0e983db0266008c01788e5105e002412c8137070e0774322811302da00d4061806b0cfa001a01ac19f02660f6c017882f08de096408b81c90f8a089c1d7810f099600d49218007002500d647283c5027a17dc3778ca115ba101446288a501bd008e0e983db026602e436f8807071e002401181ad12d246c43db8235087a139c08b84cb07de01bc0658a1101e2015c077874b028a049405e817715ea2bfc57d807303520c2401a8faf04463eb2011c1330172201c1c7800906f61b140e983db0c8a047408981450202008c0248061003a030c04785830aaa081c3f0809902120432024c133028a040405c8807071e1914004837b005239dc73980d5003a159472080e7040e012445e8099033a228c16780ce81ab39dc1ed80c30b06045c0e5858f1c91008e0a280b9100e0dec1c786c50f4e0f6c099802301aa095c095801d0186023c2c18555040e1f8404c8f31021304f4084412b82661e9c05c88070046095c6d48da7028a015418880090c2207841bd86c50dbe043c014855f029a159446c8f7b01ce132c10388b7025e0264798899d0e4a036409540d5828a015418881330172201c1c780090c22078436283db0dbe043c0148db11b5e052400e814d11b2132c097854f02de07740b980d501cd053608b93470c66154409784bf0fdd052605c8807071e1b141ed81330186023c2c18555040e1f8404c8f35027a379406c8b98804700241ed8061004608dc00e80c3011e160c08b854f02e618cc2cc8dfd01cd051614481418282008c1554141855e3b72084c03101b220b45cc40db8a120c4406d409f8dc60ab2043c969035a04cc17d86e3013e12f40228809010e04240ee4087835e021a09fc77f0cfa04ee2738b6e826f0f6c4b481ad026e06cc4f48d23251904de1ed8969035a0114417857b12f2348c237412b826602641bd8513064a20b438b80b3175104a617d80010282475402e87250dba2362031c2f1011208940314127874a024a06ec0dd05de01641ed818f1a262062084c1c91a25004e1b5810880230044009408184520202090c22902410256114809481330dac04c412585ca004a08fc249002504661148118804b08a4012411d823a004a08dc36b038904560ef80128223070c00940c18182004a041c0830025042e4e68012820f25dc00940b5816a004a080c22918d503fe101801281fb08a40dc40fb822a004a07cc67f002503de11d8012802f08a400b40f58452250a02bc22900ad03ce448801281df08a46d640eb96da004a073c1f500250396638801281bf145400940db86d63c0206cc0fb002502f605e801281a714bc00940d1845203aa067c13b0025033609b801281970dac29040c98452046a049c2290699022e1a0801280fb0cfc00940718df21772032c0711829012e0098b97009603ec21485cc809708a4009836311822e5a01bc251002500860138036802708a400981851549004e0e982290416004c42081f702662b2c54f8021159e019403e8aaf05ae062c45b8ab522ae01fc025407d8452004c420821903ee06ec55d88e5071e2b343b3830a80cb08a40098841079207da010c229153e004c420821903ee06ec55d82f102062b3470c88b7117a455c49d8e09033e08941b582290026210410c81f702062b341d8852302662b2c030894701d22abc034872a802708a40108ad704522b4c0998acb00ca024c8d88acd156a22c455d81d3030a004c54f8aa5159e062c0458aaf02a62b0a032c22900fa2b4a010c22915ae0324032802081931114064402184522a7c0998acb03d61bd40108acd0196056455d40cb84522a7c0f58411030a2a9411483d901920c9c1f781ad159e25a456181331596083c4c88b4d0ece2842010c22923622ad40f58a9f035a2b3c4b48021157604cc1d086b0804308a456184230822206c0998acb030a2a940a8804b0c6603d46c588c5118e0ad44c9890300422d32064c229155e074c54f822902662b2c0c591b11569031e066800280f3072c0c381d500f10316403813880430784010407f879e01fa061c365025102ee178831c810b0bc404240b786ca036200dc4b3003502ce21687e6815f0d9423940a385e208ca04ec3050321023e1b2857c804305e4010407f85e2032a03bc2f101dd01a6114815b02562b2a033c7c30005017e1e787db03b9002e004801900120bec02f8185165e018c5fb86350015018e00981ad028e00041d680b8801708a417d805f030a2cbc0158bc7084a148c56581d300122c140f08a37103a018c0dd8103175a2fb41a4840906a2386445b88bd22ae22cc4518213042203dc079819f0342251c0748b5b02b62724159813b00fe002c48889150a9e33fa031c85917e5017e1148241030a2cbc319822904820bec29181d300120bc4582805f17ee21645f981bb07b62eb40318bc7071a2fb407788e5060e33ac2aa809d0fc1) (ReplayFast.packedGroup 6 0x185000e46c400b8001020a000400b800303a604cc0928b2700fa001c178808900c608940238117028e0034051830f05d20012003c001002e0582002c003000207fc7788125000602040344001802e000c0e980010266001417882250052082c42c81ff1622018c0a391b1022e044457a863304be0c3c06c80ff01263d2403d80a301ea1bcc19e40058cb6000a000c001000a04cc003802903de034403480092362024c0238ec4801346c408540078006216400b81ef00d200a40688bf716ce0d7437c8021117a01ec49d803109be155c226800e800b00041e481ef000a04cc068400585f6001c0be8009017a004c0028b64800f04cc388400581a6265a000c00b02660004002800905f6004c5cc80d901f201f4319808301fa001c5db400582660004002400b800604cc000801104be03f40158005001602f43088013179e2e6421280d9006e01f4079889f11421ccc47788a5062a0f740fc401182660042009c85f0005004600181ff001602f40008005002200fc00b8003044219bc09c813b0149004600181ef04163bc442f80ef173203647a44005802e46c4056400180060f2416281ef03c600640058611017a028c37f800d002200040ea81db039e253c08b80051da63dd48588fc50156025401e8273034e058c80680a11e1208b44344011802e028c379841b001600442e39025017207f407680e08023000c1dc80051da607440a28eb9191e32440148823083e004c16f8ee3097e045c2c9859525fd003600180171046097c14981170122154c1fc802305be07440544007802e000400a805c8007003408b8007001a006c17d831f0a46005c0a581d3003a07840058bfd0e52041c308825d00220bc40a78003008236bc6d8863301f203440808b97029a46c41a290fb004a1d8a008c0170021000e00d831f001a001c17d8017029e06140b0814705f6000a00ec1d3002e2c3200dc019001a005c07e801183a62c340568133236200240c28105002222dc8ab80e5172d004600b80eb18210036006801100020172008c133001a089417882fb0c1e005c0a182fb0486475411282f1015a00043e486b7048d003600b800d07c60fe40c282210cde00fc0998029000e004405d80850b821bcc00081d10076007a008c1470159003e15b82a91de100360998007001a048c1d1801a801b074c0c28133000e005c00080b9029e035c23680ad00120414586800f001a46c405e80c9002204d2003c3a1003a005c2a983f902660e6c67f80c7039e001c05781cb23520e5409686cd05c1008e2a98365073633fc063804d00b50076099801c8043103404580c0803b005c00e91b1015a22c408b8021030a0582010cbb517e6074c60980ad161a03dc45b915715e201fc5e6401d822e0e840148017022a074c0c2801d00da2c3408280bd18221bd4025401d802e0e840148185003a0c4c379801f83a6045459b800b020e012a00ec1d302c218cc5868b9701f2002a00bc017004e007c1d083db0266007408180c3110e02d438883670e4a024a00fc18503a60f6c02c8133022e002c0348047003e0ce408580230e22191408987250c22271431988b722ae008401780388043045c0898af1004238245e8402387420f6c02c813311ea0c6c3c48ceb00ee0fa415f80430ec2240447f40218046044a00fc13300b2074c0348047022e06141d083db003e011400180210f1a15ec2b891a905ba11bc04981dd024e09a48e4401f8052074c005803301e201a4068801f019e2284452835d141a10b401a401f80f6050400f830700e200b201ac1d300d2002c068889f1142455c4528af115ba276c0cf82d901260484142807900bd00ce03480cd1142229450680fb06b900be4178226804f005c099802f044a0c1403482fb0032002438885ff004e045c0c280350c8a044c4e288b722ae267407280330e4a0124704891f033e008c07883d3085e146c1db87170dae366c059404982660894182806905f6006404b80d3009d00ce0198b9a806b00bc0c28087013d00be0138117026600bc0e9800b01a201a40208b5d160e014c01a404184ba018476e4027830a009c099802f03a603440348001028900d65ae81191801009e09982fb0346090c430843f025203d200ec3db026602dc0614017830a005c371801c8047045c0d485e710ae2f4200ec13105f60e84099801d01ba0744406401d85f6006411286dd06f2068c007800d009a03241d0822505f604cc0d1860f0646038a00bc13307b6007440b88130dbe1d9c00b802f12f206cc94688e50f220274004813f0226191408e81dd0046067c70488c5114a03dc0758bb6802f0f6c00e88130ece205c36f8133002e1b64074800903a6015401381130c8a04740118311006a00cc1a280b5023601bc421807521d2065c12b90fa806b18d407c403390ae2e62013c8170dbe204c9968b6f07e6036c2734023982a01945a54017803a04cc00b88e50122002c0e7800100c2026c08b4017803a0f6c40b829d003a008c019813307b6204c3b38817052e0a2c17b80b10082074c00b8101014e111c013832d0e92047a019c01d006a0f6c4098767102e1b7c09986f30e1640ac15e829d011a012420c811d023e00ca024c13305160a7436f902b0de6014405f402387b6204c3b3881702660f9401180490de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36991 : (runProg 6 (evenMask 217) (s36991,get4 s36991 0) p36991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h32 h56 h64 h76 h80 h84 h96 h99 h103 h108 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3070 64),Z7508,(R u1 Z3 1)⟩,⟨(R u80 Z712 80),(R (R Z4378 u32 32) u96 96),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1498 93),(R (R Z5737 u32 32) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),(R Z6644 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3337,(R Z7645 u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1020 84),Z4656,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨Z2522,Z6846,Z2522,Z2522⟩⟩,⟨⟨(R Z326 u39 39),Z3574,Z7761,(R Z326 u39 39)⟩,⟨Z1154,Z5132,Z1154,Z1154⟩,⟨Z1973,Z6248,Z1973,Z1973⟩,⟨Z2770,(R Z7044 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R Z483 u12 12),Z3833,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1355,(R (R Z5521 u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6476,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2976,Z7251,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 (R u29 Z3125 29) 45),(R Z7535 u99 99),(R u65 Z29 65)⟩,⟨(R u80 (R u76 Z810 76) 80),(R (R Z4472 u32 32) u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1553,Z5786,Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z6683,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z194,Z3393,(R Z7668 u108 108),Z194⟩,⟨(R u84 Z1036 84),Z4758,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1834,Z6094,Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R Z6867 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z356,Z3637,(R Z7789 u99 99),Z356⟩,⟨Z1182,Z5176,Z1182,Z1182⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6362,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2827 103),Z7114,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z524,Z3882,Z524,Z524⟩,⟨Z1395,Z5554,Z1395,Z1395⟩,⟨Z2231,Z6520,Z2231,Z2231⟩,⟨Z2996,Z7308,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3211,Z7575,(R u65 Z62 65)⟩,⟨Z901,(R (R Z4527 u32 32) u96 96),Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6754,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z265,Z3458,(R Z7701 u99 99),Z265⟩,⟨(R u93 Z1083 93),Z4835,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),(R Z6142 u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2591 49),Z6971,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z382,Z3691,(R Z7824 u108 108),Z382⟩,⟨(R u56 Z1217 56),Z5304,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2061 103),(R Z6414 u99 99),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u56 Z2850 56),(R Z7141 u99 99),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u76 Z548 76),Z4028,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),Z5650,(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨Z2259,Z6560,Z2259,Z2259⟩,⟨Z3032,(R Z7344 u99 99),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3276 64),(R Z7603 u99 99),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),(R (R Z4551 u32 32) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1749,Z6012,Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z6821,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3503,(R Z7735 u99 99),Z292⟩,⟨Z1133,Z4874,Z1133,Z1133⟩,⟨Z1948,Z6196,Z1948,Z1948⟩,⟨(R u84 Z2670 84),(R Z7001 u99 99),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,⟨Z1307,(R (R Z5459 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2150,Z6451,Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R Z7218 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4210 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5710 u32 32) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6602 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,(R Z7370 u108 108),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3082,(R Z7513 u99 99),(R u1 Z11 1)⟩,⟨Z722,Z4388,Z722,Z722⟩,⟨(R u29 Z1506 29),(R (R Z5742 u32 32) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6658,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3353,(R Z7652 u99 99),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1024 84),Z4676,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,(R Z6068 u99 99),Z1822,Z1822⟩,⟨(R u49 Z2526 49),(R Z6851 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3585,(R Z7772 u99 99),(R u103 Z333 103)⟩,⟨Z1161,(R (R Z5142 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u103 Z2006 103),(R Z6260 u99 99),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2780,(R Z7086 u99 99),Z2780,Z2780⟩⟩,⟨⟨Z491,Z3856,Z491,Z491⟩,⟨Z1359,Z5530,Z1359,Z1359⟩,⟨Z2189,Z6484,Z2189,Z2189⟩,⟨Z2984,(R Z7259 u99 99),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u93 Z3151 93) 109),Z7541,(R u65 Z34 65)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4504,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1567 29),Z5814,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2381,Z6694,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z226 65),Z3401,Z7675,(R u65 Z226 65)⟩,⟨(R u84 Z1040 84),Z4799,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1838,Z6106,Z1838,Z1838⟩,⟨(R u113 Z2558 113),(R Z6892 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z363,Z3644,(R Z7799 u108 108),Z363⟩,⟨Z1192,(R (R Z5236 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2043,Z6372,Z2043,Z2043⟩,⟨Z2831,Z7120,Z2831,Z2831⟩⟩,⟨⟨Z531,Z3894,Z531,Z531⟩,⟨Z1402,Z5586,Z1402,Z1402⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6535 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3005,Z7318,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3257,Z7583,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R (R Z4532 u32 32) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,Z6769,Z2435,Z2435⟩⟩,⟨⟨Z270,Z3464,Z7706,Z270⟩,⟨Z1108,(R (R Z4849 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z6150,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6977,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z386,Z3716,Z7844,Z386⟩,⟨(R u84 Z1233 84),Z5424,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2069,(R Z6422 u108 108),Z2069,Z2069⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7152 u108 108),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z564,Z4130,Z564,Z564⟩,⟨(R u84 Z1441 84),(R (R Z5656 u32 32) u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2267 u12 12),(R Z6572 u99 99),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3037,(R Z7353 u99 99),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3317,(R Z7616 u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),Z4556,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6825,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3528,(R Z7739 u99 99),Z296⟩,⟨Z1137,Z5068,Z1137,Z1137⟩,⟨Z1957,(R Z6208 u108 108),Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R Z7009 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨Z2157,(R Z6458 u99 99),Z2157,Z2157⟩,⟨Z2953,(R Z7229 u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5715 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6610,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3058 64),Z7386,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3100 u128 128),(R Z7522 u99 99),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4422,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5750 u32 32) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6666,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3372,(R Z7656 u99 99),(R u76 Z178 76)⟩,⟨(R u84 Z1028 84),Z4700,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1826,(R Z6075 u108 108),Z1826,Z1826⟩,⟨(R u49 Z2530 49),(R Z6856 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3593,(R (R Z7778 u99 99) u108 108),(R u103 Z342 103)⟩,⟨Z1170,(R (R Z5147 u32 32) u96 96),Z1170,Z1170⟩,⟨(R u103 Z2013 103),Z6274,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2784 u120 120),(R Z7098 u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z499 76),Z3873,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1368,(R (R Z5535 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2199,Z6496,Z2199,Z2199⟩,⟨Z2988,(R Z7265 u108 108),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3183,(R Z7546 u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4514 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5935,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z6721,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z247,Z3418,(R Z7690 u108 108),Z247⟩,⟨(R u29 Z1050 29),Z4803,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1863,Z6121,Z1863,Z1863⟩,⟨(R u49 Z2577 49),Z6907,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z372,Z3651,Z7805,Z372⟩,⟨Z1197,(R (R Z5261 u32 32) u96 96),Z1197,Z1197⟩,⟨(R u56 Z2047 56),Z6386,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2841 56),(R Z7128 u99 99),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z539 76),Z3996,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1406,(R (R Z5602 u32 32) u96 96),Z1406,Z1406⟩,⟨Z2244,(R Z6543 u108 108),Z2244,Z2244⟩,⟨Z3018,Z7332,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3261 u128 128),Z7591,(R u65 Z70 65)⟩,⟨(R u84 Z923 84),(R (R Z4536 u32 32) u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1724,(R Z5996 u99 99),Z1724,Z1724⟩,⟨(R u80 Z2476 80),Z6796,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z282,Z3489,(R Z7712 u108 108),Z282⟩,⟨Z1116,(R (R Z4854 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1924,Z6160,Z1924,Z1924⟩,⟨Z2628,(R Z6983 u99 99),Z2628,Z2628⟩⟩,⟨⟨Z392,Z3725,Z392,Z392⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2859 56),Z7165,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4146 u32 32) u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u84 Z1448 84),(R (R Z5662 u32 32) u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2299 45),(R Z6580 u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3043,Z7357,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7635,(R u65 Z117 65)⟩,⟨(R u84 Z972 84),Z4584,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1762,Z6034,Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z6834,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3538,Z7745,Z300⟩,⟨Z1141,Z5096,Z1141,Z1141⟩,⟨Z1964,Z6218,Z1964,Z1964⟩,⟨Z2731,(R Z7016 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z455,Z3793,Z455,Z455⟩,⟨Z1330,Z5474,Z1330,Z1330⟩,⟨Z2170,Z6464,Z2170,Z2170⟩,⟨Z2964,Z7238,Z2964,Z2964⟩⟩,⟨⟨Z688,(R (R Z4327 u32 32) u96 96),Z688,Z688⟩,⟨(R u93 Z1490 93),(R (R Z5720 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6618,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3062,Z7493,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3104 u108 108) u128 128),(R Z7531 u99 99),(R u65 Z25 65)⟩,⟨(R u80 Z759 80),Z4450,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1534 93),Z5756,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z6678,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3382,Z7661,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1032 84),Z4728,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1830,Z6084,Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R Z6863 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3620,(R Z7783 u99 99),(R u103 Z346 103)⟩,⟨Z1177,Z5156,Z1177,Z1177⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6350,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u56 Z2791 56),(R Z7109 u99 99),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z504,Z3878,Z504,Z504⟩,⟨Z1381,(R (R Z5540 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2210,Z6512,Z2210,Z2210⟩,⟨Z2992,(R Z7275 u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3206 u128 128),Z7559,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4518 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5966,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6736,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z256,Z3452,(R Z7697 u99 99),Z256⟩,⟨(R u93 Z1070 93),Z4820,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6130,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u49 Z2587 49),(R Z6925 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3672,(R Z7818 u108 108),(R Z378 u16 16)⟩,⟨Z1201,(R (R Z5266 u32 32) u96 96),Z1201,Z1201⟩,⟨(R Z2052 u39 39),Z6404,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u56 Z2846 56),(R Z7137 u99 99),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z544 76),Z4009,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1410,(R (R Z5607 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2250,Z6550,Z2250,Z2250⟩,⟨Z3028,(R Z7336 u108 108),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u56 Z3269 56) 64),(R Z7599 u99 99),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4546 u32 32) u96 96),Z934,Z934⟩,⟨Z1734,(R Z6004 u108 108),Z1734,Z1734⟩,⟨(R u49 Z2493 49),Z6806,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z288,Z3496,Z7720,Z288⟩,⟨Z1121,Z4859,Z1121,Z1121⟩,⟨Z1943,Z6187,Z1943,Z1943⟩,⟨(R u84 Z2663 84),(R Z6992 u99 99),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u80 Z397 80),Z3735,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1287 93),(R (R Z5454 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2916,Z7207,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z605 76),Z4154,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1455 76),Z5697,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2306 45),(R Z6588 u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3047,(R Z7364 u99 99),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3327,Z7640,(R Z139 u99 99)⟩,⟨(R u84 Z1016 84),Z4604,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1787 u39 39),Z6050,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z306,Z3564,(R Z7751 u108 108),Z306⟩,⟨Z1145,Z5109,Z1145,Z1145⟩,⟨Z1968,Z6238,Z1968,Z1968⟩,⟨(R u56 Z2750 56),(R Z7020 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z476,Z3818,Z476,Z476⟩,⟨Z1348,Z5508,Z1348,Z1348⟩,⟨Z2180,Z6471,Z2180,Z2180⟩,⟨Z2970,Z7245,Z2970,Z2970⟩⟩,⟨⟨(R Z695 u16 16),Z4334,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5732 u32 32) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z6634 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3066,(R Z7503 u99 99),Z3066,Z3066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3071 64),Z7509,(R u1 Z5 1)⟩,⟨(R u80 Z713 80),(R (R Z4379 u32 32) u96 96),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1499 93),(R (R Z5738 u32 32) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R Z6648 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3339,Z7646,(R Z163 u12 12)⟩,⟨(R u84 Z1021 84),Z4664,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1819,Z6062,Z1819,Z1819⟩,⟨(R u49 Z2523 49),(R Z6848 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z329,Z3575,(R (R Z7769 u99 99) u108 108),Z329⟩,⟨Z1155,(R (R Z5138 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1974,Z6252,Z1974,Z1974⟩,⟨Z2777,Z7056,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z486 76),Z3843,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1356,Z5526,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6478,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2978,Z7252,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3141 93) 109),(R Z7537 u99 99),(R u65 Z30 65)⟩,⟨(R u80 (R u76 Z814 76) 80),Z4476,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1564 29),Z5787,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6684,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3395,(R Z7669 u108 108),(R u1 Z195 1)⟩,⟨(R u84 Z1037 84),Z4765,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1835,Z6096,Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z3639,(R Z7792 u99 99),Z357⟩,⟨Z1184,Z5180,Z1184,Z1184⟩,⟨Z2030,(R Z6366 u99 99),Z2030,Z2030⟩,⟨Z2828,Z7115,Z2828,Z2828⟩⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,⟨Z1396,Z5567,Z1396,Z1396⟩,⟨(R (R Z2236 u99 99) u108 108),Z6524,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z2997,(R Z7311 u99 99),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3216 64),Z7576,(R u65 Z63 65)⟩,⟨(R Z904 u20 20),(R (R Z4528 u32 32) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5982,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6757 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z267,Z3460,(R Z7702 u99 99),Z267⟩,⟨(R u93 Z1088 93),(R (R Z4838 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1894 u39 39),(R Z6144 u108 108),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6973 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,Z3708,(R Z7825 u108 108),Z383⟩,⟨(R (R Z1222 u20 20) u32 32),Z5306,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨(R u103 Z2063 103),(R Z6416 u99 99),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7143 u99 99),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z550,Z4030,Z550,Z550⟩,⟨(R (R Z1437 u12 12) u20 20),Z5651,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2264 u12 12),Z6562,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3033,Z7345,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u56 Z3278 56) 64),(R Z7605 u108 108),(R u1 Z100 1)⟩,⟨(R Z959 u20 20),(R (R Z4552 u32 32) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1751,Z6014,Z1751,Z1751⟩,⟨(R u113 Z2506 113),(R Z6822 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3505,(R Z7736 u99 99),Z293⟩,⟨Z1134,Z4886,Z1134,Z1134⟩,⟨Z1950,(R Z6198 u99 99),Z1950,Z1950⟩,⟨(R u84 Z2674 84),(R (R Z7002 u99 99) u108 108),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3758,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,(R (R Z5461 u32 32) u96 96),Z1309,Z1309⟩,⟨Z2151,Z6452,Z2151,Z2151⟩,⟨(R u113 Z2934 113),(R Z7220 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4211 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5711 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R Z6604 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R Z7377 u108 108),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3087,Z7514,(R u1 Z18 1)⟩,⟨Z724,Z4401,Z724,Z724⟩,⟨(R u29 Z1507 29),(R (R Z5744 u32 32) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6660,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3355,(R (R Z7653 u99 99) u108 108),(R (R Z167 u12 12) u20 20)⟩,⟨(R u84 Z1025 84),Z4684,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z6070,Z1823,Z1823⟩,⟨(R u49 Z2527 49),(R Z6852 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3586,(R Z7774 u99 99),(R u103 Z336 103)⟩,⟨Z1165,(R (R Z5143 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u103 Z2007 103),(R Z6268 u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2781 u120 120),Z7087,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z496 76),Z3861,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1360,Z5531,Z1360,Z1360⟩,⟨Z2191,Z6486,Z2191,Z2191⟩,⟨Z2985,(R Z7260 u99 99),Z2985,Z2985⟩⟩⟩,⟨⟨⟨Z35,Z3158,Z7542,Z35⟩,⟨(R (R u80 Z827 80) u96 96),Z4508,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u29 Z1568 29),Z5816,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3405,Z7680,(R u65 Z232 65)⟩,⟨(R u84 Z1041 84),Z4800,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1856,Z6114,Z1856,Z1856⟩,⟨Z2574,Z6893,Z2574,Z2574⟩⟩,⟨⟨Z365,Z3645,(R Z7800 u108 108),Z365⟩,⟨Z1193,Z5252,Z1193,Z1193⟩,⟨(R u56 Z2044 56),(R Z6374 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u103 Z2832 103),(R Z7121 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z533 u12 12),Z3990,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1403,(R (R Z5598 u32 32) u96 96),Z1403,Z1403⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6536 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3006,Z7320,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3258 u128 128),(R Z7588 u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),(R (R Z4533 u32 32) u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2452 64),(R Z6770 u99 99),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z276,Z3465,Z7707,Z276⟩,⟨Z1111,(R (R Z4850 u32 32) u96 96),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6154,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),Z6978,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3718,Z7846,(R u80 Z387 80)⟩,⟨(R u84 Z1239 84),Z5425,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2071,(R Z6424 u108 108),Z2071,Z2071⟩,⟨(R u56 Z2856 56),(R Z7153 u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4132,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1442 76),(R (R Z5658 u32 32) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2268 u12 12),(R (R Z6574 u99 99) u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3038,Z7354,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3318,Z7625,(R u1 Z104 1)⟩,⟨(R u84 Z969 84),Z4564,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1759,Z6022,Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z6827,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z297,Z3531,(R Z7741 u108 108),Z297⟩,⟨Z1138,(R (R Z5091 u32 32) u96 96),Z1138,Z1138⟩,⟨Z1961,Z6210,Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z7010,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨Z2158,(R Z6460 u99 99),Z2158,Z2158⟩,⟨Z2958,Z7230,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5716 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6612,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3059 64),Z7390,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3101 u108 108) u128 128),Z7523,(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z4426 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5751 u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z6668,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3373,(R Z7657 u99 99),(R u84 Z179 84)⟩,⟨(R u84 Z1029 84),Z4704,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6857,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3594,(R (R Z7779 u99 99) u108 108),Z343⟩,⟨Z1171,Z5148,Z1171,Z1171⟩,⟨(R u103 Z2019 103),Z6278,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2785,Z7099,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z500 76),Z3874,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1369,(R (R Z5536 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2204,(R Z6498 u99 99),Z2204,Z2204⟩,⟨Z2989,Z7269,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3201,(R Z7547 u108 108),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4515 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5954,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),(R Z6722 u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z249,Z3427,Z7691,Z249⟩,⟨(R u29 Z1051 29),Z4810,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6122,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u49 Z2578 49),Z6912,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3665,Z7806,(R Z374 u16 16)⟩,⟨Z1198,(R (R Z5262 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2048,Z6390,Z2048,Z2048⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7129,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4006 u32 32) u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1407,(R (R Z5603 u32 32) u96 96),Z1407,Z1407⟩,⟨Z2245,(R Z6544 u108 108),Z2245,Z2245⟩,⟨Z3020,Z7333,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3263,Z7592,(R u65 Z71 65)⟩,⟨(R u84 Z924 84),(R (R Z4542 u32 32) u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1725,Z5998,Z1725,Z1725⟩,⟨(R (R Z2482 u108 108) u128 128),Z6798,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z283,Z3491,(R Z7713 u108 108),Z283⟩,⟨Z1117,(R (R Z4856 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1936,Z6178,Z1936,Z1936⟩,⟨(R u56 Z2645 56),(R Z6985 u108 108),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u80 Z393 80),Z3726,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1266 29),(R (R Z5443 u32 32) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7176,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4147 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1449 76),Z5674,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2300 45),(R Z6582 u99 99),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3044,Z7360,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3324,(R Z7636 u108 108),(R u65 Z125 65)⟩,⟨Z979,Z4588,Z979,Z979⟩,⟨Z1763,Z6036,Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R Z6839 u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z302,Z3540,(R Z7748 u108 108),Z302⟩,⟨Z1142,Z5099,Z1142,Z1142⟩,⟨Z1965,Z6220,Z1965,Z1965⟩,⟨Z2734,(R Z7017 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1332,Z5478,Z1332,Z1332⟩,⟨Z2171,(R Z6466 u108 108),Z2171,Z2171⟩,⟨Z2965,Z7240,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4328 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5722 u32 32) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3063 64),(R Z7494 u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3115 29) 45),(R (R Z7532 u99 99) u108 108),(R u65 Z26 65)⟩,⟨Z776,Z4452,Z776,Z776⟩,⟨(R u93 Z1535 93),Z5771,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),Z6680,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3384,Z7662,(R u76 Z185 76)⟩,⟨(R u84 Z1033 84),Z4732,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R Z6864 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3632,(R Z7784 u99 99),Z347⟩,⟨Z1178,Z5162,Z1178,Z1178⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6354,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u56 Z2792 56),(R Z7111 u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z505,Z3879,Z505,Z505⟩,⟨Z1383,(R (R Z5541 u32 32) u96 96),Z1383,Z1383⟩,⟨Z2211,Z6514,Z2211,Z2211⟩,⟨Z2993,(R Z7276 u108 108),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3207 u128 128),Z7567,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4519 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1604 u96 96),Z5968,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2411 109),Z6738,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z261,Z3454,(R (R Z7698 u99 99) u108 108),Z261⟩,⟨(R u93 Z1076 93),(R (R Z4827 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6134 u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u49 Z2588 49),Z6951,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3675,(R Z7819 u108 108),(R Z379 u16 16)⟩,⟨Z1204,(R (R Z5267 u32 32) u96 96),Z1204,Z1204⟩,⟨(R u103 Z2057 103),Z6408,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u56 Z2847 56),(R (R Z7138 u99 99) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u76 Z545 76),Z4010,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1411,Z5608,Z1411,Z1411⟩,⟨Z2253,Z6552,Z2253,Z2253⟩,⟨Z3029,Z7338,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3270 64),(R Z7600 u99 99),(R u1 Z90 1)⟩,⟨Z936,(R (R Z4547 u32 32) u96 96),Z936,Z936⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R u49 Z2494 49),(R Z6809 u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z289,Z3498,Z7725,Z289⟩,⟨Z1124,Z4861,Z1124,Z1124⟩,⟨Z1945,Z6188,Z1945,Z1945⟩,⟨(R u84 Z2664 84),Z6993,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z398,Z3737,Z398,Z398⟩,⟨(R u93 Z1292 93),(R (R Z5455 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6442,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z7210,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4156,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5699,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2307 45),(R Z6590 u99 99),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3048,(R Z7365 u99 99),Z3048,Z3048⟩⟩⟩,⟨⟨⟨Z141,Z3328,Z7641,Z141⟩,⟨(R u84 Z1017 84),Z4616,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1788 u39 39),Z6052,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6843,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3566,(R Z7752 u108 108),Z308⟩,⟨Z1146,(R (R Z5116 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1969,Z6242,Z1969,Z1969⟩,⟨Z2754,Z7022,Z2754,Z2754⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨Z1349,(R (R Z5510 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2182,Z6472,Z2182,Z2182⟩,⟨Z2972,(R Z7248 u99 99),Z2972,Z2972⟩⟩,⟨⟨Z696,Z4336,Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5733 u32 32) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R Z6636 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,Z7504,Z3067,Z3067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3072,Z7510,(R u1 Z9 1)⟩,⟨Z714,Z4384,Z714,Z714⟩,⟨Z1500,(R (R Z5740 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6654,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3351,Z7647,(R Z164 u20 20)⟩,⟨(R u84 Z1022 84),Z4668,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1820,Z6064,Z1820,Z1820⟩,⟨(R u49 Z2524 49),(R (R Z6849 u99 99) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3581,(R Z7770 u99 99),(R u103 Z330 103)⟩,⟨Z1158,(R (R Z5139 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,⟨Z2778,(R Z7059 u99 99),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z488 76),Z3847,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1357,Z5527,Z1357,Z1357⟩,⟨Z2187,Z6480,Z2187,Z2187⟩,⟨Z2979,(R Z7257 u99 99),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3147 93) 109),(R Z7539 u108 108),(R u65 Z31 65)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4492,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1565 29),Z5797,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z6690,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3397,(R Z7670 u108 108),(R u1 Z207 1)⟩,⟨(R u84 Z1038 84),(R (R Z4773 u32 32) u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1836,Z6102,Z1836,Z1836⟩,⟨(R u113 Z2556 113),Z6875,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z3641,(R Z7797 u108 108),Z359⟩,⟨Z1186,(R (R Z5211 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2041,(R Z6368 u99 99),Z2041,Z2041⟩,⟨(R u103 Z2829 103),Z7116,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z529,Z3885,Z529,Z529⟩,⟨Z1400,Z5570,Z1400,Z1400⟩,⟨(R (R Z2237 u99 99) u108 108),Z6528,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z2998,Z7312,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3237,(R Z7579 u99 99),(R u65 Z64 65)⟩,⟨(R Z905 u20 20),(R (R Z4530 u32 32) u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5984,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6759,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z268,Z3462,(R Z7703 u99 99),Z268⟩,⟨Z1095,Z4839,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6146,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2603 113),Z6974,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3710,(R Z7830 u108 108),(R u80 Z384 80)⟩,⟨(R u84 Z1228 84),Z5310,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2065 103),Z6418,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u56 Z2853 56),(R Z7145 u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z555,Z4031,Z555,Z555⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R Z5653 u32 32) u96 96),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R Z2265 u12 12),Z6564,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3034,(R Z7346 u108 108),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 (R u56 Z3281 56) 64),(R Z7612 u108 108),(R u1 Z101 1)⟩,⟨(R Z960 u20 20),Z4553,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1753,Z6016,Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z6823,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z294,Z3506,(R Z7737 u99 99),Z294⟩,⟨Z1135,Z4901,Z1135,Z1135⟩,⟨Z1951,(R Z6200 u99 99),Z1951,Z1951⟩,⟨(R Z2675 u120 120),(R Z7003 u99 99),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z429,Z3759,Z429,Z429⟩,⟨Z1310,(R (R Z5462 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2152,Z6454,Z2152,Z2152⟩,⟨Z2942,Z7227,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4212 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5712 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6606,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,(R Z7378 u108 108),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3093,(R Z7515 u108 108),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),Z4402,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5745 u32 32) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6662,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u76 Z172 76),Z3357,(R Z7654 u99 99),(R u76 Z172 76)⟩,⟨(R u84 Z1026 84),Z4688,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1824,Z6072,Z1824,Z1824⟩,⟨(R u49 Z2528 49),(R Z6853 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3589,(R (R Z7776 u99 99) u108 108),Z340⟩,⟨Z1167,(R (R Z5145 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u103 Z2011 103),Z6270,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2782 u120 120),(R Z7088 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z497 76),Z3866,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1362,(R (R Z5532 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2197,Z6488,Z2197,Z2197⟩,⟨Z2986,(R Z7261 u99 99),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3169 64),Z7543,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4512,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5850,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z6704,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3413,(R Z7688 u99 99),(R u65 Z233 65)⟩,⟨Z1042,Z4801,Z1042,Z1042⟩,⟨Z1857,Z6118,Z1857,Z1857⟩,⟨Z2575,(R Z6894 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z366,Z3647,(R Z7801 u108 108),Z366⟩,⟨Z1195,(R (R Z5258 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2045,Z6378,Z2045,Z2045⟩,⟨(R u103 Z2833 103),Z7122,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z534 u12 12),Z3992,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1404,(R (R Z5599 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2241 u99 99),Z6538,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3009,Z7322,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3259 u128 128),Z7589,(R u65 Z68 65)⟩,⟨(R u84 Z921 84),(R (R Z4534 u32 32) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R Z2457 u16 16),(R Z6772 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,Z3467,Z7709,Z277⟩,⟨Z1113,(R (R Z4852 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6156,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2616 113),Z6979,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3719,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R Z1251 u96 96) u120 120),Z5426,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z6426,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7154 u108 108),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4136,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1443,(R (R Z5660 u32 32) u96 96),Z1443,Z1443⟩,⟨(R u45 Z2297 45),(R (R Z6576 u99 99) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,(R Z7355 u108 108),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3319,Z7633,(R u65 Z115 65)⟩,⟨(R u84 Z970 84),Z4568,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1760,Z6024,Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z6831,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z3533,Z7742,Z298⟩,⟨Z1139,Z5092,Z1139,Z1139⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7011,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5467,Z1323,Z1323⟩,⟨Z2159,Z6462,Z2159,Z2159⟩,⟨Z2959,(R Z7231 u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5718 u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6614,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3060,Z7489,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3102 u108 108),(R Z7524 u108 108),(R u65 Z23 65)⟩,⟨(R u80 Z755 80),Z4432,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),(R (R Z5752 u32 32) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z6674,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3375,(R Z7658 u99 99),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1030 84),Z4708,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6858,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3595,(R (R Z7780 u99 99) u108 108),(R u103 Z344 103)⟩,⟨Z1172,Z5150,Z1172,Z1172⟩,⟨(R u103 Z2023 103),Z6280,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2786 u120 120),Z7107,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z501 76),Z3875,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1370,(R (R Z5537 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2207,(R Z6500 u99 99),Z2207,Z2207⟩,⟨Z2990,(R Z7272 u108 108),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3202,(R Z7548 u108 108),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4516 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5958,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),(R Z6724 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z250,Z3430,Z7692,Z250⟩,⟨(R u29 Z1056 29),(R (R Z4815 u32 32) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6123,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u49 Z2579 49),Z6920,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3670,Z7809,(R Z375 u16 16)⟩,⟨Z1199,(R (R Z5263 u32 32) u96 96),Z1199,Z1199⟩,⟨(R u56 Z2049 56),Z6394,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2844 56),(R Z7130 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4007 u32 32) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1408,(R (R Z5605 u32 32) u96 96),Z1408,Z1408⟩,⟨Z2247,Z6546,Z2247,Z2247⟩,⟨Z3023,(R Z7334 u99 99),Z3023,Z3023⟩⟩⟩,⟨⟨⟨Z87,(R u64 Z3265 64),(R Z7597 u99 99),Z87⟩,⟨Z926,(R (R Z4543 u32 32) u96 96),Z926,Z926⟩,⟨Z1729,Z6000,Z1729,Z1729⟩,⟨(R u49 Z2490 49),(R Z6799 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3493,(R Z7714 u108 108),Z285⟩,⟨Z1118,(R (R Z4857 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨(R Z2652 u20 20),Z6986,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u80 Z394 80),Z3729,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1281 93),Z5444,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6434,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2863 56),Z7203,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4150,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5677,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2302 45),(R Z6584 u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,(R Z7362 u99 99),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,Z7637,(R u65 Z126 65)⟩,⟨Z980,Z4600,Z980,Z980⟩,⟨Z1774,Z6038,Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z6840,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z303,Z3542,(R Z7749 u108 108),Z303⟩,⟨Z1143,(R (R Z5104 u32 32) u96 96),Z1143,Z1143⟩,⟨Z1966,Z6222,Z1966,Z1966⟩,⟨(R u56 Z2748 56),(R Z7018 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z465,Z3799,Z465,Z465⟩,⟨Z1343,Z5480,Z1343,Z1343⟩,⟨Z2172,(R Z6468 u108 108),Z2172,Z2172⟩,⟨Z2968,(R Z7241 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R Z693 u16 16),Z4330,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5723 u32 32) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6630 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3064 64),Z7501,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3121 29) 45),(R Z7533 u99 99),(R u65 Z27 65)⟩,⟨(R u80 (R u76 Z804 76) 80),(R (R Z4470 u32 32) u96 96),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1536 93),Z5774,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),Z6681,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3385,Z7664,(R u84 Z186 84)⟩,⟨(R u84 Z1034 84),Z4755,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1832,Z6090,Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6865 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3633,(R Z7785 u99 99),Z353⟩,⟨Z1180,Z5163,Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z6356,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 Z2796 56),Z7112,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z510,Z3880,Z510,Z510⟩,⟨Z1386,Z5545,Z1386,Z1386⟩,⟨Z2212,Z6516,Z2212,Z2212⟩,⟨Z2994,Z7284,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3208 u128 128),(R Z7569 u99 99),(R u1 Z44 1)⟩,⟨Z883,(R (R Z4520 u32 32) u96 96),Z883,Z883⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6739 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z262,Z3455,(R Z7699 u99 99),Z262⟩,⟨(R u93 Z1077 93),Z4828,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u108 108),(R Z6136 u99 99),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2589 49),Z6954,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z380,Z3677,(R Z7820 u108 108),Z380⟩,⟨(R u56 Z1205 56),Z5271,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2058 103),Z6410,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7139 u99 99),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4012,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1413,Z5618,Z1413,Z1413⟩,⟨Z2254,Z6554,Z2254,Z2254⟩,⟨Z3030,Z7341,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u56 Z3272 56) 64),(R Z7601 u99 99),(R u1 Z91 1)⟩,⟨Z953,(R (R Z4548 u32 32) u96 96),Z953,Z953⟩,⟨Z1736,Z6008,Z1736,Z1736⟩,⟨(R u49 Z2496 49),Z6819,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z290,Z3500,(R Z7733 u99 99),Z290⟩,⟨Z1125,Z4862,Z1125,Z1125⟩,⟨Z1946,Z6192,Z1946,Z1946⟩,⟨Z2668,(R Z6994 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u80 Z399 80),Z3738,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1293 93),(R (R Z5457 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6444,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7211,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4171,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1470 29),Z5701,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2309 45),(R Z6592 u99 99),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3049,(R Z7366 u99 99),Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z148,Z3333,(R Z7643 u99 99),Z148⟩,⟨(R u84 Z1018 84),Z4620,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,Z6054,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6844,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3570,Z7754,(R Z322 u39 39)⟩,⟨Z1147,Z5118,Z1147,Z1147⟩,⟨Z1971,Z6244,Z1971,Z1971⟩,⟨Z2768,Z7029,Z2768,Z2768⟩⟩,⟨⟨(R Z480 u12 12),Z3829,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1353,Z5514,Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6474,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2973,Z7249,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z708 80),Z4348,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),(R (R Z5735 u32 32) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R Z6638 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3068,(R Z7505 u108 108),Z3068,Z3068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3080,Z7512,(R u1 Z10 1)⟩,⟨Z715,Z4387,Z715,Z715⟩,⟨(R u29 Z1505 29),(R (R Z5741 u32 32) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6656,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3352,Z7649,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1023 84),Z4672,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1821,(R Z6066 u99 99),Z1821,Z1821⟩,⟨(R u49 Z2525 49),(R Z6850 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z332,Z3582,(R Z7771 u99 99),Z332⟩,⟨Z1160,(R (R Z5141 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1976,(R Z6258 u99 99),Z1976,Z1976⟩,⟨Z2779,Z7083,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z489 76),Z3854,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6482,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2983,(R (R Z7258 u99 99) u108 108),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3150 93) 109),Z7540,(R u65 Z32 65)⟩,⟨(R u80 Z818 80),Z4494,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1566 29),Z5804,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z6692,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3399,(R Z7671 u108 108),(R u65 Z221 65)⟩,⟨(R u84 Z1039 84),Z4774,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,Z6104,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6876,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3642,(R Z7798 u108 108),Z360⟩,⟨Z1191,(R (R Z5224 u32 32) u96 96),Z1191,Z1191⟩,⟨(R u56 Z2042 56),Z6370,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u103 Z2830 103),(R Z7119 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z530,Z3887,Z530,Z530⟩,⟨Z1401,Z5580,Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z6534 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,(R Z7313 u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3255,(R Z7581 u108 108),(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R (R Z4531 u32 32) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5986,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),Z6766,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z269,Z3463,(R Z7705 u108 108),Z269⟩,⟨Z1107,Z4846,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6148,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z6975 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z385,Z3715,Z7835,Z385⟩,⟨Z1230,(R (R Z5420 u32 32) u96 96),Z1230,Z1230⟩,⟨Z2067,Z6420,Z2067,Z2067⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7150,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R Z5654 u32 32) u96 96),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R Z2266 u12 12),(R Z6570 u99 99),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3035,Z7347,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R Z3287 u32 32) 64),(R Z7613 u108 108),(R u1 Z102 1)⟩,⟨(R u84 Z967 84),Z4554,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1755,Z6018,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6824,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z295,Z3527,(R Z7738 u99 99),Z295⟩,⟨Z1136,(R (R Z5062 u32 32) u96 96),Z1136,Z1136⟩,⟨Z1956,Z6204,Z1956,Z1956⟩,⟨Z2681,(R Z7004 u99 99),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),Z3761,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R (R Z5463 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2156,Z6456,Z2156,Z2156⟩,⟨Z2946,Z7228,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4234,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5714 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3056,(R Z7380 u108 108),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3099 u108 108) u128 128),Z7517,(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4403,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5746 u32 32) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6664,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3359,(R Z7655 u99 99),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z1027 84),Z4692,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,(R Z6074 u108 108),Z1825,Z1825⟩,⟨(R u49 Z2529 49),(R Z6854 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3591,(R (R Z7777 u99 99) u108 108),(R u103 Z341 103)⟩,⟨Z1169,(R (R Z5146 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u103 Z2012 103),Z6272,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2783 u120 120),Z7095,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z498 76),Z3868,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1364,(R (R Z5533 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2198,Z6494,Z2198,Z2198⟩,⟨Z2987,(R Z7263 u99 99),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3171 64),Z7544,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4513 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5854,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6719,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3417,Z7689,Z244⟩,⟨(R u29 Z1044 29),(R (R Z4802 u32 32) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z6120,Z1860,Z1860⟩,⟨(R u49 Z2576 49),Z6895,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z369,Z3649,Z7803,Z369⟩,⟨Z1196,(R (R Z5259 u32 32) u96 96),Z1196,Z1196⟩,⟨(R u56 Z2046 56),Z6382,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2835 u120 120),Z7123,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3994,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1405,(R (R Z5601 u32 32) u96 96),Z1405,Z1405⟩,⟨Z2243,(R Z6542 u108 108),Z2243,Z2243⟩,⟨Z3012,(R Z7323 u99 99),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3260 u128 128),(R Z7590 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),(R (R Z4535 u32 32) u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,(R Z5994 u99 99),Z1723,Z1723⟩,⟨(R u80 Z2470 80),Z6794,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z281,Z3488,Z7710,Z281⟩,⟨Z1114,(R (R Z4853 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z6158,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2626 u99 99),Z6982,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u80 Z390 80),Z3724,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1254,(R (R Z5432 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7156 u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4138,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5661 u32 32) u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2298 45),(R Z6578 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,Z7356,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,(R Z7634 u99 99),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),Z4570,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z6832 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z299,Z3536,Z7743,Z299⟩,⟨Z1140,Z5093,Z1140,Z1140⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R u113 Z2719 113),Z7013,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨Z2161,Z6463,Z2161,Z2161⟩,⟨Z2962,Z7235,Z2962,Z2962⟩⟩,⟨⟨Z671,(R (R Z4326 u32 32) u96 96),Z671,Z671⟩,⟨(R u93 Z1489 93),(R (R Z5719 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6616,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,(R Z7492 u99 99),Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3103 u108 108) u128 128),Z7525,(R u65 Z24 65)⟩,⟨(R u80 Z758 80),Z4444,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z5754,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6676,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3378,(R Z7660 u108 108),(R u76 Z182 76)⟩,⟨(R u84 Z1031 84),Z4724,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1829,Z6082,Z1829,Z1829⟩,⟨(R u113 Z2549 113),Z6860,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3613,(R Z7782 u99 99),(R u103 Z345 103)⟩,⟨Z1173,Z5152,Z1173,Z1173⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6288,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2787,Z7108,Z2787,Z2787⟩⟩,⟨⟨Z503,Z3877,Z503,Z503⟩,⟨Z1380,(R (R Z5539 u32 32) u96 96),Z1380,Z1380⟩,⟨Z2209,(R Z6508 u108 108),Z2209,Z2209⟩,⟨Z2991,(R Z7273 u108 108),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3205 u128 128),(R Z7550 u108 108),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4517 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5962,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z6726,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z255,Z3451,Z7694,Z255⟩,⟨(R u29 Z1057 29),Z4819,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1867 u99 99),Z6126,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2586 49),Z6921,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3671,Z7810,(R Z377 u16 16)⟩,⟨Z1200,(R (R Z5265 u32 32) u96 96),Z1200,Z1200⟩,⟨(R u56 Z2050 56),Z6402,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7131,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4008 u32 32) u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1409,(R (R Z5606 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2248,Z6548,Z2248,Z2248⟩,⟨Z3026,Z7335,Z3026,Z3026⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u56 Z3266 56) 64),(R (R Z7598 u99 99) u108 108),Z88⟩,⟨Z927,(R (R Z4544 u32 32) u96 96),Z927,Z927⟩,⟨Z1733,(R Z6002 u108 108),Z1733,Z1733⟩,⟨(R u49 Z2492 49),Z6801,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z286,Z3495,(R Z7715 u108 108),Z286⟩,⟨Z1119,(R (R Z4858 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1940,Z6186,Z1940,Z1940⟩,⟨Z2662,Z6987,Z2662,Z2662⟩⟩,⟨⟨Z395,Z3733,Z395,Z395⟩,⟨(R u93 Z1286 93),Z5448,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6436,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R Z7206 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4152,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u84 Z1454 84),Z5695,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2303 45),(R Z6586 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3046,(R (R Z7363 u99 99) u108 108),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,Z7638,(R u65 Z128 65)⟩,⟨Z988,Z4602,Z988,Z988⟩,⟨(R Z1786 u39 39),Z6046,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),(R Z6841 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z305,Z3550,(R Z7750 u108 108),Z305⟩,⟨Z1144,Z5108,Z1144,Z1144⟩,⟨Z1967,Z6228,Z1967,Z1967⟩,⟨(R u56 Z2749 56),(R Z7019 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z466,Z3800,Z466,Z466⟩,⟨Z1347,Z5506,Z1347,Z1347⟩,⟨Z2179,Z6470,Z2179,Z2179⟩,⟨Z2969,Z7243,Z2969,Z2969⟩⟩,⟨⟨(R Z694 u16 16),Z4332,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5724 u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6632 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3065 64),Z7502,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3124 29) 45),(R Z7534 u99 99),(R u65 Z28 65)⟩,⟨(R u80 (R u76 Z808 76) 80),(R (R Z4471 u32 32) u96 96),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1552 u96 96),Z5778,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2361 109),Z6682,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3392,(R Z7667 u108 108),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1035 84),(R (R Z4757 u32 32) u96 96),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,Z6092,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z6866 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z3635,(R Z7788 u99 99),Z354⟩,⟨Z1181,Z5173,Z1181,Z1181⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6358,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2813 u39 39),Z7113,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1394,Z5553,Z1394,Z1394⟩,⟨Z2215,Z6518,Z2215,Z2215⟩,⟨Z2995,Z7285,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3209,(R Z7571 u108 108),(R u1 Z45 1)⟩,⟨Z900,(R (R Z4526 u32 32) u96 96),Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5978,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),(R Z6741 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z263,Z3456,(R Z7700 u99 99),Z263⟩,⟨(R u93 Z1082 93),Z4829,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z6959,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3679,(R Z7821 u108 108),(R u80 Z381 80)⟩,⟨(R u56 Z1211 56),Z5282,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2060 103),Z6412,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7140 u99 99),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4016,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1417,Z5622,Z1417,Z1417⟩,⟨Z2256,Z6558,Z2256,Z2256⟩,⟨Z3031,Z7343,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u56 Z3275 56) 64),(R Z7602 u99 99),(R u1 Z92 1)⟩,⟨Z954,(R (R Z4550 u32 32) u96 96),Z954,Z954⟩,⟨Z1737,Z6010,Z1737,Z1737⟩,⟨(R u49 Z2498 49),(R Z6820 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z291,Z3501,(R (R Z7734 u99 99) u108 108),Z291⟩,⟨Z1132,Z4873,Z1132,Z1132⟩,⟨Z1947,Z6194,Z1947,Z1947⟩,⟨(R u84 Z2669 84),Z6995,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z402,Z3741,Z402,Z402⟩,⟨Z1304,(R (R Z5458 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2136,Z6450,Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z7217,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4194,Z618,Z618⟩,⟨(R u29 Z1474 29),(R (R Z5708 u32 32) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),(R Z6596 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3050,(R Z7368 u99 99),Z3050,Z3050⟩⟩⟩,⟨⟨⟨Z154,Z3335,Z7644,Z154⟩,⟨(R u84 Z1019 84),Z4652,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1791 u39 39),Z6055,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),Z6845,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3572,Z7757,(R Z323 u39 39)⟩,⟨Z1148,(R (R Z5127 u32 32) u96 96),Z1148,Z1148⟩,⟨Z1972,Z6246,Z1972,Z1972⟩,⟨Z2769,Z7041,Z2769,Z2769⟩⟩,⟨⟨(R Z481 u12 12),Z3830,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1354,Z5519,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6475,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2975,(R Z7250 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z710 80),Z4364,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1497 93),(R (R Z5736 u32 32) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R Z6640 u108 108),Z2329,Z2329⟩,⟨(R u64 Z3069 64),Z7506,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36991 ok36991)
