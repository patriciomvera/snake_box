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
private def s29581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 8707908145663846449220) (lf 57349)) (node (lf 319523) (lf 138555109277712) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 137997836664840) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 828737104132898824) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 123155771580444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15771984011) (lf 1008900885134540830) (lf 15771984011) (lf 15771984011)) (node (lf 100344827885064449117683724) (lf 792718756500865044) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909361) (lf 828740401459822606) (lf 909361) (lf 909361))) (node (node (lf 11745222795) (lf 123157516673078) (lf 11745222795) (lf 11745222795)) (node (lf 3288702993) (lf 139654621134892) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 1130537658029604902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372058511608756486326) (lf 882787996242837526) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14295670933) (lf 7379409277394614468624) (lf 14295670933) (lf 14295670933)) (node (lf 16711622839) (lf 139653010604086) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 114359611883600) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 1107976775717666854) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 107212047671312) (lf 1107999865461997648) (lf 1335435)) (node (lf 99517413499013) (lf 1008900885000323100) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 1130484879725854732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 1071931485487562760) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 918821190502998046) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 1117002669354450974) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 738675561106538518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 9076861011850404134926) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244958226898321416) (lf 954875276826345539) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1482805) (lf 1117002670428192814) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1130531061630828592) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664527037) (lf 792723699068698660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282224791) (lf 1135001673761390608) (lf 12282224791) (lf 12282224791)) (node (lf 1564843) (lf 139654621364296) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 138005219033176) (lf 1826975) (lf 1826975)) (node (lf 3260711) (lf 936845484885590064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 918823943845543952) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 7527091322972686172188) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 85221547114508) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 8707655913298387664908) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 963877534184423468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 136354475524126) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065159822) (lf 747687708499165220) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136905641205941) (lf 9076626827968315326484) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14026940557) (lf 123159664312355) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 138555109523502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205854937160) (lf 1130533261190987832) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3219847) (lf 90165859631140) (lf 3219847) (lf 3219847))) (node (node (lf 253979) (lf 7379517363785671557136) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 1144031967324061780) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1130538762238869612) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 9003056039848619868208) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 774704902311346204) (lf 1543626759) (lf 1543626759)) (node (lf 15637881009) (lf 1144026466007744540) (lf 15637881009) (lf 15637881009)) (node (lf 127557309112456) (lf 792718756098211854) (lf 127557309112456) (lf 127557309112456)) (node (lf 17114718443) (lf 9076861010750892507148) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046280383705464964) (lf 819754099167117364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 7822320301741961707564) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 1130500274633703462) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204444672183) (lf 738672808166719510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29139004465171) (lf 16913465507) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 138553498959924) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1130537660042870852) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 792724799788285990) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 7896125277042280857616) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 129752774959212) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 6493992579054663139336) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 1062950674377670712) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3162479) (lf 1071971067906097222) (lf 548871)) (node (lf 1466531) (lf 7379409283991684235292) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 137997836812296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 8560172030501967134728) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989885118226436) (lf 136350381867036) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 26941055082509) (lf 1008901984646184990) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 882790749048438804) (lf 130306155323595) (lf 130306155323595)) (node (lf 893009) (lf 7674728318260832927758) (lf 893009) (lf 893009))) (node (node (lf 6420178585566483398790) (lf 139650191876150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 1008905284254859310) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206597) (lf 828759098861748272) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 1044917583901933590) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237015) (lf 1116979578670399504) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 7822338331533634011208) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 1062963871671484496) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 7231952435987167510576) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 711647910458277904) (lf 1062977062656868440) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 7379481341585722294300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 1130494775330652172) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016101) (lf 7231790286609372577804) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 123155906060318) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 7896125284738862252062) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1130500273559961622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675403390463279156) (lf 738671707447132180) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 79724190736521) (lf 123158994116684) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 1008918478394589230) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1130534360165761072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548160517701820) (lf 8781442902787499622436) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14429905047) (lf 7895990169053459496976) (lf 14429905047) (lf 14429905047)) (node (lf 1466523) (lf 1135023668020805708) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 1130534363923857512) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391789) (lf 1071953475719970864) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 123156242235408) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 1135007172124917788) (lf 11879637129) (lf 11879637129)) (node (lf 57730333810761) (lf 1130533258238197772) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590605) (lf 7674728317161321299980) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049483) (lf 136350985904172) (lf 95118293049483) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 139654621020190) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436448841) (lf 882795697320525860) (lf 5436448841) (lf 5436448841)) (node (lf 139104664330421) (lf 8560172037099036901396) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638247921714299016) (lf 138552827101251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1499191) (lf 7527172400960118521908) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 1130538758749208632) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 936838888352776228) (lf 3293443) (lf 3293443))) (node (node (lf 1269899) (lf 1008906381753237520) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 138555109834836) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 1130538762373087342) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 882806687940509752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 878297595318222876) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432230564) (lf 1117010365801742364) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772262603) (lf 137998239318030) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 675618014128947214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 963869287243235380) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 7896125292435443646508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 91269867552806) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421719) (lf 6789194535126662774806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10182836931262867980292) (lf 17047715907) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 7527172402059630149686) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 138002668585030) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 828753595599355942) (lf 3375377) (lf 3375377))) (node (node (lf 10671546511) (lf 1144026465202438160) (lf 10671546511) (lf 10671546511)) (node (lf 1441185969646010416) (lf 698140414741495816) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16443580645) (lf 6494001586253917896712) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 936856480001867844) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 130849266401350) (lf 1204357)) (node (lf 10773348927599370608674) (lf 1008893188418813980) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172896167502018) (lf 1130533257969762312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 1044909887320539144) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 139648916750364) (lf 9731907717) (lf 9731907717)) (node (lf 90671650296583557193433100) (lf 1116991674238009374) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 1130517865612050452) (lf 130306155323589) (lf 130306155323589)) (node (lf 860209) (lf 78071231725582) (lf 860209) (lf 860209))) (node (node (lf 44531361898509) (lf 963880284506996808) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 7896026214343152943150) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 1130511270421233712) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1121531563521933496) (lf 9076734915458884042774) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 30238650327047) (lf 6641602564839673528336) (lf 30238650327047) (lf 30238650327047)) (node (lf 417835) (lf 1144026468960534600) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 1098992668690514000) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 8781478938181588418608) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 783715955024183312) (lf 9076870070726705397868) (lf 2483101701)) (node (lf 11745419399) (lf 1116988375568859164) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852103) (lf 1130500272888872972) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 6493992581253686394892) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888523) (lf 138549068849182) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707655931444491223180) (lf 1144026466141962270) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845521) (lf 137998776188950) (lf 16040845521) (lf 16040845521)) (node (lf 136905641320661) (lf 7231916391796985692180) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731956873) (lf 138552155930691) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337380) (lf 1117009267498057774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122060220809366) (lf 1130538758212337712) (lf 122060220809366) (lf 122060220809366)) (node (lf 1148555360443678942) (lf 828752496087728164) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237129) (lf 7379508356586416799760) (lf 1237129) (lf 1237129)) (node (lf 9224227824150015983770) (lf 1135024767532449868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942183) (lf 1130538761970434152) (lf 942183) (lf 942183)) (node (lf 3408175) (lf 8560226095687728234544) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 136349106069520) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 1008916278163341340) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 1107970729880502284) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598604) (lf 936825694213242892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112710479126669) (lf 900827139535339566) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957943850287122137102) (lf 1008901985585709100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513254010118275088) (lf 1130517866685792292) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9298262528114529304756) (lf 1071938082557181972) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82814444134824463330082835) (lf 16644833475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 1008918478797242420) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007711) (lf 107762542116932) (lf 1007711) (lf 1007711)) (node (lf 3514795) (lf 9076734923155465437220) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 7527172381168909221904) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516143) (lf 138553499238486) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473729) (lf 936849882932101176) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 819740898585133084) (lf 11208302727) (lf 11208302727)) (node (lf 1044936280432214152) (lf 138553498763292) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772246155) (lf 1044920335231418382) (lf 15772246155) (lf 15772246155)) (node (lf 7449976937) (lf 6494001589552452780046) (lf 7449976937) (lf 7449976937))) (node (node (lf 25840603750411) (lf 136351522775092) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288719405) (lf 1144026467081486380) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 91269867700262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 792716003695263766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147925139) (lf 6715317483540607893520) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 1008918478931460150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 138004279394374) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 882796792335859750) (lf 3178773) (lf 3178773))) (node (node (lf 1302673) (lf 1144030863249014800) (lf 1302673) (lf 1302673)) (node (lf 614467) (lf 1130494775062216712) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 7674638242969750470664) (lf 15906676933) (lf 15906676933)) (node (lf 3391829) (lf 1071964470836248644) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1108016358136594502) (lf 1204359)) (node (lf 11611185285) (lf 6641602571436743295004) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1107970729612066824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 819744752982736926) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307602444) (lf 1008906382692761630) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 1062934734143586324) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 1107963581578133518) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175837705) (lf 139651399090211) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308936883) (lf 1144014372587618350) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 1130517867491098672) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089211) (lf 747687702794911780) (lf 2089211) (lf 2089211))) (node (node (lf 10256777031044682629126) (lf 7822194185559232315408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548459) (lf 136354475868232) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 129752774836312) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 7674728336952530599984) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 1008905283046899740) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964745) (lf 85221546967052) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 6789194529629104635916) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 900814494413422636) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 1144030864188538910) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 1062934734277804054) (lf 16040845455) (lf 16040845455)) (node (lf 139104933028069) (lf 9002803822876323872788) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14026940559) (lf 123159530078275) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 1144031964773924910) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951382) (lf 138001057890360) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9408965512754617893054) (lf 7674728330355460833316) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1515657) (lf 1008905282241593360) (lf 1515657) (lf 1515657)) (node (lf 499741) (lf 139653010784332) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 1062946276331159600) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 139647640952848) (lf 1006706695) (lf 1006706695)) (node (lf 12416491657) (lf 7896125283639350624284) (lf 12416491657) (lf 12416491657)) (node (lf 127557309112516) (lf 698140415144149006) (lf 127557309112516) (lf 127557309112516)) (node (lf 9298226494919463764140) (lf 1044912086343942156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 123156979802158) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015240155279) (lf 7527091331768779194412) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206729) (lf 1071946881670430756) (lf 15101206729) (lf 15101206729)) (node (lf 136905775538391) (lf 9076861015148939018260) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12013723795) (lf 17047486499) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1008922876843819060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1062957274601717828) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 9076861023945032040484) (lf 3260681) (lf 3260681))) (node (node (lf 14832607389) (lf 1117002668414926864) (lf 14832607389) (lf 14832607389)) (node (lf 4228243487) (lf 16913465568) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 666607517547266056) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 1098979471933358136) (lf 3260741) (lf 3260741)))) (node (node (node (lf 747680011046158471) (lf 918820090991370268) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11611234443) (lf 139654889439260) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 1130534357884059662) (lf 59928820162573) (lf 59928820162573)) (node (lf 909417) (lf 792711604440793102) (lf 909417) (lf 909417))) (node (node (lf 9731956875) (lf 954863187500105782) (lf 9731956875) (lf 9731956875)) (node (lf 401455) (lf 1144031964639707180) (lf 401455) (lf 401455)) (node (lf 64327403610133) (lf 1062940781927301158) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372063017957968363702) (lf 7674674279463350894614) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12147990677) (lf 1008892088101863440) (lf 12147990677) (lf 12147990677)) (node (lf 171527639580724) (lf 1117010367546572854) (lf 171527639580724) (lf 171527639580724)) (node (lf 6241755165) (lf 138004682096710) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 1044926379994955814) (lf 3277079) (lf 3277079))) (node (node (lf 15100780689) (lf 1144031962760658960) (lf 15100780689) (lf 15100780689)) (node (lf 1728707) (lf 1130504670667014152) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9076590792574226530312) (lf 15369543845) (lf 15369543845)) (node (lf 3178841) (lf 9002947964452679057476) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 9076861041537218084932) (lf 155653)) (node (lf 1351843) (lf 139654620905488) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 936833943771676680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 882780298453483528) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 123156242333724) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 1116987276191432734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 792714906532446228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449747505) (lf 7674674275065304383502) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671480967) (lf 123158390030390) (lf 10671480967) (lf 10671480967)) (node (lf 401425) (lf 7379508373079091216430) (lf 401425) (lf 401425)) (node (lf 102762974726246480931749908) (lf 1107976778201088038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775554793) (lf 8560172038198548529174) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670533) (lf 7526983229984559317008) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 138555109589046) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 138002668650576) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 936839987864404006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 734172510832263184) (lf 8707908152260916215888) (lf 1597579)) (node (lf 125906229502117) (lf 1116987276057215004) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 698140415009931276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 1107960283043397640) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 954852741804097566) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 1135017067863932958) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 747682760361295894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 6493929535256949604372) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750796) (lf 963882476215304259) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579237) (lf 1135017068937674798) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 1062946279485440048) (lf 65426915254295) (lf 65426915254295)) (node (lf 1139548161054703836) (lf 7674638258362913259556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429708439) (lf 1144008873016131600) (lf 14429708439) (lf 14429708439)) (node (lf 1564827) (lf 139654889799752) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1062977065811017832) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 96762929397808) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 918841536031588368) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 7896026204447548293148) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745221) (lf 1044920335097200652) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639757) (lf 9076590794773249785868) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017446539126980612) (lf 123156846370860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 138553498779678) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783577230) (lf 792723704772952100) (lf 130856783577230) (lf 130856783577230)) (node (lf 136905641074869) (lf 882786895523250196) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114910844559501) (lf 123159664312387) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002839869819446395028) (lf 139654621151278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 189121973370952) (lf 1071957876786708536) (lf 189121973370952) (lf 189121973370952)) (node (lf 3227907) (lf 1044925280483328036) (lf 3227907) (lf 3227907))) (node (node (lf 1286299) (lf 7527091316375616405520) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 136354475966548) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 1099009161364930670) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 9076861030542101807152) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 878296495806578716) (lf 2617368583) (lf 2617368583)) (node (lf 15637815433) (lf 1008922875233206300) (lf 15637815433) (lf 15637815433)) (node (lf 1044949476249731208) (lf 828747553117241358) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 6493920524759159963662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980976582794) (lf 918833290969448500) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7010555477762724118670) (lf 1008916279237083180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1008921229187940496) (lf 1130504672680280102) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775440087) (lf 9076536757075279380502) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 46731190509587) (lf 17047683235) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418983) (lf 139653010587700) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 1107993270875504708) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 9002803832771928522790) (lf 3293453) (lf 3293453))) (node (node (lf 10551816850382935736334) (lf 1008918476381323280) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 698134917183275016) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 7231862342004387381256) (lf 7852564517) (lf 7852564517)) (node (lf 3227975) (lf 1071957873766629432) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 1107999865461932102) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7526983236581629083676) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1044920334828765192) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 8707745983091911983112) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907719) (lf 136349911375900) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416805) (lf 1116988375703076894) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1130511268542185492) (lf 130305886871749) (lf 130305886871749)) (node (lf 892977) (lf 882783598196326414) (lf 892977) (lf 892977))) (node (node (lf 1187857) (lf 139651064447030) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1116991675311751214) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 828759096714264624) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437736) (lf 1062931982679851030) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 30238650327059) (lf 1134993977179881488) (lf 30238650327059) (lf 30238650327059)) (node (lf 2039993) (lf 1008918480139419720) (lf 2039993) (lf 2039993)) (node (lf 16980353181) (lf 1130533262801600592) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 828759093157494832) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 774708755769425936) (lf 1071984262045827160) (lf 1089541)) (node (lf 10847144907794593103878) (lf 7822203199355556839452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 792710503452598284) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 6493929530858903093260) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 123158389833758) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739076749) (lf 1008918477320847390) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1130504671606538262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675403390463148084) (lf 7674584206371291693076) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 9731956877) (lf 136353133387852) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864357) (lf 1117004869451481134) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 1098975076504469552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9335178535360133824700) (lf 9002803831672416895012) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551422750854) (lf 1008901983706660880) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 1144030867275546700) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 1099005862830047336) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 1098975073886847024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 123154966536208) (lf 11074117765) (lf 11074117765)) (node (lf 15637815463) (lf 7527172387765978988572) (lf 15637815463) (lf 15637815463)) (node (lf 48933703852041) (lf 1071941932861472780) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590573) (lf 882782498684698636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093899) (lf 138550009159724) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 139654889455646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388905489) (lf 90170355925028) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298276040563618513108) (lf 936830091722801172) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 138552827994198) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1144024268595068980) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 107762541969476) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1116992772810129424) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 139654621462612) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 1130538762775740532) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 8560172056890246201400) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 810737553593761820) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881714614408) (lf 1135024764311224348) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980235) (lf 936833944174329870) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 6493992582353198022670) (lf 16040911023) (lf 16040911023))) (node (node (lf 17043571204107) (lf 123157383241780) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959783715618958) (lf 1008918478260371500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 137999849930790) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421687) (lf 7231916392896497319958) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10182981046450943836164) (lf 17047716035) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1008916279908171830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 10402594886) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 828753596807315494) (lf 3408145) (lf 3408145))) (node (node (lf 14966579343) (lf 7896161305839299887120) (lf 14966579343) (lf 14966579343)) (node (lf 1597507) (lf 1130485978969063432) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 747672309632122888) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 107758045675588) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1062977062656868422) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1116979579475705884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1071941932593037320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1062924286098456584) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122437) (lf 139648446259228) (lf 1122437) (lf 1122437)) (node (lf 90673421238059478307651620) (lf 7379517371482252951582) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 137998642118676) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 1044913185855422478) (lf 7047094321) (lf 7047094321))) (node (node (lf 26939175854089) (lf 123158725681224) (lf 26939175854089) (lf 26939175854089)) (node (lf 3691405331) (lf 1008906383766503470) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653364884) (lf 96767425691696) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905708339384) (lf 1044917583902081046) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 47832447049751) (lf 6715389541134645952528) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1135023667752370248) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 1130538760359821392) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 9002839867066505691184) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 783705504496336912) (lf 9076897092324469669996) (lf 4630585349)) (node (lf 15503581351) (lf 7379508363183486566428) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 828747552983023628) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 738667309400621068) (lf 16040960235) (lf 16040960235))) (node (node (lf 42332338626565) (lf 783720904101576748) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707709976289488486540) (lf 1008922875367424030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966988943) (lf 137998776336406) (lf 14966988943) (lf 14966988943)) (node (lf 136905641320629) (lf 792714902975676436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97316511015049) (lf 139651668271180) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593337364) (lf 1008923975952810030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 882806692436803640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1148555360443678910) (lf 7674674287159932289060) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1515671) (lf 7527082309176361648144) (lf 1515671) (lf 1515671)) (node (lf 1548349) (lf 1144031966787190860) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 1071986464089030764) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 8707800048277673082928) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 138549405024272) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 1117002669220233244) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 1130538755796418572) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598572) (lf 8560226075896518934540) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552868493) (lf 918829986596020270) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 7527082324569524437036) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 90170356072484) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 936830092259754004) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 16913268899) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1117004869854134324) (lf 30239992635415) (lf 30239992635415)) (node (lf 680011) (lf 138001863344196) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 1044925280483475492) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 7822320286348798918672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516127) (lf 139653010866262) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 630578719320277000) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 101160975908920) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 900809546141335580) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 139653010391068) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130531059349127182) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 747675608167006222) (lf 909421) (lf 909421))) (node (node (lf 25840603750407) (lf 138550546030644) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941189365777) (lf 1008922876306948140) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 137999850078246) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 9076590800270807924758) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295408787) (lf 7379400270195359711248) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 1117004869988352054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 129752774836294) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 8560172046994641551398) (lf 3195157) (lf 3195157))) (node (node (lf 1843359) (lf 1008923973939544080) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 792718755695558664) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 792708307113869320) (lf 15906676901) (lf 15906676901)) (node (lf 3424597) (lf 936856480538820676) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1044949469739286608) (lf 1335431)) (node (lf 15369347237) (lf 6715389547731715719196) (lf 15369347237) (lf 15369347237)) (node (lf 47833655336967) (lf 1130538755527983112) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927))) (node (node (lf 1646729) (lf 900809546275553310) (lf 1646729) (lf 1646729)) (node (lf 130304007577771) (lf 1116992773749653534) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 1071941933398343700) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 936826793724870670) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 139651399090243) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 7822320302841473335342) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 96767425839152) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 7674593222366639472676) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044238822162438) (lf 7895981161854204739600) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 138553499123784) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 138004547862616) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 882802289893998640) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 900799095143424016) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 1116991674103791644) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 137998105100300) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 792710504929165324) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932933) (lf 900827139401121836) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 1117010365935960094) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783577290) (lf 1071941933532561430) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104933028053) (lf 7231952420594004721684) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731940489) (lf 123159530987604) (lf 9731940489) (lf 9731940489)) (node (lf 134702322458773) (lf 136354475655214) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 138001058037816) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 882795692824231972) (lf 3162371) (lf 3162371))) (node (node (lf 101165137297544) (lf 1116991673298485264) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094074925) (lf 138555109769292) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1108015258624950299) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 1071953475720118320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 734173611149213724) (lf 1543577607) (lf 1543577607)) (node (lf 15637880997) (lf 1008918477186629660) (lf 15637880997) (lf 15637880997)) (node (lf 114362699776136) (lf 738675560569667598) (lf 114362699776136) (lf 114362699776136)) (node (lf 1135037413527748780) (lf 1062926485121859596) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112711552966797) (lf 123158389964846) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221903) (lf 7896026213243641315372) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399313) (lf 1098968479434702884) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538359) (lf 6493992586751244533782) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14161207443) (lf 17047486627) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1008923976355463220) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 1130533261996294212) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 6789194543922755797030) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 1135017066924408848) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 17047683296) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 6124994647185017716744) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 936849883469054008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 918841536836894748) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 7379472335485979164702) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1098963530759962638) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944145) (lf 792711605648752654) (lf 7449944145) (lf 7449944145))) (node (node (lf 9731956871) (lf 963870386754863158) (lf 9731956871) (lf 9731956871)) (node (lf 3288719377) (lf 136354475638828) (lf 3288719377) (lf 3288719377)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968232630) (lf 8560117995003019984918) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14295474325) (lf 1116978479158755344) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 1144031965310795830) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 134150821412934) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 1062940778772873254) (lf 3375389) (lf 3375389))) (node (node (lf 1843345) (lf 136354475409424) (lf 1843345) (lf 1843345)) (node (lf 1613893) (lf 882790748243132424) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (node (lf 3211609) (lf 1044942872669519940) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 114355115524166) (lf 155655)) (node (lf 1368227) (lf 139654889340944) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1130517864806744072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 7674728314962298044424) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989884648439812) (lf 123155771842588) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1417261) (lf 7379481342685233922078) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1130500273425743892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893033) (lf 828740402667782158) (lf 893033) (lf 893033))) (node (node (lf 11745222791) (lf 136351656992822) (lf 11745222791) (lf 11745222791)) (node (lf 11879702701) (lf 7822230230848925761582) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 1130538757541249062) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 936831191234428950) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117110136348821) (lf 7822131135164449013776) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515701) (lf 139654621216822) (lf 1515701) (lf 1515701)) (node (lf 14832803997) (lf 1044949473161969744) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 1044926379995103270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 702640711203520528) (lf 9003074071839315427408) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1135001674566696988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 738675560435449868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257865) (lf 9076861008551869251592) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 963859941058854942) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 1144024267118673950) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 1130494776001740822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 6789077440436839301140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750792) (lf 123158993854540) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638579221) (lf 1144024268192415790) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 1130533260654116912) (lf 65426780905495) (lf 65426780905495)) (node (lf 1139548161054703804) (lf 792723700276658212) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12282159239) (lf 7379481334988652527632) (lf 12282159239) (lf 12282159239)) (node (lf 2056383) (lf 1008922878454431820) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 1130533264412213352) (lf 15101321425) (lf 15101321425)) (node (lf 3326247) (lf 1044931877553094704) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 954852740864573456) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 1008906382558543900) (lf 15637733541) (lf 15637733541)) (node (lf 48933166948361) (lf 1130531059214909452) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 7231952416195958210572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743115) (lf 123156845584428) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770711055) (lf 139653010407454) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783528078) (lf 1130500274499485732) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104664461525) (lf 7674728321559367811092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026940553) (lf 123159665205334) (lf 14026940553) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 139654889586734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 189121973354568) (lf 1130534360702631992) (lf 189121973354568) (lf 189121973354568)) (node (lf 3260675) (lf 1062939679261245476) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 7822239221555506102288) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 138553499222100) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1130537662861443182) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 882806686732550200) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 783715955829489692) (lf 4764852231) (lf 4764852231)) (node (lf 15637880969) (lf 1144030864054321180) (lf 15637880969) (lf 15637880969)) (node (lf 1663051) (lf 882790748645785614) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 666610814874189838) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980775231620) (lf 918833285130903604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 1144024268058198060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 882796796832153638) (lf 5839167571) (lf 5839167571)) (node (lf 136905775440055) (lf 6494001593950499291158) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29139004465157) (lf 17047683267) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 138555109572660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 1130538759554515012) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 9076590809066900946982) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 1117004867438215184) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 698136016694919176) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 7674584199774221926408) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 1098979471933505592) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 127550328864838) (lf 1106053)) (node (lf 29140078338053) (lf 7822131141761518780444) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 1130531058946473992) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 936823494653034504) (lf 7986798631) (lf 7986798631))) (node (node (lf 1122439) (lf 138549405122588) (lf 1122439) (lf 1122439)) (node (lf 59926672416781) (lf 7379508364282998194206) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 85222083837972) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315529777) (lf 8560172033800502018062) (lf 7315529777) (lf 7315529777))) (node (node (lf 9346855575561) (lf 918844280247222307) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318457409680) (lf 1135006073821233198) (lf 97318457409680) (lf 97318457409680)) (node (lf 134704470204565) (lf 1130504673351368752) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521933496) (lf 1071939182068809750) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 47830836371475) (lf 1144001176434622480) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 1117004871196311624) (lf 499755) (lf 499755)) (node (lf 9298167940976408625308) (lf 1071971070926241872) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3473695) (lf 7674674293757002055728) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 774698305241579536) (lf 1108015258624950360) (lf 872488965)) (node (lf 10847144912192639614982) (lf 7895990175650529263644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 792718755963994124) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 6789077436038792790028) (lf 16712016073) (lf 16712016073))) (node (node (lf 24740152582155) (lf 136350381883422) (lf 24740152582155) (lf 24740152582155)) (node (lf 6936768500368374268044) (lf 1117004868377739294) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730827) (lf 1130511268676403222) (lf 16040730827) (lf 16040730827)) (node (lf 1675403389523623988) (lf 747678906701889556) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 97316511015053) (lf 136353132675139) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864341) (lf 1135019267960963118) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 1130537658700693552) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310388927) (lf 9076590807967389319204) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1237141) (lf 1116988374763552784) (lf 1237141) (lf 1237141)) (node (lf 1400987) (lf 1008923977966075980) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 1130537662458789992) (lf 942181) (lf 942181)) (node (lf 3506477) (lf 1107982273275805744) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 123158389719056) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 7822320292945868685340) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 1098963530625744908) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307497500845) (lf 76971720097804) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743109) (lf 810743601377476654) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957880799342247591950) (lf 7822203208151649861676) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436448785) (lf 137999715713060) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618513076) (lf 81369766608916) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675923) (lf 16644833443) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 7822338320538517733428) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 138001863196740) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 8707800041680603316260) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 1135007171319611408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 139654889898068) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 6493884492663606050824) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 9002893914660080746552) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 810733699330375708) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279761125512) (lf 1144031963565965340) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1925323) (lf 85221681332238) (lf 1925323) (lf 1925323)) (node (lf 17114718383) (lf 738668408912248846) (lf 17114718383) (lf 17114718383))) (node (node (lf 17043571204103) (lf 123157382455348) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959233624260750) (lf 1117004869317263404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 936839992360697894) (lf 16309215443) (lf 16309215443)) (node (lf 135805995245751) (lf 792716002487304214) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645083369476) (lf 6346382602065745772560) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 1144024268729286710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 16845045830) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 882796791127900198) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140077751713934) (lf 1117009265484791824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 738675560167014408) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 7231916385199915925512) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 1044942872669372484) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 1071984262045827142) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1134993977985187868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 1130534357481406472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 1098953083654291464) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187977) (lf 774708756708950046) (lf 1187977) (lf 1187977)) (node (lf 90673421184014633310388236) (lf 7822239229252087496734) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 1044920335634071572) (lf 130306960662733) (lf 130306960662733)) (node (lf 663601) (lf 1062927584633339918) (lf 663601) (lf 663601))) (node (node (lf 44531361898505) (lf 138551887462467) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 1116992774823395374) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 138000521019440) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905574121656) (lf 9076861016248450646038) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 47832446984199) (lf 7379472327789397770256) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564861) (lf 1008923977697640520) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 127553751547992) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 9076626843361478115376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 7527082315773431414812) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453641) (lf 882790748511567884) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 7674584201973245181964) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 878297596391964716) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 1117009266424315934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 1044920335768289302) (lf 16040730767) (lf 16040730767)) (node (lf 139104664576213) (lf 7674638249566820237332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697059465) (lf 139651667558467) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 1117010367009701934) (lf 134702322573461) (lf 134702322573461)) (node (lf 135254360342678) (lf 1130511270958104632) (lf 135254360342678) (lf 135254360342678)) (node (lf 1148555360443547838) (lf 828752497295687716) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220745) (lf 7822230214356251344912) (lf 1220745) (lf 1220745)) (node (lf 499765) (lf 136354475901004) (lf 499765) (lf 499765)) (node (lf 843811) (lf 1130534364192292972) (lf 843811) (lf 843811)) (node (lf 3391797) (lf 9002947953457562779696) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 138548129325072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 1135017067729715228) (lf 11879620745) (lf 11879620745)) (node (lf 128106595131529) (lf 698139315632504846) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 8707800028486463782924) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049477) (lf 918841538044854318) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 1008905284120641580) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 1044925283906158628) (lf 15101206733) (lf 15101206733)) (node (lf 1684411689229664342) (lf 9002947938064399990804) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 12013707411) (lf 16913268803) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 1135019268363616308) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 1044942876092203076) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 1071946878650351652) (lf 3211529) (lf 3211529))) (node (node (lf 10537312397) (lf 7896107262643771342864) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 139654621478998) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 630578720528236552) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 1044936275599605816) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 900827138327379996) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 138555109376028) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1062934733740933134) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976913) (lf 6789194530728616263694) (lf 7449976913) (lf 7449976913))) (node (node (lf 9961376916589078724614) (lf 139650057658420) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3288719405) (lf 1008923975818592300) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610181) (lf 1044926383417786406) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 7231952421693516349462) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626131) (lf 7526974222785304559632) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 1135019268497834038) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 138004547862598) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 936839987327451174) (lf 3277077) (lf 3277077))) (node (node (lf 1286289) (lf 1117010364996435984) (lf 1286289) (lf 1286289)) (node (lf 1614019) (lf 1130500272620437512) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8707655911099364409352) (lf 16443547845) (lf 16443547845)) (node (lf 3539285) (lf 8560226106682844512324) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1062963868517204048) (lf 1597575)) (node (lf 12148056197) (lf 7379472334386467536924) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504451858498) (lf 698136016963354636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1108016365787996326) (lf 1044909887320686600) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1138699) (lf 900827138461597726) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 7822320294045380313118) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 1130534358286712852) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 1044913185855569934) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 139651400097864) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 7896107279136445759534) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 138000521166896) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056427) (lf 6789194542823244169252) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 1008900884195016720) (lf 12282159251) (lf 12282159251)) (node (lf 2056381) (lf 139653010751560) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 130852286480472) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 8560172052492199690288) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 900809545336029200) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1135006072613273628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 936833944040112140) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 7674638245168773726220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 918828892922937388) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 1135024764445442078) (lf 61026184060967) (lf 61026184060967)) (node (lf 122059750981774) (lf 1130534358420930582) (lf 122059750981774) (lf 122059750981774)) (node (lf 139104933028021) (lf 828743699994705940) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697043081) (lf 136353670258772) (lf 114908697043081) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 138553498910766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549287205854937160) (lf 1130531062167699512) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3187075) (lf 8560172045895129923620) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1135006071807967248) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 139654621397068) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 1108015261108060268) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 1098975073886994480) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 711654507528044572) (lf 2617319431) (lf 2617319431)) (node (lf 15637717129) (lf 1117004868243521564) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249731208) (lf 747682759824424974) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 1071933684510818316) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 136351120121902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 1008906383632285740) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206673) (lf 1107975678689460260) (lf 15101206673) (lf 15101206673)) (node (lf 140204444672231) (lf 738672806958759958) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7748434236364146507923) (lf 17047486531) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1144031965176578100) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 1071964473856475204) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 7231916401692590342182) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1144024266179149840) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 17047716064) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 675614715594063880) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 8707800052675719594040) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133315338247) (lf 954852741669879836) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745452171) (lf 7527046288075924013086) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 738675560972320788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944113) (lf 9076590795872761413646) (lf 7449944113) (lf 7449944113))) (node (node (lf 11745239183) (lf 963877534855512118) (lf 11745239183) (lf 11745239183)) (node (lf 3288702993) (lf 138553498894380) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 1071947981182058534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9150697582724241866934) (lf 882787995034877974) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147925125) (lf 1134992877668237328) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 136354475720758) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 138005084799046) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 1071947978161831974) (lf 3391773) (lf 3391773))) (node (node (lf 123155906789520) (lf 138553498664976) (lf 123155906789520) (lf 123155906789520)) (node (lf 46734412161093) (lf 1130511267736879112) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 828737102924939272) (lf 7449944167) (lf 7449944167)) (node (lf 3277145) (lf 1062957271447437380) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286727) (lf 3342697) (lf 1044949469739221062) (lf 286727)) (node (lf 1400995) (lf 6346391615862070296604) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 85221278679048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 882780299661443080) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188989885118226438) (lf 123158389817372) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 59926403964965) (lf 7895990176750040891422) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 1130504671472320532) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726385) (lf 882783596988366862) (lf 7315726385) (lf 7315726385))) (node (node (lf 11745353871) (lf 138550680248374) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 7896017207143898185774) (lf 97318524526737) (lf 97318524526737)) (node (lf 117112149942421) (lf 828759092217905179) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 82469278236694) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7822230220957683957892) (lf 1008893187613507600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 139654889652278) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 1130531063778312272) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 9076861025044543668262) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 734173610343907344) (lf 9076861048134287851600) (lf 1597587)) (node (lf 1368103) (lf 1144008873821437980) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 747682759690207244) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 6493920523659648335884) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 123156242350110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 7822338308443889827870) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 792718756635082774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 6493992585651732906004) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605734408) (lf 123158993141827) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 29140480991253) (lf 7896125293534955274286) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 1071953478740197424) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1139548161054572732) (lf 8560081973902582349860) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429642887) (lf 7822203192758487072784) (lf 14429642887) (lf 14429642887)) (node (lf 1466539) (lf 1117009269511323724) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 1071984265065775208) (lf 15101305041) (lf 15101305041)) (node (lf 3375405) (lf 1062946276331012144) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 963877532305375248) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 1116992773615435804) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1062934733606715404) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 882782497476739084) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787531) (lf 123158389948460) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 138555109392414) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 828752501791981604) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 882786896731209748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14027202705) (lf 138552827732054) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 1008906384169156660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 1130537659237564472) (lf 778333) (lf 778333)) (node (lf 3285391) (lf 1071946878650204196) (lf 3285391) (lf 3285391))) (node (node (lf 1269907) (lf 7896026197850478526480) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 139653010849876) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 1108016360619688046) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 7674728341350577111096) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 783712101566103580) (lf 2617434119) (lf 2617434119)) (node (lf 828759099600830600) (lf 1008923974744850460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679563) (lf 85221681184782) (lf 1679563) (lf 1679563)) (node (lf 17114718439) (lf 6493929531958414721038) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046286980976582788) (lf 954862087988478004) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781442908838841073806) (lf 7822338316140471222316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 1130511269750145062) (lf 14430150867) (lf 14430150867)) (node (lf 136905775308983) (lf 747680006213517334) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801187861) (lf 17047716003) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 139654621200436) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 114359611818054) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 7231952430489609371686) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399822) (lf 1135019265947697168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 466993) (lf 698139315229851656) (lf 466993) (lf 466993)) (node (lf 15906709733) (lf 738665111585325064) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 9076861034940148318264) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 129749620555846) (lf 1138821)) (node (lf 10773132750418740527108) (lf 7895918118056491204636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 1062934733338279944) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 74772696842248) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 138548934631452) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 7822230222052832739358) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 137998641971220) (lf 121510062301381) (lf 121510062301381)) (node (lf 860241) (lf 936826793187917838) (lf 860241) (lf 860241))) (node (node (lf 26939175854093) (lf 918844288233209928) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 7379517380278345973806) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 882802294390292528) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708437688) (lf 936831191771381782) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47832446984211) (lf 6420241635954756255760) (lf 47832446984211) (lf 47832446984211)) (node (lf 516139) (lf 1135019269705793608) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 1130534362313244752) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 828759094365454384) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 878296495001272336) (lf 9076861061328427384936) (lf 1409359877)) (node (lf 12282355879) (lf 1008901984511967260) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 792710508485935116) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 675616915825278988) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42332338626571) (lf 138549405138974) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707709976289488486564) (lf 1135019266887221278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415695) (lf 85222218055702) (lf 14027415695) (lf 14027415695)) (node (lf 139104933028083) (lf 6789194534027151147028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697059469) (lf 138552156643404) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 1008922876441165870) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254830145746) (lf 1107982275759226928) (lf 135254830145746) (lf 135254830145746)) (node (lf 140203773386943) (lf 7231952429390097743908) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659209) (lf 1135002773273034768) (lf 10134659209) (lf 10134659209)) (node (lf 2056363) (lf 1117010369022967884) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 1108013062084804712) (lf 827459) (lf 827459)) (node (lf 3359023) (lf 936845485422542896) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 136350381768720) (lf 11074183301) (lf 11074183301)) (node (lf 15637880999) (lf 7896107269240841109532) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745161) (lf 1130537656284774412) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127393965) (lf 1062926485121712140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112709673787525) (lf 819750800632234030) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 7895990184446622285868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416017) (lf 936838892849070116) (lf 5436416017) (lf 5436416017)) (node (lf 9150688575524852891828) (lf 1044916484390305812) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5570207763) (lf 16644833347) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 7896125296833490157620) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 936856485035114564) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 9002947946860493013028) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606868) (lf 1144014370574352400) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516151) (lf 136354475982934) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 9076680890955053170744) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 1044936280432230536) (lf 136354475507740) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663115) (lf 137998239465486) (lf 1663115) (lf 1663115)) (node (lf 1144045712696983726) (lf 7674584203072756809742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603766799) (lf 123158390014004) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 1135019267826745388) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1130517866820010022) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 7674638250666331865110) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312403) (lf 6641530507245635469328) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 7896125297933001785398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 127553751547974) (lf 1663131) (lf 1663131)) (node (lf 3424531) (lf 7674728331454972461094) (lf 3424531) (lf 3424531))) (node (node (lf 1302685) (lf 1135023663994273808) (lf 1302685) (lf 1302685)) (node (lf 581699) (lf 747682759421771784) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 792708305905909768) (lf 16443613413) (lf 16443613413)) (node (lf 3244369) (lf 1062957271447289924) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1108015258624950342) (lf 1138823)) (node (lf 12148121765) (lf 6420241642551826022428) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 1098963530357309448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 936823495189987336) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490069641) (lf 810737553727979550) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307651596) (lf 7896026205547059920926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1130531059751780372) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577299093589848621104) (lf 1071934784022298638) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 44533509398543) (lf 138551888470088) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148170899) (lf 1135007173332877358) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 936845489918836784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072827) (lf 6494001601647080685604) (lf 2072827) (lf 2072827))) (node (node (lf 10256632915856606773254) (lf 7527046280379342618640) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548467) (lf 1144031966518755400) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 138004279394392) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 882802288686039088) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 810737552788455440) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 7896017197248293535772) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 1130511268005314572) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 6494001588452941152268) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 810742501865848876) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 1135023664933797918) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040681615) (lf 1130531059885998102) (lf 16040681615) (lf 16040681615)) (node (lf 139104664576181) (lf 792714904183635988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11879456911) (lf 123159530725460) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 1135024765519183918) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254830145686) (lf 101165472202808) (lf 135254830145686) (lf 135254830145686)) (node (lf 1148555359906676926) (lf 882795691616272420) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1515669) (lf 7896017190651223769104) (lf 1515669) (lf 1515669)) (node (lf 499757) (lf 138553499156556) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 1099008061853302892) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 1044931877553242160) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 139648916652048) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 1144024266984456220) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035209) (lf 1130484879860072462) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930401964) (lf 9002947933666353479692) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112710479093893) (lf 123156980588590) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221927) (lf 7379517379178834346028) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 1062939682415673380) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672243) (lf 1044916484390453268) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14161191059) (lf 16913268931) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1144026467618357300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 1130531062973005892) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 1107975676206186532) (lf 3227913) (lf 3227913))) (node (node (lf 14832345237) (lf 1008916277358034960) (lf 14832345237) (lf 14832345237)) (node (lf 4228309023) (lf 139654889914454) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 6493893499862860808200) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 1071957873766481976) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 918823944650850332) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 139654621003804) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1071941932995690510) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976881) (lf 7231916388498450808846) (lf 7449976881) (lf 7449976881))) (node (node (lf 9961448974183116652550) (lf 918834384642531382) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719377) (lf 1117010366875484204) (lf 3288719377) (lf 3288719377)) (node (lf 48933972254741) (lf 1130531060959739942) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372063017957968363734) (lf 828744799506333718) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10537312389) (lf 7895909104260166680592) (lf 10537312389) (lf 10537312389)) (node (lf 3825655861) (lf 1008923976489680950) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 130852286480454) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 91265371258918) (lf 3162391) (lf 3162391))) (node (node (lf 1843357) (lf 1135024763505917968) (lf 1843357) (lf 1843357)) (node (lf 1663171) (lf 828747552714588168) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8781442887394336833544) (lf 16443547813) (lf 16443547813)) (node (lf 3424599) (lf 8707800059272789360708) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1071971067906162768) (lf 1204363)) (node (lf 15369412773) (lf 7895981168451274506268) (lf 15369412773) (lf 15369412773)) (node (lf 12027664485213765386246) (lf 698139315498287116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 1062924286098604040) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 918823944785068062) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 7896107270340352737310) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1130538756333289492) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 1071934784022446094) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 954875282128011340) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929043885775664726162) (lf 1008916279371300910) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 1044931880975925296) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664527069) (lf 7231916400593078714404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 1116987275251908624) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 138555109736520) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 138004682096728) (lf 2089183) (lf 2089183)) (node (lf 3227943) (lf 9002893910262034235440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 900827137522073616) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 7379517370382741323804) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 1130517865075179532) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 792710506137124876) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 918841537910636588) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026184060943) (lf 1144031963700183070) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855844003982) (lf 1130538756467507222) (lf 130855844003982) (lf 130855844003982)) (node (lf 136905641205973) (lf 7674674278363839266836) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11879456909) (lf 139652205142100) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 139653010538542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 189121973370964) (lf 1062950677531951160) (lf 189121973370964) (lf 189121973370964)) (node (lf 3195139) (lf 936838887815823396) (lf 3195139) (lf 3195139))) (node (node (lf 237595) (lf 1144013271062708240) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 139654889832524) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1108015258960576620) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 1107982273275953200) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764803079) (lf 774708756574732316) (lf 4764803079) (lf 4764803079)) (node (lf 12416589961) (lf 1135019266753003548) (lf 12416589961) (lf 12416589961)) (node (lf 127556839309448) (lf 1130494775464869902) (lf 127556839309448) (lf 127556839309448)) (node (lf 1648378493627318318) (lf 1107962482066653196) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7526974222789667537028) (lf 138550142591022) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 7527172396562072010796) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724066449) (lf 792724804284579878) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204444672215) (lf 7674584207470803320854) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1220629) (lf 17047486659) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 136354475704372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1098986071620747332) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 792724798580326438) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 7822338300747308433424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 17047716088) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 675614716802023432) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 1044936275599753272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188959098322862084) (lf 963859940924637212) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772016811) (lf 7895981169550786134046) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 1130494775867523092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909393) (lf 7231952417295469838350) (lf 909393) (lf 909393))) (node (node (lf 10671480971) (lf 123157517459510) (lf 10671480971) (lf 10671480971)) (node (lf 401453) (lf 139653010522156) (lf 401453) (lf 401453)) (node (lf 102762089264516544363790356) (lf 1130534359494672422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372063017957162926262) (lf 7674728322658879438870) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295408773) (lf 1144000076922978320) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 138553498976310) (lf 1515703) (lf 1515703)) (node (lf 16980386013) (lf 138005219033158) (lf 16980386013) (lf 16980386013)) (node (lf 3440925) (lf 1098969576328708134) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 139653010292752) (lf 303139) (lf 303139)) (node (lf 42336097181701) (lf 85221278531592) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986815079) (lf 7674674271766769500168) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 1071964470836396100) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p29581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c02e805f00b2015c00380010f3218147828e691dfa3bb477382d5040a08f42db85bf0bf6185411f8f091dba176c31088030e821e441098285051e42ec78546058692046408d807d00ba017c02c80570c0a3a3c7d08f7505aa081411e86190c2a08fc12381ad2012401c79f8fd1216e3b2a302c7990692042c02e805f00b2015c7408f6d19d239cc67583f503d2181408484af096606b40d9800f003e3ab40d586318c6211442f58ea9217918c628d805d00be3ddc02c8e73096612bc6758ce900f618c42b884e7215a197e1fa90b48c63017402f8f691ef2016473984b51efa0fd431890ab0ce23dea318c07d00ba017c279850920ee0cb47bf46058232017402f8e811ebe016473982d305b207a46758ce90692042c02b84af096642cc02e805f00b23a0473987991eda04647af8101096612bc16d8f7d05720fd46758ce900fa042c02b8007000206b40d9819f1d5a3da485f8f190652423c7bc84510bd63aa42b8852d09ce3e04208860509223dec318828f0bbe084c3c7873d1012197a85fc3f50406014c01450bd882e3a5627385709d031e641a4811900fa042c02f805900ae001c00082051d0208f42db85bf0bf618547f88e871cf23a4c11f8e6d0bb6188440187410f22084c142828f1d2a42ee24886549fe3081402b823d0c2a186430d81e9021212cc0d681b3001e007c0d5852f09ce42e47f88f971fda3b0c7e2823f216e3cda85cc5c30b6e42d620c84d3082d3a0608c805f00b242d473c82d71d2e017c02c8e65835a06cc7328e8100fa017c02c824b047e3a4c73690b78652423a85ac05f02320b5468a8d130f323e5c17082df05ba07a41a4807d0216015c25784b30202123c859c1ab216305640ad81d9876215c40ec85a703f942be0b687730f7d123e7d181b31f1606b475983f51f523454689820500ae146c0cf802900a63c84194908f1f4a11442f58615091e15c427684e70ba21044248863c891f17ac22883f5091e10442799076a11f001c00085fd0bb6423a856c5f904d942ae2f8849b0831429e2c08570a0ef001400090768ee7206c3b950a598f231dc2b850a38bb60ca4847c621042a41d684688029d53169c24784e28fb717e4029841482d31dcc0b447d98ffe1f6a3ccc7d90692046c02d805f0f323c1408c811b00fa017402f8057035a3e847ba9005040a08f430c8615047e402475490068f331f641a4811900fa016c02e805f00ae28747768ee7040a08f430c8615047e3c3478487991db9287608c807d0216017402f8057035a06cc50e907503d2042400f8021096a06ac28d90831eee3ab483ec4f7000a000483e508380ae0014000823d0c2a08fc841900d1faa3b3c7a184f7065241de0b690770a81420e00380010bb2420c7a390111da23f5c19484f70a8208543fd908d90361e42841cea90f323d02754d0a70f3213dc754507580fa017402f805900ae39cc7488e65040a08f427b86190c2a3a5c8538e92943b017402f805900ae39e47af8eb31f4612d4102823d09ee3ea430a90a71f491f6602d805d00be0164847877521491e662fe85d9000e000483a86210172201c109874b8e961e623bad08f0236017402f81ad0eea1f647ba4775835a423c03e810b00ba017c02c87750fb239cc7568f7709ee28740f4908c943b01f40fb9083016e02e450e508d8012001400081fd09c6072c239908c8fb301f402f805905ae0b5474b8e651d2213dc853824b1d25029e0e480a68eeb06b484783fb00ba017c02c807b0eea041c851845e8eeb13641fd807d0216017402f807b0012001400081fd0396117c1258ead1eee13dc0b587750e8e1f6420385e5213d42a627b90a6a11f046402d805f1dda046408d908f00be3e82847c1b3035a046403e805d00be01640048005000239e47af8f8b1d663e8c25a84f71f52429c7d282451e421794194908f080d429e00480010bb217f43109073080d41f62a0907d0ff6206c05b877302d5429673482d51dcd428e1258e72a143202c3fe4a1d860a287284fc2571e31427610c8028a11b05ac8468402a1371c6439b50998e3208f430c861b0e71425e102823c82e705cc0bf8028a12b160428850938e32167c3368736a1231f5c40d87be8ec3204c3b050758bfa41d2847c16d211b1f64845c80b0ee9422634d86caa0ef41dc3b950878afe0f14842c7170e51420e00480010a8a41e420147f790361f5a3d4c81d0f511d363a687f6a1031f6c3ff8796a0ff161c254507d80120004201907b8a8241e63eb907790361fea3dbc7b7102e1dfa399c7190e6541d600480010bb2101431090738fae206c401507186060be44d2506f8d3a13c2836c27705c941ae309862e901b185c37c474f8e9e2032834c3a705d9419e10382090761419613b82b2a0c703a4176446b88d615c2830c7170792193c395504b879e412a82fc74f0eda048a82ec7cd0efb20743be505b842e0f0415650598f9a1ed640e87b4a0af0fdc1fc8570a0ab20fc41e8028a0a70c54828c27707820ec2827c2ff06062652826c3c1042e0ad2825c31106b141262fa8416a08f1e3c822c8190f351ece40787b28f5f207c3d7504382a600a2820c4e70a2540fe3e58787903e1e1a3c1c3c1055d1d463a88782a07b06fc05a81d12077048c81cc77d103a1daa81bd03715da02dc4cf5037816a02f44f2446988d2128281ac46d0975) (ReplayFast.packedGroup 6 0x3d342ec82a71e72127c07050e78baa1882872c62121c71084870c73f1001434601790d0a1bf0af411550dd8b8e1b2a86dc3ed0bc213d420350d988c2434e12590d2a1af1d7486ac7c90fd21082869c3e71e4543460d68eaaa19f0fbc20f50cd9e46042c0898e6f1e8e0b8424684bb0b2a07f229bc3ef0fca107a29ac5350abe14da865c4e70a65432634d85f50ba1431e0da8eaaa18b13dc203504987ea4122861c05b0336000c04250c183aa3d1a855c355215542f6018802d1c6906661f7842303320d1c3f250bb8c16149421150b7a0fa017c85ac805216702141b9c7ff0eb50dc61b8839f06e518160ff8604a157080485550b18f3e1d9e4098766a15f080411590ad9cda0212855c60300ce08b2854c69b0e0a1bf2851c201029a0d34116909f83361e841a3c80b0ef10d0e1a383970685424e2cc852ea1230f8c849508f88a217ac31750838ab615541ef873480131b84004465b88ce12f232bc65b0b72195a39bc39d072a1cda3d5c80f0f5541f63008620a0ef17e411245078a0e15c2837c0a101b9061634d86cc82eb0fd42fc822502ea061401480cb083140661ed836aa01316dc2dc866e9fe31f244034fd790321f7c210421383fe00dc14782129f5302840844f7f8142038237fc69b0d9d1bee37d85c10dfd3dd6102823d8c3608f27b4c3f50af615f420c47bb902e1eea7afc6f90dee0da42984f478142037a78cc1c90386037a786c4e90d493c2e103827900513b762108809010d3b4602f8ad69d970d3c1164ead80361742754c60f08430fbc2104e9987de01ac2114e978f2a204640588109d1f0c541d84e8187360eb41564e73840a18642e84e6da08a1d4a734c0830f231e44732c81b0ea938a6822880095af0fbc2108a1d810620263ef88190ea51fce40b87f28eeb0fb42024741806e00fc714441d87de107239fc8190fbd1ca62ae856f09451ad60ff82128c631c6c318465f87da176421f84048c631a742b846058652176c01d82148b3b176422186208a930804033834d045614a61bc879b10321ef2284c6c90e4d068e0d1859d03d9039e2d183e50e6d038e071800f01cd12be38c859b0de61cd2247c7190dae1cd2242c6c50d6a1742240c4810a9212121b2c7170b061aec39543618a520d6e3a6878a85bf161c39442d988da1c742cf86610e6e0e8431e42d38e2e1c9c394869b0bde17420ecc75502d3002c3a0873e82b31c6436b87350abe1a92052c3e30e7101f62f58410800f176c10940058236016c02f8059000a3c147348007096a3c32003c00500b6017c02e8ee702323bb41258f090bfa001a004c3df0e65001e002805b00be017477381191dda016473482d504963c2403e810b000e000411f81591db9001608c811b00fa017402f805900ae001c00080051d1e3e847ba82d5040a092c80380092012186411e835b06d208fc7e8900b1e7e17fc2ed862110061d043c88215065206b476540098496401c0d681b31d963f4485b823f1e7d001602e805f00b202947398005096a3df2002c05d00be029408c8f5f0c0a01f408580050012017402f80591ce607a402b8109035a3ab47bb800f00ba017c0ec8169213d07661ba805d00be016473984b3095e33ac674807b1ef209b48548f6d0bf2197c2798809065a3dfc28285090ae1001602e805f014a0014004c1b31ed1001602e805f00b20294739810b00fa181408c8f5f000a040425984af035a06a40ce8ead1eee07647bc909f00be01746758ce9065200244048f6d09e613e41fa84511efe3aa478541d980fa017402f8057215242dc7b690bf1e3105a6011800f00ba017c00483291fe23db2002c05d00be02940d98f69000a015c02c805f00ba042c05281b31ce607a46758ce9021212bc259800f003e008c0d68a1d03563ab43188f6c800b017c052805d00ae016408581191ebe06b47568e73020212cc257837505a60b640f48ceb19d2181403e807b000a000418287751eda42c485f8f1904da0ca4228837915ae1efc05a874102d1029608c805f00b2015c10280a51cf20b7c74b82d70c32092c11e8e9306d23a642ff81d885bf046402f8059014a399473c41d980be016408c8e7904963a4c03e810b000e000411f8e6d02b3176c31088030e821e443cc8212814b181403e810b00be015c0f4848f014a0b5408484b50966003c00f81ad036606ac1b4836506c21ce40038001049608fc0ac9019202a3d1c7688e811fad05663898679201a3f547678f43065200244048b671fda13cc1a185f50cbd029602f81191f4606cc0d68eb31a2a344c2478057021607a4052860500fa12d425784b31f5205641b28361045e0424007802303b2017c7c582df048a3c8400483291f2e3fc640484510bd613cc20b42df80be3e2c03d8fa504e242a47cb85f90cbe13cc2828809065a3eaa0acc4b3095e34546898057021607a405281ab003e05640ad810905be0762247c11900fa017c247810b05aa12d428d8205035a06cc0d490831fe1029605282dd0211123e28d811900fa042c02f81ad03523acc7d1907d1f2e3fc417082dd095e12cc080848e9f030c741d84f7b8b02129a785d06f0ae13a062ff90a28ffb42343df47478e8e1ff42a04809800a000485783788f330a1418640098bca002400084f70652101c84883788e7b40dc52e80b914451ce638c87388c0b0d2408c811b00fa)) (q (ReplayFast.packedGroup 6 0x12be1ef84ae81cf1c6407347db87ea1f6a76fc58720c137962498414902b0e9c1d0836c856f139c29741eb902a06c40f5422d8c0608046f2822c83d73b7c0f580691e7d0ac61588399056d04ce09981089e9b027c07b450b807a142a7a4c01f01b93ce631986508dab17c436a4f3387b6414a3d2c7c90f4907ae40a81b503d53aae23384a68fbf18cc81a44178c0243520f5cf3f03d63d2421b8eab0c020fbc40a8f331dbe148421187df10321fe42a084f309f213dc7a78f390bea0fd4023809b082d3cce0d888149e4718cc2e84f1b811237967148620902b37940f590fb00051fc640e87f08eb704dc084450b87da1764862424780660212001cf491bca07ac001851b0c3e3cfc23083ef0c02017c211850b0fce1f7c79c87ff103220143a9862121ce02142e98f4d0daa42f2001c00303663b7c00182471e3637947a4805b0eb644aa403d05d07d11d6e0f586030eba1d6c3e487ff100e1e8c31090ab0bae3d4440a8f4e848f000c8a182471e4520560f588151e36180c3ae87c90fd23cfc737c3ef2279205630d835d2151142e01990b50b39056e318857102b613c2283c50b0a0d000e6f28f331e7e017c0018edf22924342001cde51e7e017c0f5861f08c23d248a18f2319a2148478d8003163a0b54882440787da101a3ebc2010459101610086031029000e15c81eb0c020fbc6f2805f08461f7c40c87530fc2206c3eb8001010a042c0158003217a066420281e101de39ba882c2d7097d43e610090f1058e441286bc60121ad43a60868082847b01dc10283690479101608591431e4637940f5801721d2101487c51498eba1f243f481eb228f18042105145805e02128a1c69103d545060808028a1a34344042513f8af616a289ec5210845437e10090dea277180c88451398232020a89bc5d720f944d630090e2a0e741cc83e4ff19fe21d72866c66d0149431e73280848f371e6c40c875300fd428e089807ea13f019c8514f4b8b02144a261c4670ae112fe25f856109851de61a78529011107ae79f81eb1e961de47a4843904ca37923b2c8190ec91f061aa8525213e443a3bccf3f03d63d2479987791e3610e46f290cd0c1e01ac29090a3218d1de67a481eb1e9610e41288de4883f207c3e0839283d707ac7a5841f03721de2899c14d226313dc01e816c8ef33d2c3bc81eaa213080488451278b2a16a2890c69b0ded1de620f81b30ef23c6c20f80571dbe379479f860f07de3d2429084230fbe20643a9912a8ef3093c20fcf3f083e01c478d860f1e6601bc76f834d07de015c3bc4cd18a42334288ac5e7010d107e6f28f3f00ae107c03b8f1b035a3aac877c02f224533461f790ee883f3cfc76f8de51e660fbc02b8f490a42107c6688f1b21df183c877880a99a301d4668441f8a420fbc02b8001083e1d72405c34d221d146637383708a2b14542ab85188d3301ac34c47799e92148421187e510161de40cd814d218d4306373853483d73d2c0f58de503724302880c613215143d61fa8416a1df127421147e381ee1d9c3f150d98ace158429750c1a1823cfa869c7d7103601ac88a4e6f9f5239ba860c251218243360d88edea1833c6c307806b1e660fbc1a690c1221d1dde40c877683d73d2c0f590d2902b0d3411646d587ea01348934699a1fe1274044453788ce13020f5c1eb219a436429b8f330e0e1c247a48f511e9e1a6479f90ff0a3e182c3f387ff102a1b5286cc05d04963c6a044c201011114de79f853721991fee3eb84f710361fec2a250cd83d60e2c79183e71e6543063d287c90fd2108c2908f489c6b146c37d41eb83d63cfa668ce6f02264482246c5c30b8a00a20f5c05f21b23d440f58f1b199e3b7c868848c999f0fbc1aa90bb221e127687787e6891b43647a8805f21ea44020f5d0d91ea2092c102805f021633446678f23022604647378e35014244043ef88190ea644bc0158033005e3ce475583f521820754014849d091a055c2b881eb219a3ea2897c05f0109440630584208a6f092c78d805d220244b400190d10a6e3d22896c05d0109449e24f8414a1b33cfc86c8f1b00ba3d24880805d224e3ccc895c1b7010a00bc755512780ba449a894c5990ae114de29b8edea24f0214001853721a23b7a29bc05d069a14840cd8779101614da892c05d224743d475450d9a1b23cfa878c60708414306024810b0226430473750d99e92017c309807b21b23ce422d80330c5e02142f487551e9e206c3eb90daa1b3093c79986130bd6436220fd0f1083d435686a87a4a243092c791511f8dae174288ec05f21fd0d9e34f83b086c70d8c1b383b0a23716ac76851198eaa020288ac7e11d513b2e100805d0113183476540878c661952000c08700020222885c3ed0066101a869d0d322163c6a869cf4b21a6445286cd0d90c5d445e3078ed0a1bb43743285115849e3cca889c77d0f11399673287d683b7076c0c351118066436a887c2010c1e08b2886c60b1da1442e8818f3ea2130aec115510787de0804307822d08460d2428d86fca20b1f9c877822aa207017c04391018eba1f243f48ea8a1ff0fbc305851f084543f602881baa1f7113c7a450f98d0a3d3287bd0d7010943d63ef88190ea60212879c7f70fc143c63e487e8a1df1ffc3d150ed8ac21282875c5c70cdd101615380e108e6127c79c8033080943a600680170baa) (ReplayFast.packedGroup 6 0x42028c6c24b1f0e052c712805d04ae3d64018901722ea448a8c5d1490ea545d60a58e2522ea10bc02690028f331e64107518982963894225902ca30f400c0a58e25088a40b28c2c7e70841460e0a58e25087240b256bc60700be00b408d8ad6a2eb052c7128427086a10bc8ba50f388e610848798774a303018c8b7517f806e0a2435a517b807a0ca410a517780ce0d343eb516f813e043c7ab5075807e10b410a907520f945b62aa8532a253067c0ae47bfa21238a42ce47bd89ce44a20a5c0950295152601f85e505e60ca43ee874b04290bce27b8406829706c480b8f1502963a8403082f31cc240b429087bf0f7a3e1c128902f0486180421b8f590846176c2a447bd8a420184020916f1f860aec307916d205e45dc3f487a50f7945de2908423080a10ac8bad027200617ac409516d8c1e10dc83084228f7f109c78a85211d4201843df902f0c02108c3f087f722da409c22990030a1645ea8b6c7bf205e45bc3498fc28f7f109c78a85211d42018486787e90f4a45dc3dec7d322d91526870907c829740b41798e61029645b2202c5210862108a0a5cf15029610143df87bd211a41148ba8549205e09447c39035202d15262a48f58a2eb01b48b78fc306920d347c382511dc645fc81744059eb210141a49175069a40bc8bbc2511f0d45d61ba806d22de3f0c30f82691dc645fa2a4c60522f510161bc832922f5052e050806d04b2090c12e8fe71f0e40bc0338603080a0d343d09045068e20042ce9003217e052c0cd8521202d0bce78a902d0136152417980a922de3f0c7ac82b1006e0a244ca9181200645b402381b506ea3d6476c814d0652264410783430f2a17d484590f509e605b2179d1752006011c0dc81b51fce3b640a6803505e615247ac8329041e1e54845816d09e613e487a85f5206515261218f8722ee405a179c04722de3f0c142828905e63d64121825d1e9e3e1c81783210c0615228bad16f1f8600e48c0918305123d6412c824304ba45d47f35183837206d47f38ed909ee42047ac824304ba45d67c39175205d42062f286b52102101a8c0c42b202d45fe33e9030a2df45bc1248f868e8f1d1c3f2517d8c0642344018620a2df45f40da8ed904c6097c12a902f1fce3d64301860520ea45ba8bed02d04c640bc21b9016a2f706d476c5173a2e640ba8bcd08b0f2945de30781b9036206d47f38f1522423b628bac067045b0d341165173a2e61a3e3479026a2e712d48b8c679206145be12a8f590bb618828b6c1b91fcd12ae02e9144894b12942ac84aaa2d7183c03582bd2161455e01e9156a177176483990ba9dc70b8430c90969dc33b842908ee2832f05340cb4e6f80d239ba8acc6af0ba118de31b9158a2d31eac3b747e380ca414c15f87e2a2cf0c5419e516584fe17428b1c55f0ace13028b0c5650ade12f28afc50d0831439630085d921c945762df8650a2b716840f6515981460a0a0ccc60f07de018c100814d007a05a40758198a2af13dc2015155a1421f928a8d0ff0a3e45428a9c57f0e4545463f290a10a85453e03384048ff71fec285514d8af614428a5c80122931cfc75451438c661fba116c5d9045944f62eb8620a17700e485d513b8bc2101a3a1c74301ed44ae02390998bd610527abc2bb21313b8e2928f569dc33b8428f8ee2a243148484f511d9382064c4ea47678c261c0c89047438ece1d0a887c4670945441e307909ea20b17c475550498a1a412287dc5a303d943e6381862ea1e3165c2d44ccd999633342b847498e921e8a86ac73b0fa94346031913aa193180c11550c59d52127624e9034a17b179c31750bb88ee197a85bc7150d361c4a85ac06520ed42c68308ea8a15f17c420a50ab8abe159c25e509981ee42c411550779d52183c15d90618fd2412e3d2822a9ebf15547af503d81e205a27afc55909793c6e035910682b7415c0ad4de58c363d7a0ccc0690331334602e90ae999f10ec85b4175840605d240fc3bf207920763018f1a9037181c87c477980ba1de23e0c06b0f8120660358cd0902f081484c481387ea3792407c437226d202e02c913a8fff017488447ef87ea43223f6c06b199d1fae1f790ba8fa701ac405400783fe001a284c7170a11073e0df81ce83c707040f141e78382079a108c1ff0421083e0ff820e842b07fc10a41d1837e07420e9c1bf03a507360df81cc88070fb4201440987da10223e4c377209507960e081e484530804114442387de108a115c201045510961f784248a17110c28547858fa61e123aec7c90eb91d263ff87488fcf1ffc3f347638ffe1d8a3e3c80f0fd91db6407876c82a3205c0a84745903a1d123e2c81d0fd51ee640f87b88f87204c3f7475f90361d7a39dc8190e750e4e3e283928edf1f1c1c947458f860e4a0a8c76f02a1002e3a2800a8e871d0c005473b8e76002a3a4c7490015414e03290f0a06b01ac8874f51887244727a7c20320ed3c3638d8f0c8427177c1094ea980d63aa239bc5970e6d1d0601d8740834707140d142df8e2e0b7a03ec3f500f905760e3815c8d4b1c6c3524283840e0a0a398c7190e611cd638c873483bf070c0ef422584060892209c3f5082510661fa84188c7b1c7431e47278e2e1c9a392c7170e491c8e38b8722863f082418f44f187f213c20f6c1c503d91cae38b872a882b0fd420a441187ea104279fc59f2199))) (q (q (ReplayFast.packedGroup 6 0x14743af41dda06202fc34790170296389425a9027086a12dc25c851d0b5e37046de87550ea61fdc846873f1d5210847c385ab040a01d41258245049e3f0c7ac8fe722fe00c48c186b5042a398481982850652028476c80492092400c3ba847301ca077482b857102ae00a2347c51d0b5e02fc0a58e25084e1a3c1fa9017205a1e6c3aa8753211a1cfc7548421219e3e1c2d58521040a01d41258245049e3c547e18f591fce45fc01882151cc20ca4050804d20863b623cdc5af0d1e114481384270a3a052c712879b0ebf020c3af811f1f851e6e2d7868f08a2409c213814b1c4a00c47ac82571f861e6608f80008eef01cc0a990be8edf183c115468f884e052c712900300661a3c7e1875f8b5e092c7c3851d0296389489190168d1f052c7129003006616bc316862b084e147405f90311b7a12d425c84b7204e405c08f80831da21d542d5860f0fee42343ba84071f0e11cc23b84f3048a093c7308f591fce028435a8215230645ec142832120663b6436780490c62077407245b3a2fe0464734451d8296147471245afa2e602fa28ec05f202d0e4e03a8ee28627176c01887550ea642348228007042a43241dd827506250d2e01881191cd246aa002c00501090c4e301805d21921f5c18883d5059e1ecc3b742c58b2e1cd2114c033218e436a0cbc1e90355054627d913a8183180c2ce40bfa05a030405f919b1f0e06dc0d68fe71e2a206480b40c1a30e40b40608e611d42052c7128151205e204c8138115231208a20a8c1510182398405f919b1f0e052c7128ea1089e065c114810b022604547e1902703aa124c0718285053e3d64018917d000d08a60a891ac832f030473080bf00a23a840a58e250ba6176c2eb8f5920660cec112829f1f86044c0004151a3363e1c0a58e251d4201643a99045045240bc301880b02a21f5c7e191bb032e3f9a114c7530e7e0304730919b1f0e204c8139189237905461b9880523363e1c0a58e250c06113c31040c1817e01448cd8f871d42052c71280c1205e180c0a890492066175c816844f21d23fc43104151a3363e1c0a58e25018240bc3018ea1084e43a43a9904500b21f5c0cb81511fcd065e8cd8f87017e0d340d68f1482a3466c7c3814b1c4a3a84060902f0c0643a43a990450ffe3f0c1b9880523761882060cea102963894086802d23363e1c02c902d202e183c21c80c1143a468a060c0bf205a052c71290170872466c7c3860f07de17ac750810d013e00b4028815f040201646dd8dbf082a11cc87487550ea61d7c0b490450e7e030c060822b206a39bc21183bf05820b14189851d02a20e4a05fd19b1f0e46c405f414f805e111417940bfa3363e1c0a58e251db200bc7508059017e042c03f8753208a44247e182291db2466c7c38201029638940178ea10f363f9c05f8059021601fc3a990450fae44247e185b3205e095c7ac8755211a0ca410a85af041e0edc11582c11b7e0d2c6dd82c50ede1eac14b809f0e76053c1c9874d0eb242843b2873f032e40b422585431d5214ac2c880f48b673a8476c919b1f0e052c71280bf00b200bc085807f0ea641148848fc3028e1a3a114c147204d065e3a98777208a1d541009177069a05342d98229207a065a05fd18d0b5e16ac76c814b1c4a1e6c7f3919b1f0e00bc1008ea100b246dc7e18799010a33443aa875905721d7c84690a1061a0a141078f59053e398404f810d017e05a40b185452059083e194820e8f3346dc7e18ed9029638943cd8fe7005e3a848d0902f22ea1d543a98257211a41147ac91bf06520ae43cc518da31a40bc76c814b1c4a00bc6679016a31b46dc7e18ed9029638940178ea122ea1d543a9908d208a46e415c91bea2eb052c7128059231a02140868e6122ea405a8dfd19b1f0e052c7128ea100b246c411551b79db2052c712919b1f0e00bc7508059022601fc3a99045236d46f67549016a3730c3412b82850d6a3d623cdced9237240bc347814b1c4a3b6401791b9205e1e6c7e1919b1f0e40b422784ab0eaa423475080590ea6411486482b9028e0c341298285000e3d628ddc5db04a63d628d2c5f923491e6e8cd8f87029638940178ea100b2044c3cd90d0a373052c712802f1d4201648dc807f022609847e151b9a3363e1c0a58e251d4201643a9904504c23f0c8dbd1092363183c80b519ba36240bc8cd8fc3049e0f9c7f351b58d3e0c7a8d1c14b1c4a016421391a2a367167c39a51b1a33646c20edc04903b546c63488fc2a35f044c7685191822646428d6c14b000238928d5c5db22fd469e2fc80530831466e8cd824b205d466e750814b1c4a469c8cd814b1c4a016411f8f59006202128d3c14b1c4a3a8402c91a7202d46a61ef8734a34f1d4c39f814b1c4a10ec8a350e9805a01648744005800a00028d2c05321e9468e2109016a343052c712919b889e40b28c7d18f042945c62398774a06340c48b8902ea32b17943ba86b508e60a147bf4fd79fae1e3a409c5eb08a20134409519180663b4286fc60921bd460e195919aa063460c7e18681206146360a5807f1c49460e8c69183202d4636818824b1f0e18240a58e25231a398401691912329467e239919d8bca1dd28cdc5e3042946663039197885e10828cad0f7202d464e3ae80848ffb06041a043798ffa0de28c8c14b1c4a01741258f86a31f45e40b6508189ee) (ReplayFast.packedGroup 6 0x1cfc35a91ab041e16ac2f18da31a7e36dc6cc8d7300be10e47a884231b7a0dfc28d9100a3972b4c0dc833c8f271e4c3b091cb0187027c08780c2a39712d45f24ae78a2213dc57350a59cda43a26c0c44d1add21ee3cb83730009217e42f8d67089635aa42fc43508723602421cc35085e30e233bccc9085e332a19bc139021104d60e481c5026902ee2278d508133071c0e483370176080c85f8099005219dc421828d2149210e2ae856f09520eb40e183a3188e36cc42182e519f20af446a80bd10d1210e122867d1b4519de1cd83ad056602ec0e481c7040600a42ae856f217e12a404c833703860e8c45e88630cee311c6d98d59016e11dc4178d891086473409c82e890870afc09c8c748cef0e6c1d682b30aba15bc0e481c7017642fc25482030052026410583370746473c1728677239502ee19b839b075a0acc0e383a30392210c43d88bf117a477417482e5040a00a41fa80bb10be42940e18863016e04e441740bb917e070c4318c4719ae02dc05d91d0a3bb22fc0e381c9038a47348e586771b66335c15e82bf006e33e463a8205021200a408591d08cef22f42b7856508f6474c33b84baa3a715bc2b284c48cef071c0e481c50212136c8e980290b7a105433b51d387ea19de33b8d5ca397311c852c677189522fe45f91cb188d21ee421833707360eb4159856f038e0e8c2ae81c9094e12a41fa8029040a0b9443d8895239a22fc8ee8c46917f0a241468cd6912b225415f82bb19f922562b785650aba15ac62e82bd214921ee0e481c510f5210e19b839b075a0acc2b781c7074615740e481c51a4630b46938cc310860a3c25384a907ea00a410282e519be47341638c6110f7135c084433787360eb4159856f038e15740e483371a4630b404c8cc3051e210c25384a907ea00a41028cdf0426344c3c7860f00d6411411581c5112a12d426b8c6101de20aa421ccc3051e071c0e488bd08f211ec68b8d0f07ea00a410285bd082a114c228826a813330b4691839b075a0acc2b781c7038615740e48203217e00a42548d0f08f6177401c8d13117e21ec05a884323be243c3ba80990fba2fcc3ae91d2a3bf10b42178d1f04ba2fca8eecc27183a309415d828b23990cde3458336a3ab39b404148bd838e072445e88bf0051217e42f847908ea30d242fcc3d08f6353a19bc39b075a0acc8ea81c7039233e419b802923ba35646b9860f188e080c66b82890386217c01b85bd23be22f420a80b7084e20ac7688099181d477e623820319ae0a242b7855d094e135c25a882b021e31d28eec39b075a0acc67c820319ae311c144856f0aba0fec34784a90f1e22f482284771b12476e6b9860f00d6476a19bc39b075a0acc8ea8cf9188e15bc2ae83f5095235646b980390c1e01ac19b8cd70512179445f86b508ee1e3c6c4904523b7442425a8c74866f33e46b9860f07ea356401c85bb044a0cdc6d1825d181e04648c2c42f1da10cde67c8d7300d6183c1fa8d59085a0cdc8c2806b0c1e07240e287a321a208ac3498c750572362409ac13502110cde1fa8d591ae610b430f8cf900d600e4607826f02320cdc19c8083193236dc3aa87f702a147562b781c70aba0724102802907ea12a43458c471ab235cc01c91d519ae090c1228c0f1b4604648ecc44723af180476851d587ea356401c81c3051222fc43180b723a347546d183f51ab2179401c8d7304a2303c21791d0a3ab20bc6b983f51ab210b400388bb0f2e02641b98c0f23a7017c04151d180be16ca8e7c3f5239e0a3445f847b199209143438d54a39f30941228687188547360e381c9116a22cc01451cb851630928e4c08500be30e2284c583078a14223a3c51f0e8e43fa8e3c0bd03a14716117837f04dd470e1fc85308f9f17c42f7850e8f771eec3e751c18e3a18e631c8570a37f081c10282e2a37b139c28851bb8676468235bc6b70d8e17422b0c5c10b6e1b3a14cc5670ac214ca14ac299071a0a528dcc3bf016a07428dbc5850d7646c61e58726a147162c85151ad82f20d0a8d1c3b705e946862fb822485d71b7c2cd873485cf0bac1d082e6a3371b7c79f518d845e0dc28bac6f322e946260bd851086c70d8c13651878b2e45f61f1909a82bb13bc0ae517583520dba8b9c46f014d43ae2e090eaa2771b8439a42f584ea0bd414b50a38796421283dc6bd0e4d41262f78086a08711bc07c80a6a07b08ec80c50338c6617bc32847f58afe0f242cb83df210a1cd484d86450fe9409e0669026a06309dc18380fd0cda0f8c174502f842e0cf2816c6150c5d409e0628028a02f0c2c10b8266a0071aec7f34ff18be243d27f3c3c91f8715fc3934f878f761e2a7acc5f508291fd630b82d28f0b1e143fa4f1582f20d02773c217067d3b8e27385309db3057c1a14ea1874e0aba730c4e70a1d38961d082ae9bd7153c2414ddd88fe1f1c3c04ddb855a370613d86509b7f144c2878dbb80a242ba405c22f05c520263b6878c8f371e6c404806b00d2376a404c79b1bd6019c6ee479b80b6017402f8ee68ebf017421c860f010a2024211468f8bca45fa2d7c4f7007a41ec203451da3060cac1bc44b980b2428a0eed17b0f2200020a5c38b0c5d02fe34785af017e40c40a58e251b8236f425c84b703ba00ac0188033005e3d648018ed90bda141c87a41dd83ba40c405f90170296389425a9027086a)) (q (ReplayFast.packedGroup 6 0x18448f5809101320e6c1d682ad0be607240e38203074647bc3178245043200a425a84db21b60b8c17c8834a3df0e6c1d682ad23ce07240e382030aba1c0c3938219005247b63168916a3d70244681839b075a0ab4605825b23d30f9c5fb51e78392071c85f91e517fe2fec2158c06a3cb479421784451ad547966a584391aa1477e33e8c128177111c05d4d2b8be234aa8eed1d71a95451608f81191879436e089811918393c8e2b7856509751f8e04f810f0fc534ae2488086800b00b40024d038d220242401c8030c32185c68148039b8e186c67e472980be108a2d7c6331ce5024604c8c2d0122347c68d88031a1216bc5f9802d089e00143aa83730fee4234402872907ea343c68986010b391ca63948d0f0bb2436c060859d239634ac66f85fb0bfa34bc2f7869b040a3c8c6934729838e072485f8729198600a42ed82050c42180c66f45af8122200c2d7912f8406081413445af8122347c68d88031a1202648979145038e072401483f51a1e344c2ec81b50362320465385210b5d451602380450086343c6618549190144be22191df23c9200e89780911a3e026468d880323ca06cc65381c7039206e48a2802907ea344c22f89118a4224428a2c203040a09aa897c091100606cc0e385650392470c0148203040a06e413548039a36024468f8c2d013244bc66f91451a5e200c21b8d12900728ac40191caa28b28ac015824d0c362fcc22791dd1a1e45140d98ca6a3cb109c221844923c7343c68b91e18be21232897d12f089e110c5f991df808e343a897c603145630b431088038056200c40287f706e644bc0028bf2a3bb09040028cc30eaa1fdc84690db080e085469584f3064217bc38286fea28b016c2278a2b0056004c2b283a300a601446618c81228a1d541b9908d100a08541978d2b239634bc382869b06ba1fbc37c91cf8c66426a8e5c5ff0c4144be02380431a1e142c6404a2b8bb2176c687805319851ca6029805119861814640448d89221052048cc2d0ade071c2ae81c901221ca401483f51a1e123468b84a308ee15942ae85a91251123661681c9038e0244394802907ea343c01c8d130b92123404c85e7075a0e6c68d842b14560ab466186550bca11cc3ba87dd0eba472c8978bf2a397071c0e181c908ae21d445d80b5230b051482a4a2b9a260fd46878d1b085600e42e68a2b08ae2fcc8c2805f04b609146848cdf010a1a643a98d2f208a1cfc78d51859a26115c5f9805f07ea343c68d842b0072070c0e2887b0102042c573c4d903f928ae215862f048a097466f8bf300d621ec04247299a3630b41018cc3006e0e6c1d682ad0b96024424680990bce2b9c213865508e6461468b872908aa344c5f9805f1456046c3a98082a30b109c1018cc308a2343c68985e514561f543ba4ae7840a337c1018cc307360eb415685cb0bce071c0e183a30aba0ea4329862f0e4e1c2438186bb0d7a34241b68d2f030e0d3c640832911c12b3635d87269457081466f806b0c1e071c0e290450e7e39bc2118ca70a3606ac1a49034891b071c0e4848c90f711143aa87530fee1cfc8888f511a561c0c69744098b7e1962048c87b1a1e00ac04c85e7075a0e6c68d80910c6628ac5f9804500860ab46618c810caa179427b847308121f743a5826522f63422515c0910c2202642f38013002a18cc2e88d1b10f6343c0158c2d088a344c002811180be11143aa87530fee1cfc88890ff1a561a6c697409190f6343c68d809117e6111401580990bce30b41d6839b038615941d18111009e0ab466185e5000a1d543fb908d22221dd420386b5042a34ac23980bd09e60c8432a85c70d9e426c3168a56822321ec6878d1b01222fcc222802b185a0eb41d18c8100aa00143aa87f7029e16ac12282e515ce344a048cd1b10f6343c61683ad073615742b5804500860ab4640851109ee04441288d27075a070c1d18cdf05ca04d463082c7159a28ac04880b5134d044643d8d0f008601146168d170e5211dc0884ae795ce4612088ccc319020eb41cd83a3075207240e2809104a209941728d09067a04241948c61022226ca43dc099185a0eb41cd8053055a21ea573c1c9038a042c086810918c121ee0238bf30056346c573887b0c2a184c66f8d131a5e147c3af4ae7808e2fcc2f384270816114468b8d1315ae021c693487b808e2fcc028855d0ad621ec248908f00fa195c571c6bb0a2521ee68d8d170236112c00087570f86345c0e185650aba16a45288ae3017a134204cc099239e348c6168ae71a1e011c5f98d1b10f610e4689487b808e2fcc0298cc3005621ec1094ae7a39e30b4691809900561774573828f198601140278bf31902346c222814f0fba1d740024ae78aba15bc1fd84a9239e30b4691847b01320e6c1d682b32396013c64083fb0aba15ac5738d1aa39715742b783fb0952473c6168d2308f60264015839b075a0acc8e58bf3198611ec2ee82130f2e1f643ba91d9888a346a8e5ccc3008632048e58329037234228e5c39b0752472a8e8c42b1b31473e3458099239e024c60751cf8d1602648e78d59188e00ac08c91d11b4647646b951d19ab247746ac91df19ae47443a9873f1ae63aa41228cf8a3bf1a3c3cb8373000a47762178d72a39f311c0158053008e014445f8cd7181e32648e791d19b32001421c8d72a39f311c3aa8753211a) (ReplayFast.packedGroup 6 0x1b403a807317e6344c66f8ca7005a346c048c5210ebd0206040809b0122020410e81c3038a05143dfc4d503f902460408093012104d63df8135085a110c6b547bf9a96355421b8d50826b31ec6b74091838e072404885bb0b7a00a2048c09901020eb40e3839b0392340c01485c90122097441840918f7e07240e38d0300520264040821d0122263c0438135049a090c431828907ce331a431c1c310c622f405b8145105d04d61d681c307460b9409a889510d2473405e88d4931f1efc0e481c71a0600a404c8081043a1234048856f075a0e6c2b283a3055a090c6c88c351a963394300806b131e123467284b522de31926c8ccf51ade183c0358d91096a45bc6384d918ade0eb42b283a3131d30d61d683a3186a0b9409a889511a210b46bdc67d1aed30d625a8c35085a33a46338603230130d60e381c3039221d448780b723091efe0e481c71a0600a42e48099010208742468091075a0e6c61a8c390caa0ab4121825d184e310c301806b0cfa312c25a8c410f7e3072681c099075a0e6c10185cb106112362f8804708a6123263dc42b1b29263e172813509890876040821d040a263c04c8f230c6615bc2ae84a3075a071c1cd81c904860ab4049802918d716ec32a4a4b8cfa312a4e8c56f0aca15742b58c39051233324caccc121a233524c7c1c703920fd40238028880727444b980bd13290876201821d1acd20d61018045005108766768c3d0102024404c856f075a0e6c2b281c9038a01ac307821d0216043c6358109097619ac15c8633106a0ab40f5822b0f3a1e8c84687e723561a3c8bf8ea91b0a353c2e985e3084e18bc0238ff10ca61aec6c848358c1e01ac0e381c9217e20d46a7421d843a02042b78565026212f2418c2ad0ca908766768081038e07240e2821d02120ae441890bf1a9e183c035883584561e8c12e87e71b0a10b475448318c1e01ac61e808101220eb40e3839b03920ab40f58289105620bc11580290f3a011c846868f1a9d08766768c3d010202441d681c707360e8c0e482e318d60aec41a88310052011415681eb0512263a040c21d0806300c6b3805f149602448a28c3d1a0602046bd911719da091463d81ea9af70874201885f18052b7e88b8ce49497071c0e491f5217e19da486c38504cd22ee1cd855d0c5e22ec133445d81061d543fb911b0ee9100e34a8090810315bc0e381c30aba07246218c0b1b0a35bc0169145086a0fbc02f8d7b01020a2466a8203217e128c22e8d551496243448780b10052013c64a91190fee05a40b184028103310c6058d851ade45146bd805f086a00b42b781c7038615740e48dbb19aa080c85f84a308ba35545258adf121e00a40278221192a2d240b380811cca100a6ddc05f086a00b463d4d7b80be10d401681c7039211dc6aa90bf19aa31ee88d85b298a31abc3524c4d8b5207f23c9c0831cda437a340c6af0e4d0876681821d01221e4c3408da6843b08743c991d295c7309c67e8ce90fc63172421cc351872310488890ff189a1c0c6284677805a00cc61a421d83920e6c1d6821d055a1e4c1d181c50272042412282e4843b02643c9809115c6479c10e8119186a312c0198c3900be10bc30384210fd21d748e4421d8f26026457191e7043a134c04883ad074631ec17282e90272091426a904f108619dc144899c98f7087404884d715cf0be417f898e843b02641cd855d0cae087439343379af6370c8298c7a843b070c0e28337043a04e4573460d8c0e3b422e3cc331a6e34cc663805f0bca16ca10ec3370f260e8c2b28099213607240e385e70caa17242e580290b7e171c571855d0ad618b430686f90ece3794298835f04ce013c10e91bd0d9d18361d6879307460ba404c81c9038e179c32a85c90b9600a42df8ae30aca0ea42b581c50a5e183412d81b700a9358e6288d630d1e3372306c60d06da099c0d5804f037518361d183a9048a425c6dd8054866f02640e481c70bce19542e485cb005200ac2df8ae323ce1e4c04883ad07460ea431787030e120cdc12280550c1a0ba484b8dbb835a0dba306d1e50272413a19bc09915c6479c3c98091075a0e8c0e481c505ca0cdc86d86811b8e33f463b860d00b21ffc6dd87a3013e0dcc6208c35088a020a6ddc0591ead2b8e2f3855d0ad612442288dbb0822195432b85bf15c6423a8f3c79318261a040484d2b8d02304a45dc7090e4d1e4e04880990c6647ac69591e70bce021c329847323e6091445d8be317da2fec144868f006e1e4a45dc0991a56479445d51f5806200b461248bb8132179c04384d3013218cc2f380870ca647cc102861101220e6c2ae862f0e4e194c35785d105fe22ea8f9c611073615941d1855d23e2134c31787270e061cd28f3c09923d634ac68180911886302c6aa802d0232479c66a85e523de47cc2d951ef885e35ba8f3cc0b23ce47bc8f9c05f1add47be2f9808708e634ac6aa80830eaa1fdc3ba85ab1da235ba8ddc04f237547ae6818091075a0e6c15691eb23de310c8f381c9038e42fc6aa83ed023200b48fa8d6f00be47cc04182b90ea612d43b28f4d18e147d66ca8daf1ade287602f8a1d1ea147ce016805f01061d4c3b2873f0eaa12d46388ed1219e3aa404f80f50b6a33d40b4823d031a32d28f7c09907360eb415691ef0aca184431983a3048a1cd48f8c3ad074619bc25a82e2a3df)))) (q (q (q (ReplayFast.packedGroup 6 0x368c1d681c70736070c0e483f5217e0ad40b180291b3235cc21b905510e602d445c41638392071c85f8cd7008e01446078c99117a103c6b982db1b4612e4623803703fe0c4c04c81c307de180421d805f106a31d404f810d21d225cc4e9875502c605a241ac1c9038a20d245ec1c9038e42fc16d8da3008e303c1d684b907360ad41898099188e070c0e28d730c0210ec02f8403021a31d441ac10905720b54210906119f11efe4c880bd13650c4e18984b9826636240a08d7305b6368c0998d890fb235642ec81c303921efc41a84b908e622f406e8285053e335c488c03f11ab46743ee874b0d6922f641a81331b121f646ac85d9005601043ba8c0f0fba017c8c944b98c0204cc6c487d91ab217640e181c901be038c015804100960a146078cd700be1ad425c878e8fb301343ec48358266362421d842d181e356402087d989263c623dfc2db1b4604cc6c487d50926356421681331b121f542498d5908e60b6c6d183ad0736070c2b2856b03921efc607804101ba36640d882af197214c448888348f7f176430080330f7e1dd23eac3ad0736070c0e480df01c6012c15747bf80be1f5425cc73f232d0c4e04c8133028e362216dc1331b120c4c0998d89117a204c6ac80330f7e348c3ec8c9911aa335c2f282db19f2093c69f917b0f1e1e5c39f8373097231d425a8d731b66017c8cc42db917a1efc3ec8c9911aa335c69181331b12017416d87d5208a437c8ed8db285b704cc6c488131ab2179416d48d5826636244098d59006623523ecc7bf026636244098d5900660eb41cd80490fb20abc46ac24519f201746b9842f22451f660e181c901ba135c07247bf826636244098d590066070c0e2814304ae098466b8d3f0bca23543cb87d905b6326402487bf1e3123562f281c303921ad48bd82851932012406e48bd9ae604cc6c48099188e07240e2824b19f201ac30788bd1d521fa40a387a50eba08ac15c810918ea43a4189486990d2303a45ec1331b1221a4189c313181d21a621c8d988eb7434c8ce4313875a0e6c0e181c904ba098c04082af027a010406e41338ade1594263813309790b6e0a78d98837b179401f8e690d6904ce0998c470626348c09684c705b601d467c8d73098e0c4c6918133188e04b416d806d181e06f466b803100e632e41a5c0911b310b6e2b785650392071408482db09750c4e0de8133188e131c1d6839b05de0abc095856f038615740e480e301ba013425041bd8266311c263856f038e15740e4804b037a33e4189834b217e35642508f191ae6042c46a8129181e00cc88b434b898e15bc2b284bd0266311c02581c303920d2c691812d053e03721a5c06d181e06f467c8d730626047c88143139ae610c46cc41bd898e15bc2b281bd00ea12f20dec4c70ade159425e8133188e072402584c70aba15bc0e390bf094204ac78c41338152263c63a813310d222f467c8075047e0262099c133181e00b408d898f17c206f466b89931b4611343ad8cf900ba19ec041834b06251d6e4c78c75015207240e2807501320b543ad4993931e31d4054899319f2092c03a8080932722f4434c13310d2303a45ec133181e0174016811b117a020a099c98f18ea02a4036813301320b6c6d9867b132520d60e381c91069264e1318da2931f03a446ac4c722c122f63a9873f1d5235ca434c44b1b3104ce0e481c500da04cc04c4863886a3602418cd77197633f40488d9c9033347c21d8d128d1b1eac3e8421da06e25ea08ec1c3038a07f2056c081015a2f9403a8bef00e62fa408e881904b62fdc1a68be317e60874607828d07360eb415983a907460dac01a899302721a3240cc08117e602b45f28075043a015c6078be317de2fb4109878f208a21a4346cc0f0d1a300a10ecbf31a5618cc08e86110bce02040568be500e62fa403a8bef17fe006c00e83ad0736157410e825b055a194c45d84270fda0b4c60c421d80e62fa403a8bef17fe2fdc3e987a30fce183c02b84250a42301a08ec0ad17ca2fcc605867d0d26304c25a8c02815b2ffc60380e90ade159425e8bf305f202040568bef0462020403b8be90a4215942b58531006a26a408e8c0b086e136c58e411d838615942b5808100ee14c45f48521145a00d44d48be3075a0e6c26b8245164e0ab405e8ace815b02045f9860f17c6027c01a80571ead02ae36f852e806b08744188035021e044c5f140359062020401a8be3183a01d40398c39184e308c0558c33188210e440c40ab8156024462040ab805e06dc60f40359062087408c8be51062087408c8c07043a0464418808117fe01d45f7860f04020fbc0398be9023a300c02b800d075a0e6c0e185650ad614842988863036e2f9c0a6803510d21e743d1877302d21f9c05580ad084605ac50f8427085613cc1598ff117f521a686f84b51825218e10e811910622fa42908bef0c1e0474601808100ae0eb41cd81c307460ea45fb836b069a1f4c52187a3016a02dc3f38adb16de108c159842b09222fea418c21d010201bc038806d10c620c44348521037206d445e810f18c631748838c54917b30cc6139107183d21a661c810f18cd218e611810f18b120c6620810f18d9087604083ad0aca0e8c2b58c2d043a31840868bf300de01c465382e31a26346c29885210372337c65383a307520714684836b069a2a5c0778b10843b) (ReplayFast.packedGroup 6 0x72466680f71a9515060e181c91aba03dc66c44078386072463280f718b50c4e03c8043038607241898239805600cc0188d0f198603de24f80f58556039203cc081006a015c03c807500e603d420380f70472309c6748ca3005a180404187530e7e39bc6784239810201e403a80f5080e03dc11c802d149630b211cc6030102015c01a80830ea641148648239057a3b446894239810201d4039883081ef020402b80351a3e310c67a8da7005a1e4a07ac079096a020403c8075006a03d407b8d6f188633d4016911681ef03d401a80f70c023b440168c2d0d2630f207bcd130d26359a07ac8631b0a10ec6b340798102015c00e8035008608e42f980791ade344c6338c39013e15048748753208a1d948688ce900ee32bc07a80f705720afc6bb86330c3239cc11a863300ae15bc2b2856b21d612f440c85b50ca214e426b84d322392066319801b003a0e6c2ae87e385a615941d187348a8311346b38427088e062c6a540798102015c01a80790c0210ec76e44038bb21dd203cc08100ae00d468f8c4318e200b420180830ea6411403c8cb500ee33d430787fe80f3010c68f8c711886020420187e31b4e18cc01a8057005a020c3a987650e7e027c11c85f30036007403d839b0aba06243f580791b5e1864739854105720b4c2dac6330ade15943378651097a134c37586e909ae447407a45418806015c01680830ea61d947a642398102015c01a91f5080e020c3aa908d047215022a4c23105c515066b78d1313a2001c6654239806a47d420391d7010201ec135823900ee00d402b91f50086101c04187530e7e1d54846801b1a3e33546218c71196a1a3c2d987e30fd635542f18da71b5e12e68a18daa880f100c6b7844f1ad5100e21d84391b290d2e62d905319b10c4e40c8d131a3e349c2fe8ed085b7182486f822b058e31820c5c4910fb5058e26984bc82772b8c66f41338be20fd4669844f040a15bc0e385650aba15ac0e480510052333403b86011942148473787e5214204cc7f8841909221182099c4f30a81026609d808b010101be24c8f1880db0e6c2ae86570caa17bc393404380da04cc6c48163181e35cc22b8da300de356404c8cd70bca109c839806d026636240b18c0f1ae6115c6d18d9900de356404c8cd70bca00fc21381c70386101c17984f31932010c0c3832120e9058e6cc8d7300be01bc6ac809919ae00fc0368427010a01b403d806f08be35cc6ac809919ae179401f8427073615743aa87530fee1cfc88884071ea236dc2798dbd0bd21a6c3818162813301bc6ac806d084e04cc6c480991b46115c6078d730066017c1228085231633e20b1d0850d95026603680990136303a04cc06f00f6187c22f806c80df04cc6c4806f188e05043ec406f826636240368453181e00b46b9805f08a2368c300842721ed01b604c816300de31d4036818a8333178c197918e80df058c04c8199197201bc0c54199813202340c480e9033201e404c419982c60264038818b90d235ca0b1c099026636241d6839b038a066460782db00ea01dc63a8d731972058c08581470282348c1598c47005a43a404f87550ea61cfc118818b150a0bc453d418b87de015c0c581690b6a3b420c5c18d219d058e04c82db1ae60fbc03b8cb900ea31d40cc8c0f02c6356402b81331b1207143ec8c47005a0434874809f130220ec3aa823502d2062c4e042db8332303c0b18d59013204cc6c48cf905b631d409c80730fb235cc65c8c47005a0d2a16dccf90332303c0b18d59026636246b9860f05b61f64623802d021a3b4216dc1331b12051c0a08d23188e42943ff4199838a026402b81331b1215942b5806d00e201bc0a28c7519f235cc65c8d990a62183c2908e6f153e27543f480ef2095058e04c82db00e2303c01981991a4601d463a81131ae6058c02b800d075a0e6c0e181c901061d543fb908d062616ac30087751b4611cc1228cd7055e1ad407288be8627026416d8d7300ea31d40b181991a4601c48c88c0e85b706640b1809905b6303c0198d2319f2303c6b98d9900ae183c0488cb900e631d408991d50ffd0b6e67c81991a46058c04c83ad0aca0e8c2b5806d00de31d41718d731972366429882bb0a422c720ccc163013204cc6c485650ad6051c16d8c0f00da01c40378c7519f235cc65c8d990a62183c2908e6f13aa1f840cc81b519310b6e04c82db19f200cc0b18057010a1d4c39f8d99013201dc65c8d731cde18041258da285b700cc0b1809900ae366416d8d3f010a1d543a983730fee411439f88051ae6444404480c11b6e36f46d186130d361c0c78d42db82c636641fd839b0aba15ac0db90851932144427b8b9282c747446b9409985b6368c0b18d59117212e462382db1b46026418981631ab2152441a8c75013e176401c83ed0aba15bc25483ad0736070c45e8c0f021a100c4b9883b056a013c1108c991362059c0b0840700b2435245ec54902c635642ae856f097212a462383ad0736070c2b58043008a36642888c99056a13dc5268b89017a2b8241ac1c9038a20d22a4c1631ab20c4c25c809905b6368c0e481c50a9220d60848d7305aa18042168cf900d620d22a4c1631ab20b6c6d18c750a9222e62168d728a93058c6ac83130972026462381c7039241540868c0f037209540da8d991a7e335c2a48c9882c70c4c25c8c4705b6)) (q (ReplayFast.packedGroup 6 0xaac8ca8cc28473184c00d801d0bce0e6c2b2855d0c66174431782d30b521b5c5ee4235805a08e461641dd9a5e077408a8c6100ea01cc66f87ed194d07768868d2e8267044468b804300da344c066805f000e179c03d839b0aba346c22d83f50266020401a8c2d003600b456b8083143a349c3ab8d2f0c6618443e182d30ca211cc2684151820a12f2099c04300da344c066805f0386072411c849f01ca3c6414282ab0216330c0418755211a446c35a4111808601b468980cd00be001c0e181c901ee343c088849900de0394085828505560542088cd1b0066344c02f85650ad6020401a8083143a1d4c43d81111a5e411439f86131e36337c11a80770a621bf207bc45123c10336213842f086a478a05dc4730ec901b60068081009a01b468791d900da344c0068081009201b4640804b19860134687802b0086001c02f84031a12093c66f80bb0c22036415c84068177337c693831310363182036c00d0102012c024804d0056001c05d806d019a04cc12781dd00be142c07b84b9010a100c3a9873f069512e66ae84b918c903de0068081009200ac64d80f70c19142e6a18c630973181c8d7440380f242cc3cb41dd9a9632346658c671a6e179408981dc8267010c03680cd001a02040258049009a00ac2b781c30aca04ac25d849901c60a14099805f010a1d543a9908d0e7e10842d586070d6a3362099cd4b191a332c8408d6a819b0034040804d23c901b60068081009a47940218007017618542b2856f001a020406c82e10bce12f424c8087019a1504142824f00960124026802b09721d54846806d191233241078d3280db010c00380bb0c2a15942b7800d0102036417080150bce12f424c8087019a1504142865d00960124026802b00da044c09980f680db01b40de8cca80db010c0418ed10eaa16ac30587f7211a1ad4664806d18f902ee05d800d0102012c026802b0086001c1d681c3074633946608ce900be10bc28586110806036467682e301fa047c04181bd0eaa0a143fb919f01c5142e0068081009a3394674842f005633f41898607235e317205dc00d010201340038043044e01748f280bb08060c4c44a84b90ea6411486f822b0c1e35da25cc02b0109100e00680810c6618448f8866d01b102ee0068081009a4794113804b0086001c2f3807b0806116c3198611117602ea203c60f2161100e113802b001a0c4c2018c6722d631da201c05d0226020c3a990450e7e437c7548d7686270eb41d182e5010207240e28f23025e042206cc013002a179c1cd855d0c6619bc3f180bb8ca2036432940798bca45ea003c04300f2001c21386d50176001c03c8043084e1b548f78d5485e705040374007800e01e468f83131aaa00cc02181c3039235bc02f82f319aa0aac02580e5080611cc22e42f380be0c4c6aa80330086070c2f2840700923254179810b023e044c6c28c71093212d40718da7050a181c7eb86b485e7179402f803301061d543fb82f31b29101e1898d550bca00cc02181c30392100c04181bd0eaa0a143fb917101c9100e085811f00de3612189c043038e070c0e483f5009a127c36a80e51e320a14155810b19aa00c41898cf5040a00a46b7805700ea01dc0418c71196a1d543a9908d0e7e1ad482987eb0bc6369c6d7880309710c4e018810b00f6017404187550ea6423482286b50b561ffc638812f08c105460de8cc28267316c8408c6c81ef32040898c5480db054466c8cdd19b618cc34d85ef1ce5001e03c8043062618cc0368007005600cc018802f01ee1a4c03d8043038607242da840701ca0aac6648c7d0be210642868cd30266336c4ca8e29101d001e03d80430386072428585db000e042c06f806f01ba100c14282ab0fba1d2c00140078bb6142c8eb8006880711cc20185b4800f010c0e181c91ace1264037812f01ca319c14282ab00b2332c0418791000d176e285811f0bb61d54041805700be01642a0812b18cd176e08f80430ade070c2b2855d0ad607243fb908d0bb6477432f847301ca0a14155800723ae33322edc4c700f6010c23086d48a17010c319800d0f26142c23980cf0bb61fdc20186930b691e4e025800d00f615bc2b2855d0ad60a1406685db211a001c66691d70226047c62d84b50005176e2a087550fc2020c089811f228e319c25a8d668a8307240e2805f00ba01646748c6705c20422285c04b009201340e180e30216142c3aa80008a17010c846850b191233242ed82150caa0cbc2f78d5e8a171fdc8eb8c8d0a1635aa036c0431a26017c2a0823901061d543fb908d0f2601b42398499093e345c32f8d0e8f27010c14282ab000e330a11cc1c3039208e22a0c05f0086070c0e4810b0a8200ac01980df093e343a2a0c10b0086070c0e4854101be01bc06e8473093e345c14282ab1a1e197c66187dd0e971d2c0034541821618040e1804b198615040268d0f14561804879431380f2010c189810b0f26344c693805f106a00ac41848358ade159403784ba9063180402181c30096330c33d8d170932150607182850a811e4e08580430386047c6bd805f0c0219f46c6849900de038c015804b050a33642a0cfd7000d0c4e03c83130a82475c6bd4765850a0392203c5b50386072420380df01ca04bc15581ea8b6b126424f8d4e8a83010c0158033006219f42a040f78ade070c2b2855d0ad6) (ReplayFast.packedGroup 6 0x2b021a2c757068920261fb84ba900740fc1f446a18d4217423ffc59f0e611ce62d183e50e711fee33485d08fd71bac2e847e3a1220c323f0c59103cd1f761e981e68fb31f343be812e8f8716241e380db036e077a3d2c65d01cd1e4e0c987918b2207923b7c1810a291d9610f82708eb714645e94757874e0ad23a5c6db0dca1742364c07b024d1a5610b8270815b00ec056468f8872287233bc4332175197e22187fa8c1b10b4872417580a205d222ec46708b9182e2eb91ca8bcb0f7c8ba45e387863c522edc3c11dcd12ae22784aa841f00ec107406380c644222e3c3bf0a8107762ca81dc866f0f1419b42f38b3e0bca2dac06b0edd16ce2229110891701a43f543358b42122a07ac5f301e9026619a8098810f17d4043456f8b1646c22b5c455225515960298f4e8a9313b42e845418af2471a285c579100e471a0c1c18303bd141e1e281810d920d02268c22f203112e62cb91a889370edc17e83e8891f15dc8dc412f8af204ba245c3e1020e07b222ed10509450d861b081e4880f079c4048124880b03a40f3440387b6202a1aec5a307ca1cd21a5c1a107ba0daa19bc6bd0e490c4e1e08ea1067d0bce33386dd0e610b8607782f90ef61e043be87870f5e1db43e681e302460fa433f834d05a10b6e2668122849f1b7c387423982461da43b587870f8a37ac0f3423580ea3dd20eec57d09aa16a20dec0510a0e3fc20b1c64f05bd054636f8534826719842e8412f816e074208ac6dd223d04461f290fa81eb012c155822481cb122c24d857081b300cc2ec8cce815b13e4197816c813305548da408780a2457a037c5ef21b90166269865a80af1244328404380e606aa001c00300ae4582001c00300b2010c605869117e5010e02b83ad0746010c171800300b22fcc12791e88087000c02c80ad008602640378615010e036417940879a562fca037c00300b22fcc60591df00060164605809900de02b4021849900ae2f946038565074618cc30c866f17fe425c03284370c0210843f38805101e305c2f78087055609c41ae87348133000c02c805717ca301c5f98bef00c62ffc04c8c0b086e41da04cc00300b2301c02b8be517de018c5ff8bf3015a204c5fd842b20ed01be02c8003015a010c00682f280af000c02c80ad008602640068057025e01ba02bc00300b202645ff8c0700e62fa4290807517de183c2b2856b0a62015c5f9855d180610c48b584050fda304c3f487e718321e944028617206a1f4c1a48bf7215216a460b880f172a302c3168bce8133000c02c8c07015a071404c8fa9057203d460180e517de2ffc218808281cb03d404c816301c903d604c800300b2301c05680430386126403787d901c600ac024804b17fe2fec1428be717da10ac84040e580b2000c6098bf30d06300a04cc00300b204ac0564059813201640468080819b06e413440bb8bca244202cc043017601640e185650aba071462640bb801a0104040408380d6101a036c06b1035016609e806e800f00fc2f286b48007010c003806d0006479407b885e8007010c003806d022a03d407b8003019a352c02c8081006a015c0418753208a02ec03a8ce921be12d46bb40bb8aca000c2ae856f0ad6010c003806d022a03dc6a580591872033407a80350102015c0418755211a1a3c6668753208a04446bb82db048a33a202cc0430386072424c806f025e03940858c670556016405d8cca822b033400186951acd02ee01880830eaa1fdc0e181c9037a02ec8ce4111810204cc0884003819a001c001802d022a47d412d83e718650456021800700da000c07a8031006615bc2b281151992127c2018f18822b010c003806d000600cc06681c303920aac12280e501ba127c67290b50256319207ac0310066070c0e480f70cee332424c80f48007017c03680070086070c0e481150006054407b849900de04bc072810b050a0aac04187530e7e0d2c0de8c6520a635720a8cf23000704540668043000e179c2b2863302a2194432984730932127c14282ab01a6000c32d816303ba047c676875b0b69077602f81bd15bd058e0e481c505c201d4084400380be01ec0018cc9023e11720a8c06d022a010c0a8856f0aca050420141518386072406f864f01b904ee00e8eac822b0204021800702760454099807300ea017c01a80830ea61cfc02f9117219e328c2908cf0826702042f386110c6615bc1d68565074604cc171866f097a134c40c8650826715bc2b282451d02058c88a411580be00d404187530e7e41140668007022a04cc76885ab0c0e312c2d98245069504ee0408007008604447918043000e0204088805f006a020c3a99045019a01b42f380f7022a04cc30a805f01061d4c39f824506961d5484687f70c5e093c2e39183066e1c0c4218d630d1e28746a84133827622543b74115806a020403a91171da2181c67e4111803600742f383ad074618cc30885d10c5e04543378111096a152208ac5650746123a088c56f0aca054433740cd80da001c0218d13019a044468b8133046a04546938313010208e40ee4313808604cc11a806d1a260334088856f0aca1b546878313080704ac25e43138086070c0e480df01ba11cc14282ab1986179446a4115808608d409981111a2e01b468980cd00be070c0e4860715ae3b442108c2d021604543f086d501ba31843fb908d1a1e))) (q (q (ReplayFast.packedGroup 6 0x38c3c087ab052a0a5c105827306860cfc0b8817d073e0414053802904620234176911504d9141e16e83c5023a1af41c4850702f2162c8d681df05561caa283c11d05060b748488a730d7a3b7c5dc83b9025e1e043e380b70712142419b8bc70c7e133424083fd172a2e7216ecbdd21220a0a052c66901490a0e08e838902160a0c18a82dd0d7a0f1428385e306820cfc0af82030786257c5398b3f178e0ee42bb81cf0f021eac19b87270c7e17cc2c38bb9016e468c5708afe87871b84841872685bb2f7459e83df0bca1b8417b83d117a20dbc1b681a1044e2b0c07789950f1a1ecc168865d00110a0e08e82dd05060e3635e856e85070b740bc83c3103604745ee8b7f167a0bdc1c68afd076e09d431b81ef158603bc14187690f4e048c34482f48c6f02a405c81df0b122eda1c6cb3d05ee05e41e1881b0712036c54c8bb703de2b0c077838d0c7e1944319881f0d862f1411c80a903be155484d839f205d0e360bc83c301b62edc59e82f703de2b0c07784cd16fe206c1c4881f0d862f1431b80a9024608e43b4876d0ce61e1c3d787d1059e078c168838d15b518de1e186372099207e10b91ac8c6f0e9c81742dd823a0b7435e83c50c6e29cc59f881f15fe02d419b87270c7e264c1c9481f92be256c35e8389066e176c32586450632174431187148c6f0b741e2811d0d7a0e245f7810b066e1c9c2aa855d0b0e18dc375817102fa07f407383e510d218cc8338c6b102d1bae1a183410be60e7c8e786548c6f0b7408e86bd078a1c9c2c385730aba0cdc1c48bef0216192c32283030c6e07f40af80e706ba0f9443486170dae419c07485d1110e24a41dc8c03039d18de35e82e1842e0d0a16ec81b023a2f745bf8a71167a0ee417b82dd15fa02d413a86370302303c5e2878105c215dc3d58ac3052e0f94434868901d2207a31bc389021607f431b85498d82087c1a142dd967a29c41dc895712a62dfc40d8549015223540b8817d05ba0b843758ac291ab0e240858a9903fa18de4ab895301ce0d7433081148a93206c5bf8b3d05ee29c41dc895712a618dc0b8817d05ba1dec3c386eb158603bc1708283132a079c0f180b704e62f442c78189176e413417986df0a66191c32685488dd70f945f9463792ae254c1c4810b153207f4073835d022a09ec319904c85bb057c0c081cf0aee2f1208ecbef023a070c1e1817905ba0c541bd833d040618dc1ed83b104fa1bac2c581df009613440d2819d12a200a2375c31503860f0c1ed817906f60cf42f185f717ba255c375822f06d918de16e8315023a0dec0bc83c3067a070c5f78bd90b16077c85182ab0c6e0ec41ef8bda85bb2f6c84882dc90bf09fc43d468d90be14c216ec11d02f20f0c40d830317b2162c0ef81ef01521424851863f16fa2cec560880b178608e45da80db15f60edc13a82dd05e908e62668575047118ee33a812285bb0a0c3d342cb89361a348d142838f0e03bc0d1c3530aa2079a08ecbef0216068c18a837b05060f6c5f683c50a0e0b7418182cb14e62bfc5e383b9016a123c08e878107621eac13982970c7e190416f8bb885970dec18a83c502160b2a16ec10b15c50b2e0fe83db038a06841a583b105ba0442141c1a317de2f641658bdb02160c541e281fd07be07140d080e70762044431d828285972fbc0d18bd917b60f1418a810b07be0b2c4438883023a0ec413d81fd06f60c541a5835d0c361adc2ed42cb8606042c0fe83b907be0f141bd8315038a0d2c073835d0b46419c1d882270c36197431d82731826085c2ed8573067a1adc0af88db039e0f4446a82ca9827415c1694c0f82be06040e781cd0aee02d457941a383462fde8488bda97cf201c09741a383462f6459d8a6f078a2f9c3c087ab15f602d48d1863f0c820b7c5da4be78a122bec2478bc28727161c2c18be680eb01d41c9873883472f6c1e081a306ea2f640b18bf714dd068e537810b034607f2601c4cd15af02dc81d41a3842e0ee41e0830301ce0d741f2861717b2058c5da8be1099a02dc3c0876d024603a40d1886915ad2fde1dc830310360fa43e6877d17c12fce40b886897df1c6438b8bdc97db42445ee4be987d2126c1dc8a2097cf0ee440c812f091e2baa5f2c3b9025d2f8e2bb81d097c329bc0978bb4974b06ac0dd4b958c5a1c525c9c6b30bc52e261fe8480963b082c1a14ae195c207f2571c11d1e652b860e283dd03420dbc3a5871d04f60ec256fc3c104461b0419f435383821e1c3d78353083d218e37091b281b7036c4314adb869a0fa256bc6fd06320cf254fc6b306812a6611186c106852a5e2cf909a949b417c3c648178206205a525c2d9022928ae10b8268943b042c0fe49d587b2079a082c105228127460e3831720a1265607783d90fc1264e8d189918f561e024c7c0e902212446517812f16510a0e07f828285873e446838f5b0586107a46ac7af0ef522fe0d08334917b415c2e8481781fe00a203ac23d102e01d408843938726205c03b81ec91770e9c1cc83ad108522e618c86a4912b230c46385d082b30c64359815890f711b431e48698b4606b40f6435385920d4c0f148638b12077a3f5c6f10fd5217e2b384ba8dd70f8c38c86f10dd6210e8339165076120ee1e983cf153120d617b82fd15a1206e1e8881a9063085c135481b879e2c4a40cca63025e2e92405cb3b01de) (ReplayFast.packedGroup 6 0xb2e35d870e8587042c0fe88bf009107b6372804c82071a6c37c40498092287207fc64901771ae4391404d8b0e0b7c39386430c924562024c049014e2b5457f804d19aa18dc57d404d8b420c3c41a804915a2042c18683d1014e2b5451083bd037e230c46381c50e2e2fa43e587cd0efa1ed40978cbb07262bac57984670ae213a42758aff009a02a405d8add00ea0c440f682cd01fe040c40b81730126103c28a80550d4e0b420f6cd0b1eb60b0c20f82c10cce198473a8895096a117205dc3e5038a1c5c2d084670ae213ac0d081ed1846103c83f84a30c86192425a87eb0e710136024830f0e2e0714568883507a22fa43e58a21014e2b541de87cd0efa04bc5758cbb15e62bfc1f283930b42119c2b884eb09d21f443b6810b061a06fc46188c7039a07440af854b009a2b7418f8311083e09cc03a83b101760b3407488170246103c26385150e42128205dce3918ba024c0258266809b16841ee837f034238e40f68c2301d2012c02681231e3a3e2426780ba852f1aec38a41db8d761c8a090c7ef0949012641a80a702160c340ed8049147228bc13a83d1044e126c09087cb059a1ebc0748324844f0ddc5378637148904861e88275014e28e41dd8d071a16126c3e587cd0f5e107c1888a450342263c113404983b6042c1868835061e029c05a804916120f4413a812106ea0b34165849b01d21f2c3e887af0eda18ec1674121814e2c2447588ef07ca20d4148807516be039c1ae865d0dae0484074811103622b8c314826e824309d41e880b5077e029c09082cf091e0e4c3d88b590f521aec14b863f0e450a46053863716bd01260ed810b061a0c3c148804907162cea024c323016a20d40858e390bc6206c0d0811120de010402481ba8bc7042c05a83231c72038c2c383bf064e1f343e8877d0e9e123c59780e70cba2cec35d87150e4618fc58f432787d20c8e1bb8b3b0c6e2c4a148c1db05220b3407483d104ea20d419187b1064b1e941674323816a1df466e854b23710b360d981108523076c085830d106a0c8a090c275016a0efc3bd87810f5e1db43d5812302420a4414b867500f6082c62c82cc86470f4413a80b5077e06fc19191b9039a152c66e87cd064a0fa2191c27507ca1dec3c087af0f56178c148899106520c9c685841e83b7029c5b1830f03b60e2c5ed41db94e62cfc05a81bf02160c3441a827507a21eb42c387511906076c61783231c71320e1e88275016a06fc1dd91b9039a152c66e87cd19060c96194832522d20a42641c3d10935076e05a81bf0776029c08587810efa1eac3e68297052218fc3918bdb0d76076c4c88329093526467578c830645076e0248f4903b51eb61e88275016a06fc1dd810b01c630bc71c8323025e2ee2191c3bb06451d4613a80b5077620d42c382df0e4e18fc14b87ad0ea2123c5e386bb17b5150617a89910a81316e62d8b3e99bb0efc0df877d0f521d140e68cdb864e0a42187c30f14391d2603587490b6933663e5849a99af1e4c5334ca388060e9c268486387be218a187cafd14e22f745ec82fd077e06fc0538b610c6e2dfc1888377079e332c28587cb0f9a2edc3be91b90a96107c13a8ca31679089e13a83d105921d14113830f069533561bb8adc99a70c6c2684ccd89d613a418f4ccb879e126a191c77b0f02107c3d58322872301148d0432387220c8c148438f86360ec2198d09114e50b461058330859b0b441c782cc8f771eec3e44cc98d7e1ac43fd4cc78bd21b423ddc7bb07d1330635f871499770ef42bb8167039d1e4e1eb87929973064c2c883591f0e079265ac3e920b20cc23dbc7b706651ab635f85d08d57008400980de8b5b1ab42d686aa85270edc14947fb8cc61fea60cc1070b42415c3358c190caa32be31a84c49833168460c4ca78046005406e4ca38b46041c3368c1899430f3c1f44c9b8d4e3b6264cc5ed0bd20d0a2f2c5990bc9325613e9172991b11b43de4c898be6194a335c6650cd61742640c04900960d0a63ec3c520f531ee59d82cb15f531de2c08e9498eb13bc2b84c7181720b6a636c925125200a2635c3df2275319e134827100e2425a632c0ef0471318e4c88296843f087c630c62904d9317671c8f5b20de0b0473a4b1d82be2c7258fc61f0c5a1a5c2678b1e98b70f545c041d983b2021262cc22704cd31560d6833c989b1e043d5829486c313942c88360989709dc18282ae986719846194c47a072049a5f1c3b917c5310e7d4800d1e8d31060d2903c987b1c5c1ae80e70b46185c6094c398832469c02682ac8c3318643374c358b3e426c39a86610fd530ce33386b68d8f0f04363864b0e4930b627686d90d6622e2202c5910809309e18a836a9847205c8ad4c038782300a60ec6cb067d306623384c4982f166425d4c0f874e0ab2346c5990d19300e11185e9067d2fce30986f897df13c42b84ae38b3e0bcc099909a9497292c1ae487b84f621ea570c6c115b718a438a48d5862a1b841b648698c5a09b240fc22306251e9e138826900e23dd23abcbd90c6f1b841ae45e5a15614c203ac5a307ca01d22f1c0e710d2197407482ce8a0f06240f242dd87720edc510428394de2ed41dc8be684631b0c0c08342823b0f043ab833c814f047414182dd0d7a141c2b783890d7a424457f8a73016a0bf41db895f12b60f1408583370e4e18fc2ac85870726)) (q (ReplayFast.packedGroup 6 0x1ae438b82a5008a01320cac0b307960cc45e390a30c7e15bc35786b90d4e162c18180a716c60ed44ad895f07a20fa43e687a90f6a06542758645177217441138b8106220ccc0af81df01520c960f78c651589089e311838107250656851863f0ade1ae435383cb0b16256c4af8b6315fe0bd405480b903be2ee40af804d066601141888b8081670f2c2b786af0d72428c18180a716c60ed44ad895f021602cc1828aff044e0c3c5c083e90f961f443c3876d03de2b143c98bd30cd60bdc02685d1177218d463880e903290bde1c586e30435089e08580a7060602cc18290a30ade1abc35c858b0e2e256c0e1822707a6306456242278216029c18180b307b608bc1828aff0ade1abc35c90a316c60ed44ad895f07d21f443b681ed0caa2ee43358226816715bc35390a30796162c5b183b5167e0c341e882a707d2077c3e6815f0f6a0ccc18880b317010b361c5870e854b0f6c1178381008a0b3445d911505c9089e1138c708547133c5c5429d8e96086a059d0a30ade0f2c2c587170702070c18682a105360a9c0ef81b5035a02cc19a876706c502ce1c081ad01661c4a148c6d909da14ba141c27507761d12113c27f20c507b61c583cb009a07b410dc6230e2506861c084d0832b1664262416383de0122022c3810c4608dc1378269008a0892059c24b06e102be1e4868080eb0ddc401404986ca424402480af00ea0f245384075821607f402480af0792029c5b0804906ca02bc03a83c906061d5c40d8bd9072a168c39a86d307920ecc175838b16fe0ddc0908bd11f1e14847c54075815e01241e480a716c202bc02483c9016601d40ca8b3c80eb02bc02482a5053a0a8c1778365072a0f241d9807517b102ce02480af07921eb203ac63700ea206c059412186ee1eea059c6370242240c47f80b28243168c39a86d321360c441bb83e90f961f343dc877d06b232ec0c483911d5612942c083f5126e02ce1c585a321361cd430b8661149618a413681b10e2a0e4409040af821607f40598a6f009206840b180b3145e0bdc1b28637015d06860598a70831f086c13440b3821607f41dc80b306ca1c6402480a7038a0f94833818f034223bc58483e116a20f4417b812f0f021df43b687cd07d20dd41ae84cd16be049c31b86d715c601ec03a83dc83430ee40d089110efa1f341dc82831675068617b83d1044e0ee4053875b0b0619d43be87cd07d2068441a8322834318dc0d0811101d21d42113c22716790a0e31b881b06060c9a113c757032b0bdc1e883b916fe0ddc1f487d9176d063e024818f02c6029c5b0418f8092058c59e83650092063c053816305ee206c1dc8b7f0f621f2c3e687af0f721df465d84c31789063e1b280490c6e058c5ec4155877a0552059c10b016607f20aac3251975039e010801b021102ce0aa804905de0d941418a2f0522058c53780af86ca029c51c8227148a296c26683b507a20fa43e8876d0f961ee43d7888511020f940e2871902160bac1c580e706ba0cc4533865d0da61b5c53187c9031206540c7811101d20b6c09282cf016602bc0ec8273084e0ff41d884e3063e3f1c0088412852318dc537428386ca0f9438c81c520ce055402482ef014e0a0c4778b0907a20ee4148807502c60f845a8812f099a1e043be876d0f9a049c1f4807b06ea0c8c073835d0cc2045410d8c6085070d940aa804905de029c40b881b103220d41918282906b206c1de83e50e320714833838b06ba0cc436b86750efa1f341f4837712062b8c35c8ada903301240b18154902f18dc59d81a1022203a431b83bd02c61d445f0475b87ca1c640e290670eb642123a8c7810eda1d445da47b78dbe432a0aac10b03fa29c40538b6106ca1eb40aa44c38b020f542d183e5038a1c64073835d0cba1b4c3e48189022203a41678273076233342614155877a0f9438c81c520ce168c17780a717b2039c1ae86d70dba19743698b3d16fe0f441bb83e90f961f343d787b90efa1f2465d812f03122f145db81110b0203a4167827307620c7c0aa8ccd1e9642548e087ee8f630ddc1f447ad8eae0d923d2c66d0e411d6e3228c3c8ea302dc16d43dd8436099a1b2c04907ba2f6c5ee80a716c629cc1b2877b0f0e1d445c0830f06ee1d6a3a8c30504ee08bc2018381117e03a456283d30ea10d961e480a716c60ef465d812f178e0d945dc475b814e2d8c1de877d0f9a0c0c1f4475183ce078c2c881890eb50d96327836486470c8c5be473995861e4c5e84721860a08bc1ed906c87c328e405b8b50820f0f8408391be8dcb007c00880de87530ea478642db85f60b6a33ac3bd197620621eeca1d167e0f7462d8049014e29cc5c08b6307720ddc17b83e90f9a1df40978bb909d62f7231dc31106ee32d22f1c37716fd0f760248bdd14e62cfc27583dd177113ae1e481628937417465d43dd85ee0ee41ee849a866b0e0428c824b0669126e05b812f099a1e043b6812301d206848ad43938e961c4a1c8c4b522b50cd637387128663160c566432582ce1eda161c04101bd0126024909105862bfa191c37716bd0c3e1e78b8085bf026c0dd42c380920b0c19842d181fe0452161c10b03fa0b0c5fb804885870b0c1c5804921220b4207fc58701fd0b46024830f014e0cd40c48b8116c60ddc1e7849b0f961f343dc877d0f92123c36982cb178d0b36134839104dd) (ReplayFast.packedGroup 6 0x3d847788eb7059e3e3a067c0cf00510c5e18b912887af16dc20443cd808e1052007c00f001a04221ddc20504cd0ec6802901b0876385a1c9c5f108210e4605c80b514150d661c28a2a861f080c104830e86af156425d4327842e2432187c5cf0b7a307216dcf61069a3bc2167c609213d0b062b384c480b70e0c04a862300b50a9e2ab86a4854732ec14dd1130f25039e1ec81c101cd0a4635886ac847b119c06984d71ef508d62c1859f05b21c8c8428485072a199c84d41db8b06076a10dc0bd0c8231342e3417785e6167c0bb864305b1075e1e98ac482ef013416883950e6905be05e86410a8105ae3c98b5a82c715bc82490a28267160c242872681cf1e1c3dc841f03c60b041ab40db845e03f417140b38bce17bc38640458606011202dc23704dd0116053816301b602cc0b78049026615bc85185ef038601142cf858b2122042c191816b0e6a1cc41d083cd0cc2199c0738177101615bc85185ef0b160f2c31f81cb036e06cc0dc81df1cc639ec05480f500b631ec27984f70f8630e473b417782c6202c73a40e7896e18c4073416b8bde162c1e581cb0d361b3c279817b03be03d40bb81b30372075c405805b9cc6399c7358e7b1bae053401d805b02d61dcc3aa8085084e111436a8e7683af08d4771910104d505de3d386130c5e0bdc04d823d037505be022859f0092070c38c83df0e6a426c378866102660f2c2c59067182502ce053813301b601140bb9091009215bc85185ef0796070c022871902160c3427580b3054e0a6c0b78087036e06b40da86cf0ac21a7c1d883df064601242b7869d214617bc2c58163038601142cf87310c6214cc256845b0c5e2b045e78b7d03260d620bbc049026615bc85185ef01b60114085869b0d9e1f8c0b7c17b016504ee2fb86cc8267036c5ec40e781ce0c9c2e840db808a424406d4121870208bc40a840281b7036c0538045009205bc2c5856f21461ae43578121061e0e2c1f0810b008a01240e18163027605bc38c862303ae05dc2cf813283af01240e180450e3239d473e859f0e62415c33085af0ba239c41a788fe82771c64073859f05e604ce39890570265048635786b90b160f2c37086dd0e0a1c0c63380f503be06d48dd826f0c8a04ec7ba40db82de058c1c88121061e2dfc1c580db1cea39f41a783511ce2399c03b821b212d036e02281210216058c2cf873507420e54398804902de0e441878661096e197417980e716fe0e2c59e83d512ae0f8431686290ba2075c148853507ba1e343b687b3059e09d457e80db0ca20a8c159416f808a4244024810b061a0f1c0b181c3008a1c641dd816f0b3e0bcc330817705b60c9426842db82c60e420bbc8a701de235a0b7c3930776029c18784c305b60e2c024810b061a0f1c0e180450e3213ac192858b0ade428c32280b30d5e0a9c14d816f02ee026438983b10c5a188c39784e3027645cc82b8c6d0052133447588ff06ee3a0a16dc39307760e2c053810b061a0c3c0b18049008a255c5bf8b3d07aa1c4c316825704c618a41eb82eb0b360e842a4819f0cc20b6a2a4c70f053206ec86581d70da10b6e1e38189035a069c06d865105b60ad43b480d501921e1c01481e3114d0f5e1c5839302c60c3c389862904ae18b459e83bb0092042c18683c7008a1c641ee859f0cc21e3439a876d07420b6c06d846702de075c1eb44d18b1615bc35788bc898701141dd810b02c61984179859f096e039c1c9838b061a0c3c02481c30e32130c31682570c5213442c59057015e1742268c0450216058c2cf873507420bcc0738049078e255c59e85d1052214d41ee878d0eda075c06d82db8ca20ad4151c0a902460b6c15141d78386075c318870e85230a4402144c387260f861c5871287bb1ce45bf43d7878e070c2c480db08ce05ec5f740438032010a1ddc0450ffe0e4e085830d061e012402286d70dba04841c583c7064a15bc8518645016604ec38182a1036a3dd41364121808a1b7c187816316fe2f440908193158504861878b7f0da6029c09040b3878e162c05990a287232cf40778ac286cb178c5b04363870e1522090cb61167a0f441da812086b33bdc77a8e2d1df619dc77c4335879e048200cc01f00320422199d0570d4215c2193c13b00460422192c64b0d721c92187c86300890bde1348267013618ba152c32b06523ae214ec31107ae32e213fc5830a1d08e60ce8cd284671b0c3fe41838b0a0f1c06a8182844f02dc623812e83db03bc20341558d4e05520cac31102a901160228bda81670a9c0ef40458092029c5b1895f12b602cc1ba837717022f742b790a30d721abc0228645053a1742022c3cb06622f1c851863f0ade1ae4181895b12be029c0858aff032a2cfc18683d1008a01345dc80b90649065657f83cb06622f1c851863f0ade1ae4181895b12be08bc1ed81ed0caa2ee4319827f01720bb407481ef158a0f4c11c40b38606029c5b183b512b6257c0248bdd079615bc85186a70d721abc0598195167e0a9427582770c8a2ee42e884cd0c4608cc113830f17020fa431d87d104161db4156826b01521b22152c3cb06622f1c851863f0ade1abc35c86a70b160c0c0538b63076a256c4af82a5061e2e041f483110f961f343c387b50f8a0ccc0af81df01520e2c0f78ac50f262f4c33582f71f223e3c026867f09ee12045dc42a58d5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fc29c881c8113113c89640839a72020c69a891101822fe40448d3d04ae184c3088d0d1a9226443d187e71ea234ea044c0c10c3e022413740838182020c1378d3d011316743428d40810703045fc8d39085e338c12b8d0d0106184404440839a1a338c0418089a2d63512041c71d0e3219bc15c808280ff096403f8ce3011232aa048c80506e6091a044c0c117f2095c69e808900ba34e489a8d3901822fe412b8d3d0112180c08d8d4701220a848738d408237203c69d40919a7246ec643802f012234ea044c44f1a7501fe12c8257018208b43d0808919ee017476587a306e601fc6ab80331176021203fc25719ee3b2c3d183730da6244403f856506421de203fc25719ee017414f8c45005a01fc086811b18e6361c25a861c811308b412c87a10bfe16740448cfb194a175447e862110021cfc2458cea91fb10ec675459d8e3a1c5c2ce408980ba022482288010f460dcc2ff877906421fb440e8085000a439c2e9802b044a0a8414f8c488fdb113c21d8d6c8f43095c0608c0d17e22fac60087ed086e30223cdc71d0e2e19c4608859d8542322215ec59d1811091e2238246845b096412b83ab074a0dac06082bd1222230c3cd890d0f4230345f8822d17f91e8648687a111f9243638d8719196e32fc6588cad121a1c0428d842321c2217a3d0c34d0f421f4c8a78d708f431c6c38c87a10f460d1c1b990c3010a146c01987011ac923f667b842599d6036467342bd81821e6c12c82570bf60af467b8bf1194a33ac21d88fd084a1d4a47ec43b000a0214614802f053e31fc8dd8d01227a2004212c73f1cde33ca15ec5fb01821e6c12c8257057a185c6d88c1b197e35fc21d914f0f4641141b98801000a021489e8c53005e372c14f91bb193d0af612c825707560e941b582bd069a109229cc44f1ad9109665b867919790af638c8717170d09661d583a506d603041d785630ad2080c13785ed04b223f42fd86230c220b9429c84251a9234146988cbf1b920d3415e44258f360e941d5836b131e1094505c3af074a0b9468a8ceb1af20d3c15ec2bd162910961d783a505ca1c642128ca506a214945bd442581120d3c3d187e7084a32f458a82bd1951263e1d783a505ca0eac1b58d0d19c632ac69c8d4506aa1494505490b869e1c5c5c148fd84060eac1d2836b018209bc2f682590e3a1c6c48885d107560e941b588fd17f2338c6558d3b1a72263c69a48fd8ac615a429c890b194a33ac6798d050a3e0d4447e490b9186242c65f8cb30d3232c2485c719069a242a4c7c033012123ae38c891c9187230c6048d6d085e354a461c8c317fa10e46a648c38856111460042598e3a1c6c2b187190c261c048e185d08183090c12a82590182263c0d888c307560e941b5871b0ac61c642b485310e02185c50e88eb1a29287621b8a1c9323338c6a2899121bd230e0d8898f0182096412a824304ba158c2b48539121a0eac1d2836b084e27544618d6d234a34e46758cb11afe0d34291909f16f2323c2868710943b347433e8d9e94170af458848c3886e10cc68e8687118527564ea842d086e354a4eacd6d088635324c7c1b104ba090c67b82591a7a32dc6b8860f036a365c8908c96818309741218259131e03048228d3d19ee27540d88cb693ab1f4c6b8498f848609540608691131d264669c806b19c5263e670873f1d523452060c25904aa090c12e82031002263c6908ce11a1a26446988d1d0c0644f4696871d0182344487387ef1a4a185c2468d290cf634624c8cd1d0d3234524c7c69104ba096449bc3e71a79244638e871b04060fd42fc85d0921b18043018cea91ff1a4c67748eb8cfa35e246ac6931b1d230e6cd848d1b0522fe45f867d18f122fe39f904521a233fc8298cea917b33cc68e90d118dd22ee6b88d57085e3032453c5d90bae3582031c60f00c6411c00348818bea1dca42fc5d9085a41f241ac6030c411096034852508490616381818481cf0f4c1da831107d2039c3e5481f878a15fc83d479f88ce429a3b0c0370512030c0f487630b561e5c8bf41e980c6030c3b0879e827304e40f480428a5314a481a481b805a44e240cc60f1d31205e7e8842b1f8d1ec601f84f506561ec48c148158e7e1092405c32b1ff1200e3458fdc8ffb3f4c7e284451bf91f8e02289fc8fb307745b4449b89360fa23e8cf2f08563cc23e4c15f0a291f0e2b385590a1d1eee2c98ee28f7315ec28787b58abe16a23d9c147027e12923d8ce970b591eb62be90ed0b511dce2bd904085a3076c1ae864305a11cce1f187328eaf199c2cf84ba8e571924362872a8ea30ef40e7473986fa2352397c38b172916162c29188864b0f24192423986fe08e2378c10119291996332885e875b0eb4001863f07360aca018c03103d5142e1df850a8dab17a440f46cd87a20f3c58c46c99c0e10fc70e46ad877e0742350c1a9218108c61c482308d3f00440068ba4862f05c418b46819f3237c42178fa08cff17d420c467781de275231ec5990a610b062af82c085030a0431e45498a82381c2a48e1c8ceb0f14395433f873e0e5419f4609803e004407045e3888e3fca2d1c3b903a115062a08ffb085e40322b0c5411c0e15262168e0e8a8310ec2238fea89a332047bf431789de0c5a261c28b051239521abc55506ad0eee10183ba896f02dc5034409882a004c2e843dd9f76) (ReplayFast.packedGroup 6 0x35a4000823f1a2a09146b8802b0e3a1c5c08c8c3b0d0e35d42f984990ca100b60028001047e01cc0028001048a35c2015c00501823002002c0c1000a0004120823f01122fe2002c001047e09140028d21048224da002c001047e1c7438d8601087600141fa85f91ce6050c38e871721ce00ac016867d1b1e015c6da402d8e3a1c5c69280571a3100ae349867b1a51001606c802b1ac2000411f8d110876180402f84210fd21d7404280050d0e00bc61b8d5b19160cec07a402b8876180402f90e3226d0006060802b00962fc4212804b19d6012c000825319c200ac47f804b000200ac1298ce101822fc4679843b122217ec1d783a5009e00b40178c2918fe124c0438d01101e200439f87291ea239bc28d8d05194a185c1af82e5027222fa027c04b000200ac1298ce101822fc4029804f021604640898c2918be124c7bf82ab0915013e02580010056094c67080c117e233cc488868f1a0a185c33e8cfe809700041c580c10056012c0278801208a01741a4873f1812300438c806b086e43fc40c8e351835017681a8c00809f012c060804f17fa17e4000825317ea00ac301871d0e2e01748738c110d2619442488c0480bb012c060804f17fa00041298bf50056109c3498687180a062c608404f809600ac30180c10579012e015804b009e10ec02e8416809f012c82288010f460dcc3ce87f700560004129807f009e01b44538539106901b638d8717067217dc36884f300da1a44688406d8bb2111c885404f8106013c348806c8107180c04880831a2902460c584270c41020e3438d7480ff35a4039c6931a29012e01587ed0095013e2eb8d7c809700ac000825300961a44301805d1a2217640488620809700ac00082530096013c02e8d15226e34b486b806d8bf21c6c38b83390da2143464284ab1a39013e02e88010e7e451c68a404b80ba00ac86f804b11aa012c015891100ba000430b804f21ae206c03680730d0e182c03f808301ea1a4c61f40838d26362a03fc5f90e3a1c5c19c82171b72313c24f865880e700ac02e804b226a013a036c7991b25013e3498d688097017486f802b21a2012c400804f00da12d4634406d8056017489a804a809f45246bc404b80ba437c48885f90056000412d825301821c7438d87170d0e012c30b8db51af212446cf8659101e20c46e287050275012e34390d10bf21c7438b804b00ae02fa025c91100a6017430e90b9096a13cc45e874718d100ae025802b0002096c0608c0d19ee094c690871b0e32013c6c3811f00da1a0c6d48d71218a445c1a48033005a00bc4068d57188a325c6d880a106aa1ddc65b406d8002096c1298d2119ee012c027856d0ac612f2027cd7122d642d40278da88097000412d80c1181a04b46b8402b87160006060807f0106000408d822d04de33dc015804b0e25013e25a8c72809735c4096804b1aae244430b8da902ea080c38e83f51ae21b8c3a5805d009e01b4639807302a6065a027d0ef192d012e0ba80c107f600cc45d804b1b2e44b43aa87f7009e36942ee8247029e46ec64b404f8e3a1c5c1508659237611cc8ab8c96809703041fd88bb009616746d2404b9b5a17840ba839d0756091c02581ad0681012e31f8dad07f615b42ad8569044a013c0258c970a2e3114254832d09f611ec5a642478066017414f8c4508f6431c3ba417580ba030438d87190b6e17e46ab80331ae222ec30781750fae0d24380851b0ebe365a0bac033215900ae11680010056244467b80c11ae222ec12c871b0e321bdc37c851b0692091a015c11b000208b467b80c104de01fc38c82590c2e35c46d4802b0df60d24862812d8872365a015c51b1b2e10e43af806d005600cc016802f18e6355c6228c9700e60a7c096817520dd0966000822d19ee020c1d283ab06da242c6d8422d8236020c12b822d0c46184c312861104b21c5c5cf425987560e941b68259141635fa12cc3ab074a0db421c8da1121633ca116c2030bda095c08d80830e3a1c6c48885d1045a0f9c68a422d8e2e08b421791ed0e322592123c49d103108b61f38d108237000404180c1181a095c044c3e717e90006060800101122fc45fe8c0110be10b4035913481130004060861f04de022402f860d0876180408d81438876017c89a4089800202246a6411ba1ce16746ad4089888e17640198ceb106a20141b980891ad9000604180c10c3e09bc08d822d0286000412385d50bae16746dc4247805a333a0a1c1430a1a17fa000c0c10c3e09bc00089110e2e17542eb8c4f1b720a7c24f83d68003020c060861f04de046c1168143000210ec8a58834800310ec4888cf3048e00b4614829f0aca46ec680880f1002201439f83731ea20004682810b0c2e33fc829867b18be33bc24984d0848f122c66782a10bae46ec6804143828631fc017859d0915050e21d805f1222050c891843b005e324c6488699193e185c33d8c9c828710ec488805304b200bc1238c9302860a7c24986991efe327c62b861700da32722ffc43b122217ec2fc80530c3e030438d8717083246943688461042e0cec249849109be091c2458cd105720c32245ccfb0baa333a12cc43b2249091e016802f184108b608d80c10c3e09bc0418bf10182244460484370d32306c30b879b1829046e0608c010106030430f826f122216746758d7500ba17543388d790c2e)) (q (ReplayFast.packedGroup 6 0x3b3c1a6804b06520de2061c3f51e6e3fb47b681b1036a3bf40ba8ec281830fd421584371f3a09240d88f731e0606d43078521213e3b2204fc3f504c60974128809f08563d7430781b11dd614840da909f1d61027e1fa8f971e4206c477681b51d66053403c832922f244c2032c00500ae01942158443087a401c13182651f420f9c7e84065800a015c04f83f504c6099403283e71f2e10c47cc409f87ea027c7f684491fd1027e21b84311fe901961fa881708623f1201cc5930b5100de1a68038800b0fd408d800500ae0304132803704c60f9c06c406383623c3a01bcfc908523f6a002c11b00ae0fd4002803704ba0944132809f026a3f247b58fe11e6a0194031806b0f1e3a1482290df018504d61f3809e818712d47f1409f80ae00dc132825104c6046c7c78f61013e1e3c822903503620b6a04fc3f500ae00dc1318f9b04ba3c9401f80051f7217741328f8f0b76173400380790426460c10a82851d6e38fc7de8321027a329c851817b0da10196145800680c70a2c0314037806e046c00283f5085a1a147fe403983623c0201bc065029e0fd409a80050236015c7fd90290bba00dc7db825f04aa09247ef8f531f0a00fc30780390d6a1e3c822917700e706c47894039802a0fdc1fc8023050a0a3c72c80e1092e15c42588673205500de002868b2051001602b84270c7e050c01b813d0932001201bc22503161254239863f0286015c1fb83f507f2065c2b88039096240ac72e826304ba09447dd8f55006e12cc74f4065828a015a01bc0370512030c3b187970d6a001c2d581e91ee100e602b814507ee062c24a83f90c7e050c02b8225032e15c4239811b07d601cc2cf85950b3212cc2d0822d1cb23a7401c8065013e08fc78981b51dae05341208fb7021e0afc41087428483046c02b83eb04aa09247a98f8503fe0b1c3a4423f8362015a116c0570cba046c131825d04a2099417389570c9e06c40da822d0ece15bc0fe422d845a08fc7708241051222d417d882e8483397c2928e2e847f211c18088c0845b014c1ee41978b9216ec38b839d075e00046cb865304c60ab2039c05707ea3fec725807304c609741288f9b1e763dc43b08196844b062c24a811b00ae0fd42168073044a3e6c12f825504923f2479d8f7109623ffc2598e8b058e16d43ce908d0c0a06d47634225892a046c216807307ea19f42588ffe832f12cc745418b80ae051431f8143084e00120a7c3f513aa365a002c5bb000a053a0a1c05707ea04d413180028237015c08d8f77049a3f4c12481428237015c08d81b91fa5046e08d8f4100ae0f9c7d18263201a06c40da8f071d9a05d68a78153a08e18120a7c0ab09c504e60d88f0682370fd47f5805704ba403421f9005028a109c02b83f51fd60974806843f200a09547d18d6d1ad602ac271867d0d0e404480784b1092a415a06ccfaf08523e6a060c0c11fe610b480d40c1886610a47fd40578b760fd408d812d0b86109c31780c100ae04e43848381070e240c477895f12ae022406c856f128a24ec0a7870706b9053e44382a3115504e609c811b07ea3f4c2178fc880af046c0a7842f01820fd409c80f500ae0f9c7cd4057828e015a0a7c13900ae030407a814702870f9c7d1413982360fd421c81390ffa111402b80c107ea03d41f381471f2d04e61fa811b025a109c2dd85c3029504b62a08439089e11147f6411f885610dc70440d98d76050a02bc05701b1046e06084270b8616ec1fa8139025a158406c8e1d0c5e1c0c08d814f1c46383c2e485c30b76138c328811f1c3e252c2928ddf02ea19cc710866f0612054a0bac027003a0d7443181aa823704e42dd85c3084e04b41fa85611c3a18bc35e86bb0e12380408d80c1004e005407a893b11de0ff449484eb044a379c1948dd903ea061a096c1390236030421385c30b7610ac2218e110c5e1c0c0ba86bb023e04b20bac0c112ad054e3458df282870fd41fc827e82430c2407e8120827717242e185bb004e007400a856f030e0e2c19b8c7d078a161c1e184e30caa40c484b90168273030408d813901b204ec0a1814f89ae03d20a1c93b07fa24a209dc3f501820fe409d4139823610ac70a80c107ea0fe409c813b8a1e160c4ab4139823613d4060893a825b251429d893a823f0fe4849411b87ea046c6f680c101ea0bfc17c895f118e40c446d411b87ea381c02b80c1028e03d2044c59f011103d6022884c81830fd446180c100ae03d4215843917f602aa08cc4431c2103d6060805707ea230c07a8bff015503d6060805707ea230c8f280aa81830fd446180c101b202ae1fb83f9015503661fa80d91c0e383c2148e1681b30fd406c843508823faa06cc3f51fe610bc80240c187ea479460340bf8b2a2022055c5a70b4a15c2039c3f500e5015e02b83f50156380c2188e04815710f42158e0c80af111402b409189b6116a044c3f90155020e05b8ddc80ff0fd4316809b08bd01ce6a98d5120ad01b642680a711dd017638c859720ad015e1fa844b08723fa2029cfbf0a4a3bc2027c5b70b7e1952025c3290076085403c85df1fda1234809402d8a223d64289402b8dc614ba002c71d0e2e1942000c02b000a000412280c1180214e46b8402b805600b40028d69000208fc68a82451ae21c7438d87170d0e19f46ba8d790be619442d784d709a620fa015c02d000a) (ReplayFast.packedGroup 6 0x1c0c7f3434f87f211940fd84830b2e0b94175909b0e6a19741a78377107223ec4ca9091119d0d3e04f84c705ca0dd42de82050026080c3c4878d0efa1d3c24681db0d76109414b863f172a06d430f8421069d120e23281fb07f21c5c00980250406008442b84831fce13ac1e486bb01be419c0c38489126602dc4484489983e0ca4612448389160dd4102820906d60db40d884758afe172c2de8205040609b4381872303ba1952232c3f90afe449c0fd83950662173c012847509e215fc842863f07461c5c2e585bd0026081c1018021098e16942b884650912037c32a82ad0926123c3c087c709060c141bb88fb10722654467448385ca224449f857710ae24cc05b848289271e243be848f891a0b9449f8cbb112111d62bf8395210a0cc41ba82050b2616a42428475091b0ddc4378cbb11f111d61028375090a1e043a7847509170ddc48444858352146223ac4c70c7e0dd436f83a70e26197430f853503620eec210c2ef0d2d0fe62bf842111ce12142c985a9098e07dc43581f303f620dc23a87810eda07744718303016e048c47a919b07f1121647481f303ee225c242877b0f0e1e4c47082e511e91216435842111ce11d60fd8837091e2f9423a442188420dd4102801304120cc48db8425072a0ecc1e4886b02be22dc0f981fb035a225c41b87bb06d602d447488e10536073223cc6bb2081108621081f3112d10860fb81fb10d620dc1e983b9084222dc27588e308ef0c0c5f34475916e13ac47144258afe076c35d85150e2a144c07b87b4884307cc0fd8897106e0f4c17e850b03ba238a20bc59b0f6d1026194852886f30ca41bc860487f3225c07788cc8213006c0108109212222421fbc889016a23221fac37705390fae37783a6832b0ddc0ca43dd817202dc5134231823e380a00bc017001a037a02cc59900b102fe05f87db04610f6675b8ea30a423aca1ebc4d71d550f0e0c481e2877f17a484443af8dde1ba4112414f8dbe1abc1a883a6823709dc08d830705c641940a782ac874f166c39843a58afe0dce26c912686bf165c2bf8735045a426a00ac57702ce00521a8c6670cc208921a7c6130c5e1c1c133433b86a20d347b243399de60d3c772432d808a2122180d0ab21250b9e1e480af064a42143228224845b185c842863304590b9637084b885c3102c06b84a285a7164c15b42d1833a069406342c78b3e11b433084c0800b001416842bf800a1022099c005026505de0028176846b001411a4291800a0a42026c00500990af6002866a855700143fd42a1800a332214fc00518650a3e0028ae284ff001461a4105800a0412137c0051085096600287ea822b001408a4253800a1d2a0b9c00502e5093600286b6848f00148134245800a1fd2120c0051e1508fe0028484845b00141694225800a1742014c005005107b62cd86df0e6107a6023841283bf017c21c9150832f0a0c3e6418b902a1e3a0bdc14101c505d638d871917e505be00282b3055e028484e40cf874e0e6419e40c7800a031c067414f800a17cc2d741438286053c72884751c95053e23c847b1fe5050e80e8e5b08ee3ff209dc4db08c5046e13b830705d102262cb873080bb0a3c1448fb2800b01740024049877e05ba013ca4d03cd008e1f282ea803b0f640f6401599761e142804005800a221c02281f5109900164a8838b12a2257c4ab81cb0112005435e83c5000a0f0c4814015804e00541fa83f9030e1aec13f400592ae072c024884d011200741e7895112be0ee40028c7d0ae6073c3be87cd07d20be484888da803b25444af85c90b76009c00e801507ea008c1f3837711de025435e8181066e31f43978587122604ec636865509920c2c340408983960124426895112be255c044811b12060ddc47781358d7a0f1419b8c7d068615542c382170dd5046e4af886312a102260028ebd03e222ac1e9808912061b84257908318d63b04165894518fa163c49d852511de07948898cba811322ac0028027003a0d2408d8ea5011206aa08dc189032605444a240f58b1203440ef40d98b160504061c3cb03bd02466f88ded08ea37d203fc58718f901b61e28340800b001448983f907ea01b42c2895703ea213403f80a70b761734367856e80db255c443815f018624ec0b3800512260fd403680970121030e1fa83f90b061442060c38705c102fe361876e815b0f7c39c40ab8afe449a02ec0ab0b2a00741fb802300ba136425e80ad212207cc08440ad80ba13642ca85a90afe25aa055c595000a17242e183f707ea137425e80bf01fa19bc04f813108b6245a04fc57f21e10176002809f0b4e02ac02e801d038a030444e883f01de2344848891c8157001404f80ab0386007405580c1015a20fa060c1470282020202ec05d123902b643a83b9098e1354487830315ae04ba055c8eb0155027e1fb8595097a02fc002801d004607ec0f981090cda2472032c6d10e29014e0298fa280af164c298404b9f4e3c841478e3a800b015c0dc8065000a015c1fa804b013e097412887d1015a34dc69c8145015603d2056c5bb0b86027c21383f508563d9c0d88ef50a4206d475d814d0f823f3c0608771015a43e47e640c18c1e01ac40a409f87ea027c21584371f95027e1fa8fd508863f12025c3f507ce027c060804b1f4a110c7cb404b84aa092406184431e863de40d881b51e12))) (q (q (ReplayFast.packedGroup 6 0x214484882f310660a84024882c85eb0f4c447888b0afe027c40f82e510da21c41da837709ba2094181909105e60fa443382a10f9a21843d480b90c820bd21afc4c7224d0d461d1839b053d04be09783a503e622c2199c57f0b510c1e266808387da0fc45f285790105004e1838012825f0e940fd81f710aa223c1dc83d312d216541b981dd2122155c49888df025e03bc3bd8787132a078c4a481890a610cb605389fc80db0c54036405d8986017218dc30508050c4e31182170f060c6c189827b0d6604fa05dc57f05ce0b1405d8410858b15fc17390850e460e541e285f50dfe0b12173c49107250b461cf9068827b18cc6574041827a01040fb8f46823717bc31a813e8027004c08d42b580260ad215fc01305a10af600983508557004c1d7422d802608b2150c01305cd053e009814e853f004c1af416f802605ba063c013018d001600980048523004c1994133802604ca0bbc01302ed08d60098234851f004c148404d8026013213fc0130579096600982aa84a7004c150424d80260a7a122c013051d08fe009827e820b004c08242258026096208ac01302290826009825282e7004c0b9420780260932101c013048907e600987ee828f004c11f413f80260892014c013005104261b38726803713e401d83f88027004c1c581f91299004e00982bf003501d61e286ce80430ed403a40138b9616f409f80130ca207744a940138036004c0fd895a8027167c00d8137028e196c01085bd0026105420c810907ee253209fc207003604fc10183d70b0e254a101c2070406254a103c021003616f400984dd1ed204fc755832d08290086210801b00421ecc101c01b027e080c0fc84648407081c101820888cb428c49284652122256a232c5cb0b8a16f42e788d71106012444a41f983f6006a010c01b12a607e401044218036051c00d830b003604fc2e585bd08421952212c0bd1326171a210c5cb0b7a443c2c38652865b0fdc20c4025826e130200dc32d003607dc010401b80360092015c4e70b3200aa030c14d00c21cea1fcc14d03310e3e308908e848f13a43cf423b8c523302114c4450451046e1ed827705c608ec38b83c90236091c0e3838e82370f2438b83db04ee0eb47c0811a80bb017471e433b876a0cea170c58905c1047e21c811e81b70f6c06d40398af600e21fbc57b06e50eee1c1848486db160c23c43558af639821a9c5870e5506162f48184869f0004662434b87aa0d4a19dc3cf0c75036e18480da866b0ed419a431b8bce1b52119c38904650c3e1e4875a84ff0f7c13f413b812e04ea15ac59b075e1cd2143c4e70c79067618d819d203101d61e980750f2500964248025109d08261e482b4840b0ddc285410d836609b200dc01b02160cb200dc1f70035039671e86891c81006e0128963212207cc085802501ca13ac186801a81cb042c0128889021a039446e88ad1256074607781c5899a041e56b8be4804b207c01240e5840e080c177833b07920ab206ec3b90af2073a010c961004200944b383890412080c36f82eb072a315429a40ad89ca0052010c021004a2582010c94712ce223410280e50782008445783d30b220774083877b0f0e1e4c0f28907031202b406e4107925e15e41dc85cb0b7a081c10181d10152194415a40e592ce232c4a3888d12c20b9448381dd125e171c3bd87870f2607cc45740dd840a0824101837b184e0e5419e8181061d020617883e88043071438c83e520cd006e04083850216004c010833901ba020408381b70366006c1ba85c5040a173c10188c9120a23c41fb8889076e0bf41e78ccb062230ac6188e311c6e389c6178e2b0a161f341aa81670e8a24ac721893d050e160437e84e71c8225342c980e50a210ce60fb8044820f0dfc040c5c50b7a0814101808105ed030e2c580c2810344bc1dd834f036a06c419d8107040a080c196802505ca0d0c40f87030102241a083c1070e060ce219dc30305fe20aa19cc3390606215a19cc20506e2020448441078b96171410285cf0412080c1a1870f004a259c2b781fd0696041c38083390cde146c47a833b1f263c741978eae86770a9410282031e2e3b6c79482cf1d4d0ce617c82ff11650206040833b06723ba219dc35506763d6a040cf9506763bca00dc013003600840e180dd01010d3e1c582bf812a0eea012c2bf03f6009442981f703e6223445783d306060d3c1da83e906ee241c1728966869f1f343be8be503ba24ba15fc8f3004b07dc01240df83b61aec2488514804b0e2c0f9802510b607ec413810d069e15fc2e585c50b7a173c0ee8373113e226c15f80b7021239141fe88a2804b07ec2bf81f3069e0fe42e585c50b7a004c01285cf0716037c41181dd06e6210415f883d0212061c422816707fa3aea086c0130042037427586aa81bf0fe42bf81f3069e0e2c1e983b503f607741b980df021211dc1da891f0606126a084c5cb0b7a0cc40ed83c90ca9037e2e285cf0b9616f415f80130042037c1e9820910ee21cc18183e90f961e1c084836d10fe16444ca879303ca219443781890341042638982cb10fa0ff47c48e450212098c73f810d1bf50db636f8890869f0dd41fc857f040a080c1a7885b06da0e54198872711461a9c1bb8899090a229427280150a76226c04d886886db0dd41bb8899041208141b6836b03620814101826d08ea) (ReplayFast.packedGroup 6 0x120e8b0848280e301c40d8848a8907166425f8f5f2156120a24ec49d0a69035606a863c894f18cc308866e806b000c01a849f8c7e1f5224ec4ed0df1126e10b80cf819e416a097c599025d1266379853489271c5422c849308c1122638984890e29125e24b84f509ee06d476a44979ff206d427c8ec4892b184460b4493808e19fa247c5b722b912366ed82b089173dd429a4065a16e0192244c5f701b1121609e86508907470433744798c62331a23bc44f08863812153c2eb073e07b436f82a687db0f242c182b50e4e19140a383eb8cce0faa1bec37d057903261f680c8854f0c9415383448193032429a447588060cda1d3c2ab074d063e314818e88cb3adc27d8f9a88430f242ab84ed0e4e0c3c842441f808e42ba20cc3b912f9071e0e38c7488233e0c1a68fda863b118422d85eb0831035e60b845b063a1182064c1a7033e032406b426d84da469c22f43ed8b161b8c15043af8aae45b21d2c64d0c8e04fa0dec4a3037a129a1bec38715bd0d2e277863c868f1b8c29a431f89da14ca141c2c10c7903560d382828193032406a430f8c961b3a156cbbb173e0ff45e44283833e00a2137c2ad0562179c6e040998b1602620e8c1db0596190c10441a584121c3a061c0c303ba09ba0d0c3c90661030e06181d121222f52061c1d121222ecc13781d103ee037c26683f3212215fc1b9881f01860c0c5368b9716ba02dc5f281f30f021df41d7876d0f561f1c3e6812707d201ec1bb8b7b04720c3c1cb83c90342038c57c81ad034a1bc4320828300510c3e1989085178218fc5c4420587f61f1424041d183a22ebc0e88bb303a20fcc13780df06062c9c10281f31552207c5a78a59077215fc172834516de0c3407183ed15d230bc1a5420583a20fcc5d7801f176507461a3820501be0c0c1878a69166a074455d430f87e609bc2bf8a6917aa2cd4024830f15ed081606f8303068e0c7c1028a6d1672074455f4205874a0fcc137881f01be0c0c1a3857f05ca0d1418680e307da30bc1be8411145a2c1c56782051621104606180ef038a28dc50f834b14850df61be8a0e868f07dc137401f87960cc400f431f83e609ba14ac32502290a0e240829507f6082c02a426f808a037a0cdc7a9076a0f4413a8cdb0505035606a802881870ee41da8a36813302bc1f183cb03861c5c1c6819b0ade428c35786b9009e0964137800901320c7c30480c283370f2c2b780ff009a1abc0cd40af864a0a84057819b84b21b74399400b83360d1c00544038c96191409f43f387e60c0c06f43f9847604521f9c3f321222f5a1f9cb3701be2f440f98abd01de07dc53581c503ba2ec21f8c6a70a050fbe08d91c4869709d407783d106ee0d2c66c43ed87da02e405b8a1e87db2ba405a8a5887cb1c6c7c043af87a62afa030c3af0f1d0016002806083b300140ec400b800a002a1d7c0050e7505a60028168874b0f4c1e88a8685e302dc178437d950e012453f4367a03a0e4c7f942f181de048c3b4876b0f0e1f146f5867681bf27d41b389f313f2037c4fb857f0689037e4cd897713e627e417289c7079e165c1be89b706ee037c4d483e3230e198c4fb8735022a0bfc07f850b13c1037e4f989f905ca271c1bb8311077206fc1e782f104ea142c1f489e10f961f3420f877d0a9632ec3a889f713d6057c06f809e86fb27cc40f89f686cf07dc4f9435f864a09162cf87350dae09121adc38915310d1617982a0863b17ac15e42b58b36139c2c187170e464214362839507360ad431c909a85eb17d420842e18b06051c39142a7829e0a9c15e4157863a3142070c6e30e1d036637186d9027d020e26b8536800b020c4ae8083129e020c07080d90106255417a8943068a22a4002893902ae0a8c47686bd05c1036604182f512860d14454859107e60fbc36986e101b224021a2c083129e020c4aa835d0dae0f940ab8177048a4244493832511b201244624005810625544a783310792231417f858318fa23b417a8943000a22a401080e0800b020c4aa894f06620f2446282ff0b0631f44768157000a18dc4938901079e081219dc20b06750c1e27688b885eb0bd42cd80830e6a0e9c1cf839507c62364183808312aa1c9c2ab85870d4a249c39281570106255431f8425118a192c15e430781060c1c49c815705ea12bc48083a712aa1a9c0ca824d11d90c1e04182f50b361cd41ca89550662253a111c3c90dde0aac103864b04460d1217ac0830dbe253a097c581025d05ce2c4817285c30e24387417389be070c233859900b20b842b880f901f613bc0144157810605cc442411b812608e4046802881c3218c48040d983261e4c1ad852a8197069c06580d7835a030a065c0cb01ae00a200fc59f0b161c5c0e181770ade428c17982a10d5e1ae408d82bd029e15c4278801f0022055c06180e101b204ac25f4173808a07d4425406d86fa01b2097c4670f7a139c0e481c7025e069c771412f82e600a42078510810707cc0fb81dd010604bc450415588220e4c2fa8722810707dc04181f302aa07dc42e415583e60c1c0fd8828825f020c4988879126a24b42bf8597103e0b9447288f706ee0c44097892305d60e54198872702aa2482097c02107ea0be436990cd11a5020e09782f51126246c264808303f6216217ac12f05ea0d7c48a84c9010607ec42a435f8afe027c1af808309ba)) (q (ReplayFast.packedGroup 6 0x4c0fa82dd0016020c2c383c50e4e0934233859f09ae12ea041c01303460bfc1e9801307d21f2c3e687870efa05ac0d28cbb01060f4c2c382ff08ce167c26b8177178602f4074853701620e6c12382bd0c92103425040bd8f0e1f845998b7704ea02f2058c3530b3e161c29b82c70cce08b415e81470752091a005c01300160f140c6400b8026002c041c59f01fa020a005c013001602c42c382bf09ae117411f40b186ea0f7c2c384d7031a0e5c0de836f0256067c755400b802605dc1e982ff03ea0b741f487cb0f0e004c0058b5b0fc203a40de400b83ea0bfc1e982dd07d20c443e6877d0f961ebc3c383490382075c07487e103ce078c4a08b330aa2056413a819b059205940b080b100ce002a0ebc013037b119c2cf84d70979069666b8a4482d705ac5a341a382ee0c8a0cfc6430c9208920c6c58702e71c9c84285ef047d05662a38591039e299a068c59901a104d65ed8c7d16c5034606881c308ce135c0b981bc810719b4041405b88e6004e0098bb70013004c00481f1155500260098bb9002600240488bb48013004c57582ff076e07d452d8bb500b62ca41f1800923362dc45d680210f262d443c48c7d02b21df42aa857322fa073c12c815f06c5016e57582ff076e09d4431805b16e22eb4010879316a21e2463e86bd066e0e243be87a90ae618fc0e78b1d052500561848014826703ec01440f187120c2c04a819f0d29022e045802881c3136c34640dd82e205f401440bd8f0e068a057c3e3015e15548be87350cc60a52059c4e7097100561bf8ca2801331ac37080090706157c2aa86690cc6055c09f86b901661c8a009c1f50026005453880bd17b903060d9870e817b40c40f880bd095e20ec5ec82eb03da2b0c59e8b7f073e0be40368b61185a0df2036c3b906ee0fa43e587cd0f0e1df403640bda06207c403b8ac317a22cf45bf82f90f2600843c48b610efa143c06e80a902be033a03bc86317b101b665d8bc50182105a00aca7117da2bf40248b3c8027004c00a806d017a01dc5c080f116c62f6c61686bd0712038423a40cf8616033a078c3c917b60c940d08bc7032a1a9c392864501b20b3203bd031054e0fac03b83eb02660a9c81883b903e220ec09a8b3b16be0be436383e90f9a1df428780dd0152057c078407787920dd419186c7042e0c2c04a826706b2425c31780fb00ee12a2078c0f10277198412682bd05560c1a078c3eb0b3203c439840cf842e0e14067413583e220ec190832307722cec14f82f9100e0372099c3c9056a191409940f384f2410a078c6e90446100c43d40bd80da0ee40f88013002a20ec0788b8115fe0bfc024864101b62f6c10d8b3f017a0dd41bb820b01fa09cc5b1809506121af419b8271067e445417440f180b60f4206dc2ff0a1501b600981f514e601b41538a6e818306240f2855101cd01b60fa8a6f00b70bac36f81ed029e0e5438591150e49005635084af17b5004e00981f503e2005402d806d034202445628b81178e2f4c3c982a30f122d8c3be86bd01ba057c0604091864a0f24179835f068a0e7c04882d908421c92048c5570c8a100c38f82950d4901b60f881f5002a016c5e78bdb21222cec1dc81f110760be45608b7d0f2600843c4878716be1df43e5850f01ba0fa4054815f06ea0c2c24d405b8a26016c57a8bd300924244599405b80b62b145c0829b15fd016e848805b16262b4414d8a8880b7012417c8a8115ba00843c98ad50f120e243be80dd02be04d200ac83b142229cc5338a450b3e424451782f9004228e42848a6314de0bcc35e8c7d066e155c31f8015144211d432286d7040d00560108a3914de0e243c987890f52064c13a829304161cbc19f8a510e6a1b4c1b0401383ea07c400a838310c62b140eb8a7317a6036c57f8013064a068459f8bc705f201b43bd87870fc203c4079805b16c61af419b86450349016e0f88ac50b22075c0fa8a7303422f1c036877b0f0e07940c6877f0fe6139419283c90af225640b3830b012a016c150855702ae04fc201827b0e4a30e415986a70282140428180910a7610040ec406d81ba32ec0af806d16c5036e1dc82ff0092190459f80bd04e6036a00ac311179e144c1e48bdb0b3e08fc1ef85b70b721b1c325873502662d7c39281f917861a9c2f484e5002a14ec09d8b988a272f6c1e8d09115f6012459d431183ea29ba14dc29b0b8d0a7e5af8167178508861108028832f0f1414f408187a20ddc1888197010114460c681d88a1f15e42d144fb88da15c2275cff52036111470c42318a9204b411842f18af20bc21b0c53b06c1137e4e180b515b1134e57791b913cd02061db83d1010112ce8488b16826f0c0c5734111826e044213ec27d096501b635e806c89a30f4c55844c3a1222ef225cc5830f9e0ad225bc02b051d12ce1ed8e8e896325c405c8a1a802703f400941d383a60fec3e440bd8b8e02f463144ab817212da254c4db0bc91086357813e87bb03ec84b4207840e22e21c3c3dd12fe02f44d1431389ce10820cfc3870625032e0cf80ca8907179c83542478e36091a0abc6db02ad0c6e13b831a877f1c0c1df4035821600d2073c37701cd066601d8198860312fc2418617060111c61e883d31515053e35c814e850311c4140449f835a0a1a001c003093e0eb21acc695042e0d640da833d062a01c2245c71d1919) (ReplayFast.packedGroup 6 0x1562cf811508da056a00ac01500aa07d404c408ba0622f7202ac0090385005600480150386004a00ac1b303720044004808b012e2e6c00a85e502820ac42478055019e17c408c40558bce052a00ac009002206e40d9808b036e04ac158801502ba04cc02a85f1019f123479c8395152e02c204bc4db0bca0384230812b043a0ac2045c1b3018a086404580d509b604cc2f2408b8372004400487db1736096c08c4011812a004200ac397181d0046008808b0616034c0fa84d70012052407e80990b32033c00a817d17b1005606983ad09ae00541d2809682fb135c23385b700561b8c1a386d1012e1d5c60b81b3094e1c4204bc0d3012e1292067c00917b2022c0fa809909da166436c852e8023022c0fa80c500220262045c30b01a6135c06780c502fa05c404581330291070e1c48bd8812f469404b419987820d6c15e818f86320e2454f416f88aa011c87a412989f20662059c4e70afe1c5c2c98351056a02cc2b8863505560ada00bc017063608e408240178e42005c182822f04320ac479c85e7012609aa00bc0170f4a0f6c1e3827703860f941828721045e2f7c1c0818f04fd005e18d801705520c1411780a106fe099a050c0a102520b0a00bc3050e420c6c117827701fa028400b86e51e8e0b0c0b782191e72179c13540a58dde029210ec5e71e71082e27f8c9b09f9081e38d871d027d047e085811e83cf1c0c39841638afe0a82065c9c906ee26e204cc09903f600240f381f116c22f445388ac301960d945bf829d054600843698bc505f22cf4399838b02c5079e0fd80b082e71aec6df81da8197002403b4099810607ec5ec408383f60022026c1f7009a020a030c1b90e29013603080990186079c1e580cb068e0132064c48b096d020e19c89fc80c305cc0f380c9067207dc04c80c300c227fa028c0510106081c27584411ff5081e22685e283df0a6431840c983ee026406181e701921f8a0f3c1f703ad078e17c89ae825b0e2418c8b92813307dc0eb812d17da04b404c81d9808a27fa0ebc04513f504b60fb812d03b2075c1c6832c83b304b45af80a713f5075e02289b8825b07bc0964085884e0212096c12d02e707dc3f1412d825a07dc02289aa825b07dc0968045130d04b602282f9025a00844e4412d808a0f2c2c5817313fd04861e0837b024204b418a9167188208820e8c9bd16aa2f9451e41c586060bfc4cc41bd8c2a0dc20d5c3770159058e331825307f21c3a08fc11f02c5069636f8712815b0ed465040598d4e02b2008c05900220352099c0c50265035627780d4825b0dec096411f8216047a079c3030389031606280f282131c6c084405d80ba07aa0d1c10505a1058e2588a4080c3058c0f6403d807a07fc0308078833f408c7fa847b1ca5066e39e821c831b0e1c4f4416b9dde3ebc2908fa082cb3c448108521201505867ee828b1f1905661bf918c82af013c85e413b81c61bc209ac6290ec904be255839114f904b618a8c4101ba04860e4827c823f02dc26f41198a9208c4096811f0231044621a900c81ff3c3c292900481eb1894315813e811f1274298408b811e022a063c1ed185a0e24063824e80b3135c02c409781a60ac202cc09700b2116c07d80f9081600a2068c0b7016a2b4a063c6c1057902f62088f0e80db0c343d34015847a091c1d2401380122d840048bd917ba0bbc063830900122f645ee801305de2b0c59e80bd07a61c64004802117a20bac036839514e2162400a40c782220d7431b81890da60cd45bf40bd90c62dfa058c00917b901460418050801b004400681aa8107020c23b84ea810710f4224844b1c11016e70c83b1086e3832028c6c91c2d002e02884148013002c00480d30c9e161c1eb401581a203d2005c00b00b62bac57f817715f5002e00a800b03e22b1200ac01302ee07c4560800b8016004c2c3813b0106004c00a858f09ae03f432d40158162020c00583d3002607d416e8a7316c602f45c0801501d2079c3c4877d19762f1c0ab8bda817b0f4c17f871706ee0fa40ac87cc802b2d8c0fa8a730e2e005409740b18016004c2c3813b016100561e98cbb0ef61e1c2838014816302f4041800b00260bfc0588bd316c600845c040b189ae2f6c07f815717a62d8c5e38cbb0aee059c272877f0fe604840588208817b002c0fa8a728107020c00580130b0e07d416e871714e6119c26b8599038e02f407480f901f600a40638eab094618fc1fd840f026a0f4c17f81610a8e153459f8bc704ea32ec0b387810efe1df43d587f30f9a0a4c281832b07d105861e981e70f1205663be8cbb025d02f62cc80bc825f04bc5e3408380160f4c009858703ea2f4c53981591702020c3f087890efa2f6c0ab8c7d16c632ec5e3415985fe008409a40838016004c2c38083027731f45ed408381d207d40058bd314e6004c5b18083070604ec0abc38301fe07420a3c77d0d5a07342a5819a827716441e98bc709ae32ec2bb816709ca1dec3bf87870fe607940c480ff016208241b882370c3204fc8b181568163161c32184690e460fec1f8408397b6002e005801303ea0b7404180b102ee05642cd85870e2e119c26b8147038e03ec0638eab08ba190c09d83a682b31c5c0d18159025e0f4c17f83e90f9a1df43e5878703ce151c14f81ce82b303a40a3c59b017b135c32d40b182ee29ba041c4af0017)))) (q (q (q (ReplayFast.packedGroup 6 0x148437e8edb06fe0da417b417783623b6a075cab503e2261455981f7141a05dc5538be50efa1f3455c8ab703ea0b9406880ea82ef2ae455a8177156d07d60f883031309025e1de809683e307ec55940ab87b602aa0f6d0911461079e2bf8bde83b30ee41818096805b011c209857b0059075e7a98f4301fa3cf20e6cf9d1f4a03f47db41cb9f3604d47cb41c38a423c820e0cfe51f9a03f47ec41bf884e14f20dbc4270a85069621385448333109c2114197884e10720c7c427219d007e222801e82fb111c00f41798886007a0b8c4cb003d05be267801e82bb110400f4151887e007a0a7c3ff003d052e225801e829314ec00f41478876007a0a0c439003d04d621b801e826310d400f412d8866007a090c431003d0466217801e821710b400f40fd8856007a07dc429003d03e620d801e81e3113c00f40dd8892007a02ac38700a90146028821c80030e7400040d58bd605ba052c59b0149034e0fa804c8013065c0044013802619d2068c81f0011031e1038290801717ac00540b580220bac1d180c70b361b7c38c815121b202d40a4814f01a2155c29740d183660572060c43d003d02d60a886df018101d684280750e45029e36c831e80a7014c290851f1de5026626c8f5f06e5022e77680530a463eb2040c2fd15d9015602a8af080ef034408540518c2244541e484030d3a1c9a024c0f504e101160288463003d0096264801e801300240534013829615fc05340118022011403f800907162f62008c04500fe0044009804500fe00245ee8bd901a6020459e807705e6009432b8bb705b20124096817906c604fa024c04500fe00240248a70804b011403f80f1012a022c012821f048a026415e402589ae119c2cf802481331b5c359833f04ae1c32045c09509ae119c2cf81350cb612ec12280fb01f20af41ca80dd031d01de022807700fd020602280fd00fd004e022807f00122d8400981f1158607045ee8bd903ea02648cd84af167a03545bf83651a16020404580d28097012c05a8e330516393a05ac289051a3d1202dc46100b6007a058c119003d029e053807e815b0ff400f407f809a01fa055c9d10241007e09880b10282007c05581470161007e00f80b4815702ac05881f7164602d40a040aba12205c40588ba302fa02b44ee80ab09ba02c20bec0b109aa02c40558ba282e3424405881f3154902c605880091735057638784790e2505060b8817d154205740a0417d83ba2e620b8c1f3173105760fd8b98828305044ec4131973a07cc5ce81fb173a2a944ee81dd015b02b45c841118aae1ed2085c96f017228d2068c0d10f7d03ae54a81ab151d02b61e9810b06060ce409883b917ca03cc04b877b0efa03a407680ef01d605043c387cd008a05742bf8c7d015a24645928b4b03560444117831b07762b94061821b041a14443c8415d964642445d1414182e205040ae813082e342445d0415d83ee2e620a0c10b03962c840778140828f07cc0fb81fb03ba04c44ed8aa3171e03bc07940b5826202b640f82e5022207cc0fd80ad21222c0c54289a5060606ac01087cd01861df40598cbb163502b615c81fb03e6207c04f9071015a26c454680ef01e613545a440ad83f607cc172811106ee02b43e6877d197602d44c089d30042038406140b585ca04441bb80ad0f9a1df465d87cb0f0e0f540fd81f3016a057401080ef028e030a0aeca9d200629ea098ca5114aa294c40f8a33026228240fd897307a60c0c52b82e5022242441bb80ad004228a43e58a4f01de1e1c0a3c3c302a104c60f98a5082232dac0988a9302221f62098c1f316d504465b581f708e62db408889c1026203bc8488b0e822307ec5b540cb882a220420940b1808a275a03fc9fb00fe02c404887e280ff07f403f863703b101fe03f89c9133a25e406583cf13fa076406d817713c501fe4bc899d03b227f403f89e3009242444d540b18162076207ec00917d903c62cf846709ae0bcc1ee84bc816b06fc1da80b480ef002403b40b5816a051a02dc05b01fa03c40888e0e82b709c48168266829715fc0044055850a01540c640e78e2e039a0a4c57b0f7905162fe86010c063df20a0c9d9171a03cc52941098e4e4214084830e817302dc05c80ce804707cc011413396a60ddc5b9413196d228fc07989c0804707c401181d68257011c87e402383e607c401181d880cb17dc032411181fa10cc70e40fd80b603c422484311c2103c6226844b0221039e38c8bde80b7016c1d8844f0872401a03bc07717b903863dd81ad06d9035617c8b3c81a72bf4004899c819f033c50381f31441033e5118a251442207c50c8a2705ca07ec50d896d06ee0c0c0108a1f2336054450b830d031206cc68580e6818b049c81c81cc812f13341134055870e02d453040018756000419e401585f60072008c00917b200245ee801501162b841e081f50022002438c859f05e6025c122839f074608cc2c680c500aa05c485b84f109f604fa02ac3c115c209141cf82330746025c179859f0e32063c0cc8341027e1cc402a846d037615c40a28131215503161e08ae1048a0e7c2cf80c50332079c1a040c5818a037407d848501e1025e61681ed05d6069415e839f1805022e0fa808b0132004c00a801100122cf45b082f917ba2f6417584af034a07b4127839507422dfc10e86a706760aba045c0090115) (ReplayFast.packedGroup 6 0xb60168010822f045c0084221a29a004204cc0990021044608880108197032c008421fa27e0042070c0e1002102ce059801084370ccc008416382c60042020c041002108661628010842b43c400840bb8176004201cc0390021084e1fb801084230b4c008420d86aa004204fc09f0021080e3b9801083fb3f9c00841fb840600420fbc737002107ce2c9801083df165400841e38af600420eec597002107560f98010837f137400841bd89aa00420d4c5a90021065e2d38010830715fc008417b8afa00420b0c16f004a0132058c45f0161052e1b98010823700c431740ab83ba02ac0c18f96815707740c1801f1bdd01ae2bc877d0f8a01aa001c1a9002206dc0b08197031e1264350814b000602ac5ef85a709aa16640aa80e702130f247e1908508061a6c18f40e7861a0592055c1a90022063c350814b0b4e13540b080d3037a0554055817b0de2046c05840ab837a00440c786a101ce169c0d481970b3202ac1e48313210a14cc3768402800706a4008818f0d42052c07385a709aa06dc24c816105de06fc084800317bd042617780d302f61bc41f7400387b6000c7998277079204220dfc2ef0022063c2d384d5036e06a40cb8599026e000c0de83c91f864214201869b03dd06f60d486a109322f7a0ccc30303c5065e37a8534806700cc7e08eb906f23e4a0c7c0110b32065c2d4416183520a1a0a5c37f006201fc0de862e8117052c09080c11c0501fe018906a809b279402689b301a2279a026c9e513ce022c4c1807f009a25d44f482e5016a270c06f82a30042277c17f9003132d022e0f9807e80a7014c06081791f61014e7cc80dd1f39012e029808a807f00fc0c78199026a3fba01fcffd2052042c8074031802218a401884dd0bce17a48a98bdf2122135400881f714022d045dd8a7501e603bc0f98ac68063012c0df85e70062200c1f38031837e17ac2f3862b007e00c4008403f9fee3ecc1318e1b003e4072018c5eb037e012c31580311f1a098c0fd40318bce17ac3d685e922a617b40df81eb009618ac31485d3007e06dc131824b0062058410991830d6a085472b82850652038c0ea8ed482c31e54408878f208a179c2f585e922a617b40df81eb009618a42e981611ff23dbc19586a916ca16c41a19177035a3bfa0b0c5e70bd61eb42f491530c5618a43dc82ac807f3e647da803f06561e54156881109e616b201fc03f02c20a2c7cc4069854a01a20fdcfc71fb6007c6ff4161807e08444058fc6807f00fc003816123063ed4145902483eb0e5471241e79f7a3eac07e8f9e83bf3e247c580fd1f1d069673d8e7701fa39e2025c1a5009609942f585e703ce077c3458fee83cf1a2c70541df8c56179c2f581a502823ff4345804a834b18ac02585e704ca1a2c0d241cd839a3fcc70281411fd1012e2f6826104ca17ac315804b03bb37cc7cd81191f45074e18182f9135907360e68e0d01fa385a0e6c01f023240120e5c303140106960d28e1301fa387a0e1c02f04c6378a0dfc0110bce17a48a985eb0c5618a426380110f5a00945dd41b783f600420d2c01f0232403a0ccc18f2001013e2e085b7009e01d2018c1eb006200fc70240cf87720edc0674197895e065c0f38010832f1b9c0d483ae831f05e407e9012831702b427f4183828203f46f64165839a072c08581791f4503fe0b280ff0a46147c78241178e2a41040058354821f045c087808282ef02b470341578282391a07bc1191c9902266e88dd301fa3752042c0851d163a440858e9c810b021474381791d25021607e81351d19020e7248e5302f23942035c1d30901017e0ee80108097017c025814101fa37b42f588131b9a01ac17380f709220e2c0ab84830c5e060c6fc848f0a3e020c27182d3175e29a405b80de80d7012c0a0805f005e37d41c5814101fa37b44098dcd0bd60e3c6fb860720d618bc6fc86150a3e37a4109806b0315012e02f8def003e3e5c2f5804b0e0e41aa025c01f1f2e012c173801105a607cc1c5838f01120e141bf8b8515922d9c0108bd48097007c7cb88130562012c1c5838f15f60224580405f80be37c40a08fa080bf04840a58dee805f00cc6f0802f1e4100ce02f81771e42115479386010066021479241778066017c7928f2102ee02160c780850fc9063e019819700bd05de02f806908b23c8430782511e2d021685081b680d3017c792845708a63c9c7908f1f0cbe3a9c0428f2500be115c79384531e3e3c84300865f1d4e06bc76d81b700d20662042cf250a4206bc76d405f80223c9479081351e4e03f478f856b01aa04840f58487069e330c270805f0066030a02fc59318ed00ce0bb81c31e4900be7928141005e3c940428edb0a4206dc3fc873f031d00be79280851db614840198f1f00be00bc22881de810b07c40d6802f80be3c94753802f010a1d6485081bf1e5613e40d241bf837e01ec0198f1f00b617ac008875921423c9434d8703036e069428d84f30ece027c36541f189b200420c7c05f1e4a06b476d8521031d015e088805683bf3c947938601036e06668aa8198837f06fc79240339e4a00cc0dfc1df1e5900ce03d83fb08be3c9401987031e5613d42d99079034900ce03d83fb08be184c008803300be3c943158229010a3cac3a987590d361cfc850813f03e206640df860709e63ca41df86330afe01d20f8cf250a36)) (q (ReplayFast.packedGroup 6 0xa40dc8001000e1c540da80cb0362034c0028105014a18f40b282c12066089a008cfc9026a3f12004c1b1069500160dc8001000e1c540da809b0126032c1108003036e01c400282ef026e09a410b8064800b000405a809b00061b3403881b7000a06e40038715098e024c0da80cb011a06c40ea807b0a36002412a834b00520274008803f20660a0c07480131596281420381250a9e151c3b587c508fa2efa009c013044a006c08581451fa63c1c766909f1eed006e7ef8f131dae40347c28607213d004e07e81791faa3c247678f79059e4052008c011002603f40bc8fd51e123b3c7bc8f43029a019c01e40138d0a3f7c7898ed7201a441c7c240118d0a3f2c7648f031e7a3dcc7f6834d08110026003809b012606d40658164800f06c40f98001014e00140cb809b012606d4065808d0372034c0ea81b70062188c103813f08da071c01481f3014e00c4311813f04c602d428d85350e06004c09e80a10202002412e87030686098c03d800703fa04dc0ef802f00d200443d880771c7d001e128825d04c601ec32b82850036077c0178011000e1d043ca851d21420b6c27a853e80370c0c50240138a6a1c0c0f980a70062188c09f80b50cca0a0439184b504ba0d0c1318acb140a0c0c0ef8069034a03bc586401183863bac758801b1f3500260f383e70381000604d81b104660024000809b012606d4065808d0362034c0db863d06960c4c00980288013000406981b700f62eec5008b650396025c53a4001800a06d404d8093011a06c40dc80d303aa06dc18b80110002032c1108223046600a4263807b0026085c1e08241023a0abc6258041049202145638a01179203bc2ba80bd14610006008808d01260c5c01481b9036a001404d80cb0362034c0db81c90002065c11081f3046611bc0098571042e0f042768343067a17bc365839f001214d411684c501d2280c0798a768027038c378813701cd00460468093062e00a400281b50136032c0d880d3036e08cc026819703e60c0c5dd80130022038c37880e680270fac5de4005836a026c04980cb0442000c04681b10372034c0ea81b7004a018c02e8005011e025418b801300520274051807b14ba2e9c2bb8053015602f404182490461014e12a82170102014a05ec26905de02ac09390390b4502ae054811d03350296182813a81473fcc7ed8ed31e1e05345568b73017a0644121803d03d5025604a81331fb5025611081331f8e3afc27b8ba6811f026c0b7805d80c606d404d8093019606dc0268161004a06d4110809b000606c40dc80d3036e01747e38ec51dfe3fcc7fb89ed12f6272c0b3834d13763dbc00982491fea1a1c0294063816a07cc10d81b50136024c0658221177e02d40f9821b000a0254502405d800a026c04a81f3015a086c4f74005813611cc0f4809501260094069817100c6098c12e826504a207ac0ff808f029e02b402e828503ea0ac400386e50586028405182310f1e1e5404e82e3030e42840528e831d7e06c40028ef8814b029474d8f831da60ca458282bb1f5d029628d853e80bb026c06980250126025423981e902e2018c131825d04ca023c05681eb0a36038c0a1805d000e1e54850853e811f11cc7e3808f1c920ac405c408f9fee07ac7cc828b03fe1b9416180a10462027474481871d8a00ec10781b10f1e001477f4063813605c423981e9004a034c04780a500c6050c0bc8e89019a043c124805280c7026c23981e902e2029401180d3004a023c0318ff7019a092405540cd804a026c0b88ff70a363dbc30180d7019a097c7e381b503623b1484f8efe81af0954055c6871f31018e04a847301c60a14161809d0dca026c0b88093029e02b40bc80eb1d3603b407780ab1f060804301822b0f3a42340b4800703d6085c0c38ed3029a018a055d01d04921a1c7d740a5813611cc0f481712036026c02dc05b1fe9023e23980a100ae067a02dc0fd200d015e084813502f23fa2009c057002608dc64c401380ae063c18b8039004a07cc05281810c2605d4081807f011e004c1c2805a814b06dc02b803903e6027c0d385350a5e06cc0d884ed0d960d0c06b811b234a029412b8217026e02aa06bc1f30a5e13b486c80d6834f027c38c831700fe0e1416f805b8136069c02d845a830307cc088852e80b707cc29683bf0686469c02d90be80af06b402b406f83e6088410681ad030206148654045836a0112012c1f30472009202dc17b039211aa012c23d036e18fc037823f048e013402d8393004a093c022825313d9093e126811b0ace125202dc1f300b6086c127424783e6086c1234253815a125c1b3424780de08fc11e81b701a6093c02d839302de2eec022807b14ea2f9405b87810eda072c093405b848e016a127c5e7043a194431a8c1680b718f40d8805a849b07cc03f852e848f13b40f987df013603d607a8460847f127c101406f847a07cc02f8039043601ba11ec0d3016a07cc10d8a79047a08fc02f8bbe847f07cc07980e91ebe06a211ec0b503e6086c0db8a048443139c110423982f606a211bc1b300ad08ce03f85348463038c0518782845308a409080c11f2d08a67d080fd1f31089e345803e844b40ac085901082a33e8c7d780fb1f3504260848ff31fd604b47fd410982124014085901a821303ec0a8900c802304240084223a10e004202bc0570021) (ReplayFast.packedGroup 6 0x30c01280650fc21e4c074831b170d00960f88003004a424c02586650c4e0362061c05f03e2006c565838b018601fe032800300fe003c18e40c383e2006c02f8029013e1dec3c383d30fc203a425f900921d61b445ca40c181fe14d4032408585aa0b5c042400d801a19fa01bc1d9006d02f6083803680ab06dc02a40a783de029a05cc0b9006d01de0db8076816f031401b4015802a00da059c11f006d02be0db81d0815704bc01b40a9836e066a01ac035006d009e0138036803b007401b40a5836e0fca051c1ef0279028633b8036813f2f9401b400f836e003a04ec1ef018d010e0db8042803306dc00c4097836e310a04ac995006d024e0f78630811f03bc01b408d816e00da042c1ef0981020e0db80e280d7049c01b4069824600da02dc1ef09890166089803680a306dc186404d860600de0db805b0106034402c81d5009a03ac4da89f110c602d44e280df004207140578036809b06dc041805b0d760cc40ed80d300be084c0268073007a25fc02881f6809b07bc0db808300b6076c02f81a101c2037c19883b3072a18fc35d80d303aa086c263804d042601cc01e862900a209140348055131a01ac3c484050581016e0db8a0301a606dc0ea8989010601644f685091376017c026897b046a424431f89ad03a610944cf83ed03f6037c01089ca80b3020c0c1814b036e01640418a0309e6017c0388053013e016c0024059836e020c0c1805f009a052c05684f300e20e2c06880d3010a037c0a48fc907ce3e6c046809103fa26fc02c897e811b06dc02f80e3061a392c848818c810b07bc0db808301a607540c1814b01a2086c02f804d00b61a8403489bf12fe273c0ca83770d4e036c0fe89a28107075406981b712fa06dc4c581b700be01342bc8083140a280443180b5139a037c3c987890efa073c2e385a302be2684054808b010a26f2045c1b70f261e1c3e583f503561b4c79f8198810b07bc1c583c1042e0d6c08e833d1e720e7c84d406180c20012041c1b7083102060f18116809f060c027407f83e20c0203ac18300e901462ab805080fb078c064407983c6122a039c18302e501a61e981b71319018e371800480b702cc05a805300060864058404b83e21182024c4b3170d00be0db9091061a04dc06980e3005e373471f81f1008f050471d403f836e131c5238b1503a62a6c17889ca807b0e2c38a403b871601f417a8714806f06dc18182f9134d006e0c180128023191418282170092056a003c011000e04d40a38c068023365460581411add001e6b580f117fd001605881b900220f9c05881b9002206d40588165000a006c003900d1ff600dc0eb80790f1e41141248f850fa601ca003c0050036001c0b281bf018600ec07e85211e0606c4058403b81623fb401b81d7065201e43ca908b226600f201bc255016100160588165006e00140bc81350076095479b403b826a001c0df80c3029202c4302832900761e54845816d029a00f60d88062806f02c40b2803f006e00f47a086050f1e04e482280b1229e09247bb403d816209540b24037821600fc00381bf018602c40b28255049200f401b8f70807f3b1c0858ecc807b042c30080f91e763dc40a987d6807307bc10f403388b600f2014c033036e2efc5dd804d03ba02d410f80c3175200e40a4816f042a15640ee821f071600fc03e8029043a12ea014d01d0d163ebc1318028807f406c38a86790d0a407c819901c8073077410f862d0716124a019c0d317762efc0df80b50186218c02684c714be2dd418181d5155e1644010879303262d543c4878b07121df43f8874d03e202fc8488ba9165a15dc0a484e5002a134c29382170232082a017c09b005e00e4019812101ba3e92019c02f00723edc0968fa2805f00e40da8033010207c40174033805e06dc22981b1000605ac061402f806606f401c802e806706e4016402f9f5e3ec409a8fa0805b012c01f81b5008e00b420984e90a0a10543ed841f000606c40da83430b7216dc01781b7018600e41ec823b05c21bf41a48033065e2d92025c1b70006021201fc165007306dc041809b009600e401f404b813606e40da81b107b2012c0b5807f0e060974128802f0116016c16d80691dda03f477581bd0ad5016e01d851d00b63eaa045cf8f00d23ba202dc03b065214742948f62807306dc263845501aa17ac02d803920d6021606181b10095020e00180c2807f131c01f40819f5e3e647d8865f1d6901c60c1815480bb1bec1ed9019033a01740d1405380fe014c3ff406d815a3f22034c521029a04a47d5406787a62b22032c1b70185018e78481791df901861108287035e02c202ec6fb0c2e1bdc351836a80b7017c02381e92132105435f806080af015c02d8d95003e355202dc0f102fa354202bcc0b180e05e45fd40538c22046a009c1ef0351004600880128083195c12e826304dd001e0038108807f08a40a8403d839a022c014c1cd0052381c07d8e0e80530734098815d1fd5006e0028ed6802300447ef80fd1f950046085801080273f547e281791fa500260db8160800f001c06e8056800f016c09080c11fd9001600280fd02f23b3a002cec9026a3b0a001c001037a00040bd81f30351000604680930136002401480010372001c38986e30e2a000c06981b7000a058c06880e323421bc40364005813606dc04680930012))) (q (q (ReplayFast.packedGroup 5 0xb2c03981db0c52184c1ca839b0ace0274122805509a22ac42c880a301d2009a006c04d00ca017c069808304260e2c05c800d1c7e00b40238dcc801b017c01c80d3017200bc041821300120e2c028800d0c7e195c14b8331222a098c125839507320bb40748069001e08143b5400d83aa034c1c581db0cca29e4565809f07a61dec3c387910f2606245c3815904760822000c00b00be034c00081f10296006c2ac8029009a026c0068051010a0e2c316826c801b02e400d865701060392000c00b00be034c041838b001200ec00f80b9004a0064006800100d600cc05680031ba10006069808307ce00046e7400d8016017c069801f017200ec041800c8033017c00480d3003e02e401d8083004a019402680190066003403540338ed61df404f8a64804b017c0698083212200bc02680511c79007e02f803b01a600a40ea80d10036013400f80b510c600bc03280b30156008403b401f809a002406980cf010601545d58b5714c2059c00680b6803305240568e4a802f0e2c02f807d0101003e044800d801a007c07b400d82ae392a005c1d501a6017c00b8091001600348d987ff0746003c1c5800900761c4c3878629057a006425681970125006606081b10065003e31683e0801b005c048800b001a005c048800b0dae424443180b500be0e2c01d80050c521c0c1228115057a0e7c1ca846d05b2016c2ed80430032025c0078187008206ea006c863016a017c0f8862d0136118c01e8705004a00340dd4025810e0112005c0b500be084c005800500be084c00580bf00120e2c0148629048a009438787c30e5a012402b80e900b50126109805f017e00a405a806510c601243c4877d013e02bc0458a4880af013405e8a14809302543c98048804b1ac40c282bd0ffd002e1c58863016a0094005856b0d3e4262012c38b10c602d401e823b0a1a0f3434f8414802f017c01281a104262b2c0148a79071600241e98579011a027c3bd87810f0e1f1c00b83fb08fe153c0f281890256105484c8cc0802f068402b8065012a1e4c5c381a100be005c5a2405784260e2c02f8003010201bc02b807c804b017c012803b00fe058c311838b00c61c4a03fc02500be00241c58acb005229e45e683d30af2023404f80ad0ef61e043bf87870f8e1fcc240847f0c7e153c2a980a103ca06245a2866500fe05240328003068e029c09f862909120c14138407f80760e2c7e484ff09fa0f9c0af830508c9009602f81f100362b2c0148a79013e1dec3c380c3004a01fc1e987e101d20262012c14b0aba156c0f8811100363ccc0128b870f260192061c05f03e2006c014809f0ef61e1c56583d30222) (ReplayFast.packedGroup 4 0x3602f80090296060c0f88357000208740f881112126052c0c18bdf00061ba416c80f48013034c000801304660934011811b0b821854018805300be00240038017009e01d41898ac9000606cc193801105de003200bc05317bd004e069802300be00240038001000602c40388bdf00522b1c53a9091009a005a003c21300260004273824d00be084431e80610362001c03c81ad0fb6080c0fc861b0219004e02f804d0002004c848801f01a629da00fc0010026084c0329091098607540338ac900120ee404f80190ef61df403d87870f9a1e4c3c883e9170a06241ba81bb02fe08bc02e918c8033023404f903900d5004e03282130012000402680d303aa004c5dd8a75158e005e05e808f1681004e00082130012075400780d303c6004c0268509046a18fc00b8a8b155a2a445098425013e2a0c3be81fb0f9a06ac01f4017800211c400780d3009a164400b8b2b16a6023c010802716e607ec05440178002003c069804d002e02a404681fb1476008452340178b220004238800f01a60134017802703f6023c01f80211615003e069804d1592003653b8b43011e02f45de400b94ea00dc01440018016000400682130716017c00b80e1010200ac01a8657051e1994028400d80ca0754069805f042600241c581e3009a003401482970662)) (q (ReplayFast.packedGroup 3 0x52004c00b037a034c00481d5000e07c403880130002005c2c880112122130c006814902ed005e00581bd0002005a009c00b037a034c000807b03aa004c5098017806e2ab2009c07b001607c42c880150022004c84881490019005600580d3098e000453b801503d9004e2c8807b001606f40008011098601ec2c880112122002c0de81f1000e06e40f4800b03e2131c00c800d07ce01b2008c00b037a131c000804d003a00dc595400b8036002a006c00700022f2a005c003000202940698a7517be017c848802903aa2b1c005877b0f0e02545a0400b811a001c0008be317910026000800a8007002400680030095) (q (ReplayFast.packedGroup 2 0x1405d8028800b07c4002400987a6164400883b90012004c00581f10af2027c3bd877f0efa1e1c3f987cd012a1f740f2805903120fa41ba81bb02be00340a48014801b001c000800d21222cc200ac4e50315004600581bd01a6000c00381f1000229d453b807100a60012004c0d3000207540048a130b22) (ReplayFast.packedGroup 1 0xc0328001001200140ea8ac6800b002c0de8003000e07c4000807103aa2b2402980048013002c0de8003000e07c4263800103c20024261800f00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29581 : (runProg 6 (evenMask 217) (s29581,get4 s29581 0) p29581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h32 h56 h64 h76 h80 h84 h96 h99 h103 h108 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u63 := (R u64 (R u56 (R u32 Z3273 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 Z3282 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 Z3284 32) 56) 64)
  have good : Claims4 f s29581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,Z7754,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4901 u60 60) u62 62),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,(R Z5996 u99 99),Z1730,Z1730⟩,⟨(R u49 Z2578 49),(R Z6832 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4169 u48 48),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1088 93),(R Z5217 u48 48),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1947,Z6186,Z1947,Z1947⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7119 u99 99),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4495 u48 48),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 Z1217 56),(R (R Z5507 u60 60) u63 63),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2159,Z6440,Z2159,Z2159⟩,⟨Z3051,(R Z7355 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z501 76),Z4774,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u84 Z1448 84),(R (R Z5701 u48 48) u63 63),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2360 109),(R Z6602 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3455,(R Z7603 u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3894,(R Z7801 u108 108),(R u65 Z29 65)⟩,⟨Z926,(R Z5097 u48 48),Z926,Z926⟩,⟨(R Z1788 u39 39),Z6036,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6865 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4219,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,(R Z5274 u60 60),Z1134,Z1134⟩,⟨Z1971,Z6238,Z1971,Z1971⟩,⟨(R u113 Z2933 113),Z7165,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4595,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1307,(R Z5548 u60 60),Z1307,Z1307⟩,⟨Z2198,Z6472,Z2198,Z2198⟩,⟨Z3202,(R Z7503 u99 99),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z544 76),(R Z4811 u62 62),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1490 93),(R (R Z5787 u60 60) u63 63),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6648 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3503,(R Z7652 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z5129,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R Z6074 u108 108),Z1831,Z1831⟩,⟨(R u56 Z2750 56),Z6977,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z269,Z4348,Z269,Z269⟩,⟨Z1160,(R (R Z5304 u48 48) u60 60),Z1160,Z1160⟩,⟨(R u103 Z2027 103),Z6350,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2987,Z7246,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z394 80),(R Z4673 u48 48),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1356,(R (R Z5584 u60 60) u62 62),Z1356,Z1356⟩,⟨(R (R Z2266 u12 12) u60 60),Z6516,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3320,(R (R Z7532 u99 99) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4839,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5842 u63 63),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6684,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z7675,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4131,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1033 84),(R Z5164 u63 63),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6122,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u103 Z2827 103),Z7029,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z296,Z4422,Z296,Z296⟩,⟨Z1193,Z5466,Z1193,Z1193⟩,⟨Z2071,Z6404,Z2071,Z2071⟩,⟨Z3032,(R Z7313 u108 108),Z3032,Z3032⟩⟩,⟨⟨Z465,(R (R Z4722 u60 60) u62 62),Z465,Z465⟩,⟨Z1400,(R (R Z5645 u48 48) u62 62),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6560,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7571 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z724,Z4870,Z724,Z724⟩,⟨(R u93 Z1593 93),Z5935,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6794,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,(R Z7713 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R Z7772 u99 99),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5063,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z6004 u108 108),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6842,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4178 u60 60),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1107,(R Z5230 u48 48),Z1107,Z1107⟩,⟨Z1953,Z6194,Z1953,Z1953⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7129,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z347,(R Z4510 u63 63),Z347,Z347⟩,⟨(R u84 Z1233 84),(R Z5516 u48 48),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2179,Z6450,Z2179,Z2179⟩,⟨Z3093,(R Z7364 u99 99),Z3093,Z3093⟩⟩,⟨⟨Z512,(R Z4781 u60 60),Z512,Z512⟩,⟨(R u76 Z1455 76),Z5754,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2364 109),Z6610,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,Z7633,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3983,(R Z7818 u108 108),(R u65 Z34 65)⟩,⟨(R Z957 u20 20),Z5105,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1819,Z6052,Z1819,Z1819⟩,⟨(R u84 Z2669 84),Z6907,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z247,(R Z4235 u48 48),Z247,Z247⟩,⟨Z1138,Z5279,Z1138,Z1138⟩,⟨Z1975,Z6248,Z1975,Z1975⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7206 u99 99),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z380,(R Z4604 u48 48),Z380,Z380⟩,⟨Z1321,(R Z5554 u48 48),Z1321,Z1321⟩,⟨Z2212,Z6480,Z2212,Z2212⟩,⟨(R Z3208 u128 128),Z7508,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u76 Z548 76),Z4820,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1494 93),(R Z5800 u62 62),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6660,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3528,(R Z7656 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),(R Z5136 u62 62),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1835,Z6084,Z1835,Z1835⟩,⟨Z2777,Z6993,Z2777,Z2777⟩⟩,⟨⟨Z281,(R Z4358 u60 60),Z281,Z281⟩,⟨Z1169,(R (R Z5311 u60 60) u63 63),Z1169,Z1169⟩,⟨(R u56 Z2042 56),Z6362,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2991,Z7251,Z2991,Z2991⟩⟩,⟨⟨Z402,(R Z4687 u62 62),Z402,Z402⟩,⟨Z1360,Z5608,Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6528,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R Z7539 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4844 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5850 u60 60) u62 62),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R Z7690 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1037 84),(R Z5180 u60 60),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1905 109),(R Z6136 u99 99),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,(R Z7059 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z300,Z4446,Z300,Z300⟩,⟨Z1198,Z5475,Z1198,Z1198⟩,⟨(R u109 Z2115 109),(R Z6414 u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3037,Z7332,Z3037,Z3037⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4731 u62 62) u63 63),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1406,Z5663,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R Z6572 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R Z7579 u99 99),Z3392,Z3392⟩⟩,⟨⟨(R u80 Z755 80),(R Z4875 u63 63),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5966,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,(R Z7733 u99 99),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R (R Z7778 u99 99) u108 108),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R Z5068 u48 48),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1759,Z6012,Z1759,Z1759⟩,⟨(R u113 Z2602 113),(R Z6850 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4186 u63 63),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1116,(R Z5244 u60 60),Z1116,Z1116⟩,⟨Z1962,Z6204,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z7138 u99 99) u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z357,Z4568,Z357,Z357⟩,⟨(R u29 Z1255 29),Z5526,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),Z6456,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3102 u108 108),Z7375,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z529,Z4800,Z529,Z529⟩,⟨(R u29 Z1477 29),(R Z5760 u63 63),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z6618,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3994,Z7844,(R u1 Z38 1)⟩,⟨(R u84 Z968 84),(R Z5112 u60 60),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1823,Z6056,Z1823,Z1823⟩,⟨(R u49 Z2682 49),Z6947,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z255,(R Z4247 u62 62),Z255,Z255⟩,⟨Z1144,(R Z5284 u63 63),Z1144,Z1144⟩,⟨(R u103 Z2011 103),(R Z6260 u99 99),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2975,Z7228,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z384 80),(R Z4615 u62 62),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1329,(R Z5569 u60 60),Z1329,Z1329⟩,⟨(R (R Z2237 u99 99) u108 108),Z6488,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R Z3258 u128 128),(R Z7513 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4828,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5805 u62 62),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2496 49),Z6668,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3538,Z7661,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4039 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),(R Z5152 u48 48),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,Z6094,Z1856,Z1856⟩,⟨(R Z2781 u120 120),(R Z7009 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z288,Z4384,Z288,Z288⟩,⟨Z1173,(R Z5426 u48 48),Z1173,Z1173⟩,⟨(R (R Z2052 u39 39) u48 48),Z6372,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2997,(R Z7261 u99 99),Z2997,Z2997⟩⟩,⟨⟨Z429,(R (R Z4700 u48 48) u60 60),Z429,Z429⟩,⟨Z1370,(R Z5620 u48 48),Z1370,Z1370⟩,⟨(R u45 Z2304 45),(R Z6542 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3337,Z7544,Z3337,Z3337⟩⟩,⟨⟨(R Z695 u16 16),Z4859,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z5855 u48 48) u62 62),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2521 113),Z6721,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3617,(R Z7697 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1041 84),(R (R Z5185 u48 48) u62 62),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1917 109),Z6146,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2841 56),Z7095,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z314,(R Z4458 u60 60),Z314,Z314⟩,⟨(R u32 Z1203 32),(R Z5480 u63 63),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2133,(R Z6422 u108 108),Z2133,Z2133⟩,⟨Z3043,(R Z7336 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z488 76),Z4756,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1410,(R Z5675 u48 48),Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R Z6580 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,(R Z7590 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4888 u63 63),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6821,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3708,(R Z7737 u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7792 u99 99),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),Z5089,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1763,Z6022,Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4206,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1121,(R Z5253 u48 48),Z1121,Z1121⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R Z7143 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z365,(R Z4585 u63 63),Z365,Z365⟩,⟨(R u93 Z1287 93),(R Z5531 u63 63),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),Z6464,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7492 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),Z4806,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5780 u48 48) u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6634 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3496,Z7644,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z972 84),(R Z5122 u48 48),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1827,(R Z6066 u99 99),Z1827,Z1827⟩,⟨(R u113 Z2719 113),Z6971,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z4330,Z263,Z263⟩,⟨Z1148,(R Z5297 u63 63),Z1148,Z1148⟩,⟨(R u103 Z2023 103),Z6274,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2983,Z7235,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z388 80),(R Z4655 u48 48),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1348,(R Z5576 u63 63),Z1348,Z1348⟩,⟨(R Z2241 u99 99),(R Z6500 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3263,Z7523,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4833 u48 48),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z5810 u48 48) u63 63),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R Z7668 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4047 u63 63),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1029 84),Z5159,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6106,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2785,(R Z7016 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z292,(R Z4403 u48 48),Z292,Z292⟩,⟨Z1182,Z5445,Z1182,Z1182⟩,⟨(R u103 Z2061 103),Z6386,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3028,Z7285,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4705 u48 48) u63 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R Z5633 u48 48),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6550,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,Z7559,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z713 80),(R Z4865 u60 60),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5866 u48 48) u60 60) u62 62),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6757 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,(R Z7702 u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4155,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u93 Z1076 93),(R (R Z5192 u62 62) u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6156,Z1940,Z1940⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7109 u99 99),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u103 Z330 103),Z4486,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u56 (R u32 Z1210 32) 56),(R Z5498 u63 63),(R u56 (R u32 Z1210 32) 56),(R u56 (R u32 Z1210 32) 56)⟩,⟨Z2152,Z6430,Z2152,Z2152⟩,⟨Z3047,Z7345,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z497 76),(R Z4763 u48 48),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5695 u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2338 45),(R Z6588 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R Z7599 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z818 80),(R Z4893 u63 63),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5988,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6827,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3725,Z7745,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,Z7761,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4902 u60 60) u63 63),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R Z6839 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4170 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1091,(R Z5219 u60 60),Z1091,Z1091⟩,⟨Z1948,Z6187,Z1948,Z1948⟩,⟨(R u56 Z2850 56),Z7120,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4496 u48 48),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u56 (R u32 Z1221 32) 56),Z5511,(R u56 (R u32 Z1221 32) 56),(R u56 (R u32 Z1221 32) 56)⟩,⟨Z2161,Z6442,Z2161,Z2161⟩,⟨Z3080,Z7356,Z3080,Z3080⟩⟩,⟨⟨Z503,Z4775,Z503,Z503⟩,⟨(R u76 Z1449 76),(R (R Z5705 u60 60) u62 62),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2361 109),(R Z6604 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,(R Z7605 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3978,Z7803,(R u65 Z30 65)⟩,⟨Z927,(R Z5099 u60 60),Z927,Z927⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R u84 Z2663 84),(R Z6867 u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z226 65),Z4226,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1135,(R Z5275 u62 62),Z1135,Z1135⟩,⟨Z1972,Z6242,Z1972,Z1972⟩,⟨(R u113 Z2934 113),Z7176,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4599,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1309,(R Z5549 u62 62),Z1309,Z1309⟩,⟨Z2199,Z6474,Z2199,Z2199⟩,⟨(R Z3205 u128 128),Z7504,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4812 u63 63),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1491 93),(R (R Z5788 u62 62) u63 63),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6654,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3505,(R (R Z7653 u99 99) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),Z5132,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1832,Z6078,Z1832,Z1832⟩,⟨Z2768,Z6980,Z2768,Z2768⟩⟩,⟨⟨Z270,(R Z4350 u48 48),Z270,Z270⟩,⟨Z1161,(R (R Z5305 u48 48) u62 62),Z1161,Z1161⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6354,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2988,(R Z7248 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z395,(R Z4675 u48 48),Z395,Z395⟩,⟨Z1357,(R (R Z5585 u60 60) u63 63),Z1357,Z1357⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z6518,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3321,(R Z7533 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4840,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5844 u48 48) u60 60),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),Z6690,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7680,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1034 84),(R Z5173 u48 48),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1870 u108 108),Z6126,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,Z7041,Z2828,Z2828⟩⟩,⟨⟨Z297,Z4434,Z297,Z297⟩,⟨Z1195,(R Z5468 u48 48),Z1195,Z1195⟩,⟨(R Z2082 u120 120),Z6408,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3033,Z7318,Z3033,Z3033⟩⟩,⟨⟨Z466,(R (R Z4726 u60 60) u63 63),Z466,Z466⟩,⟨Z1401,(R (R Z5646 u48 48) u63 63),Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z6562,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,Z7575,Z3378,Z3378⟩⟩,⟨⟨(R Z745 u16 16),(R Z4871 u48 48),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),Z5954,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z6796,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3645,(R Z7714 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R Z7774 u99 99),(R u1 Z18 1)⟩,⟨Z883,Z5064,Z883,Z883⟩,⟨Z1751,Z6006,Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z6843,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4179 u60 60),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1108,(R Z5232 u60 60),Z1108,Z1108⟩,⟨Z1956,Z6196,Z1956,Z1956⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7130 u108 108),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z353,(R Z4512 u63 63),Z353,Z353⟩,⟨(R u84 Z1239 84),(R Z5518 u60 60),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2180,Z6451,Z2180,Z2180⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7365 u99 99),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z524,(R Z4782 u62 62),Z524,Z524⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5756 u48 48),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2365 109),Z6612,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,(R Z7634 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3990,(R Z7819 u108 108),Z35⟩,⟨(R Z959 u20 20),Z5108,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1820,Z6053,Z1820,Z1820⟩,⟨(R u84 Z2670 84),Z6920,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z249,(R Z4236 u48 48),Z249,Z249⟩,⟨Z1140,(R Z5280 u48 48),Z1140,Z1140⟩,⟨Z1976,Z6252,Z1976,Z1976⟩,⟨(R (R Z2969 u60 60) u62 62),Z7207,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4610 u60 60),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1322,(R Z5556 u60 60),Z1322,Z1322⟩,⟨Z2215,Z6482,Z2215,Z2215⟩,⟨Z3209,Z7509,Z3209,Z3209⟩⟩,⟨⟨Z564,(R Z4821 u48 48),Z564,Z564⟩,⟨(R u93 Z1495 93),(R Z5801 u63 63),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6662,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,(R Z7657 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z5148,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,⟨Z2778,(R Z6994 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z282,(R Z4362 u62 62),Z282,Z282⟩,⟨Z1170,(R (R Z5312 u62 62) u63 63),Z1170,Z1170⟩,⟨Z2043,(R Z6366 u99 99),Z2043,Z2043⟩,⟨Z2993,(R Z7257 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z406,(R Z4688 u62 62),Z406,Z406⟩,⟨Z1362,(R Z5616 u63 63),Z1362,Z1362⟩,⟨(R u45 Z2300 45),(R Z6534 u99 99),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,Z7540,Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4846 u60 60),Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R Z5851 u60 60) u63 63),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2517 113),Z6704,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,Z7691,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1038 84),(R Z5181 u62 62),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1906 109),Z6138,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2832 103),Z7083,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z302,(R Z4450 u48 48),Z302,Z302⟩,⟨Z1199,(R Z5476 u48 48),Z1199,Z1199⟩,⟨(R u109 Z2116 109),(R Z6416 u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3038,Z7333,Z3038,Z3038⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4732 u62 62) u63 63),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1407,(R Z5667 u48 48),Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R (R Z6574 u99 99) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,(R Z7581 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u80 Z759 80),Z4883,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1659,Z5968,Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R Z6809 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,(R (R Z7734 u99 99) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7782 u99 99),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R Z5070 u60 60),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1760,Z6014,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R Z6851 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4187 u63 63),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1117,Z5248,Z1117,Z1117⟩,⟨Z1963,(R Z6208 u108 108),Z1963,Z1963⟩,⟨(R u56 Z2859 56),(R Z7139 u99 99),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z359,(R Z4572 u48 48),Z359,Z359⟩,⟨(R u29 Z1266 29),(R Z5527 u48 48),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2185 u108 108),(R Z6458 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7377 u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z531,Z4801,Z531,Z531⟩,⟨(R u29 Z1483 29),(R Z5772 u62 62),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z6624,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,Z7640,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3995,Z7846,(R u1 Z39 1)⟩,⟨(R u84 Z969 84),Z5117,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1824,Z6058,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R Z6950 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z260,Z4314,Z260,Z260⟩,⟨Z1145,(R Z5293 u48 48),Z1145,Z1145⟩,⟨(R u103 Z2012 103),(R Z6268 u108 108),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2976,(R Z7229 u99 99),Z2976,Z2976⟩⟩,⟨⟨Z385,(R Z4618 u63 63),Z385,Z385⟩,⟨Z1330,(R Z5572 u48 48),Z1330,Z1330⟩,⟨(R Z2238 u108 108),Z6494,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3259 u128 128),Z7514,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4829,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1500,(R Z5806 u63 63),Z1500,Z1500⟩,⟨(R u49 Z2497 49),Z6674,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4042 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1026 84),(R Z5154 u60 60),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1857,Z6096,Z1857,Z1857⟩,⟨(R Z2782 u120 120),Z7010,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z289,Z4387,Z289,Z289⟩,⟨Z1177,Z5434,Z1177,Z1177⟩,⟨(R u103 Z2057 103),(R Z6374 u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2999,(R Z7265 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4702 u48 48) u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,(R Z5622 u60 60),Z1374,Z1374⟩,⟨(R u45 Z2306 45),(R Z6544 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R Z7546 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z696,Z4861,Z696,Z696⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z5856 u48 48) u63 63),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨Z2522,(R Z6722 u99 99),Z2522,Z2522⟩,⟨Z3620,(R (R Z7698 u99 99) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4150,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R Z5186 u48 48) u63 63),Z1042,Z1042⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7098 u99 99),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z317,(R Z4462 u62 62),Z317,Z317⟩,⟨Z1204,(R Z5489 u48 48),Z1204,Z1204⟩,⟨Z2136,(R Z6424 u108 108),Z2136,Z2136⟩,⟨Z3044,Z7341,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z489 76),Z4758,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1411,(R Z5677 u60 60),Z1411,Z1411⟩,⟨Z2329,(R Z6582 u99 99),Z2329,Z2329⟩,⟨Z3413,Z7591,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4889 u48 48),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6822 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3710,(R Z7741 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7797 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z922 84),Z5090,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1774,Z6024,Z1774,Z1774⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4214,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1125,(R Z5255 u60 60),Z1125,Z1125⟩,⟨Z1967,Z6218,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R Z7145 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,(R Z4587 u63 63),Z366,Z366⟩,⟨(R u93 Z1292 93),Z5544,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R Z6466 u108 108),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7493,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4807,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5781 u48 48) u62 62),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z6636 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3498,(R Z7645 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4009,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R Z5124 u60 60),Z979,Z979⟩,⟨Z1828,(R Z6068 u99 99),Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z6973 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z265,Z4332,Z265,Z265⟩,⟨Z1154,(R Z5300 u60 60),Z1154,Z1154⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6278,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2984,Z7238,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z390 80),(R Z4656 u48 48),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1353,(R (R Z5578 u48 48) u60 60),Z1353,Z1353⟩,⟨Z2244,(R Z6508 u108 108),Z2244,Z2244⟩,⟨Z3317,(R Z7524 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4835 u60 60),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5814 u60 60) u62 62),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z6681,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,(R Z7669 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1030 84),(R Z5160 u48 48),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6114,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2786 u120 120),(R Z7017 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z293,(R Z4404 u48 48),Z293,Z293⟩,⟨Z1184,Z5448,Z1184,Z1184⟩,⟨(R u103 Z2063 103),Z6390,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3029,Z7308,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4706 u48 48) u63 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5638 u48 48),Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z6552,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨Z714,(R Z4866 u62 62),Z714,Z714⟩,⟨(R u93 Z1590 93),(R (R (R Z5867 u48 48) u60 60) u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6766,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,(R Z7705 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,⟨(R u93 Z1077 93),Z5212,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6158,Z1943,Z1943⟩,⟨(R u56 Z2846 56),(R Z7111 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4490,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u56 Z1211 56),(R (R Z5500 u48 48) u60 60),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨Z3048,Z7347,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z498 76),(R Z4765 u60 60),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1442 76),(R Z5697 u63 63),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2356 109),(R Z6590 u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,(R Z7600 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4895 u48 48) u60 60),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨Z2575,Z6829,Z2575,Z2575⟩,⟨Z3726,(R Z7748 u108 108),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R (R Z7769 u99 99) u108 108),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4903 u62 62) u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z6000,Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6840,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4171 u48 48),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1095,Z5225,Z1095,Z1095⟩,⟨Z1950,Z6188,Z1950,Z1950⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7121 u108 108),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4502 u60 60),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1228 84),Z5514,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2170,Z6444,Z2170,Z2170⟩,⟨Z3082,(R Z7362 u99 99),Z3082,Z3082⟩⟩,⟨⟨Z504,Z4777,Z504,Z504⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5706 u60 60) u63 63),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2362 109),Z6606,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R Z7612 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3979,Z7809,(R u65 Z31 65)⟩,⟨Z934,(R Z5100 u62 62),Z934,Z934⟩,⟨(R Z1791 u39 39),Z6046,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u84 Z2664 84),Z6876,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z232 65),Z4230,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1136,(R Z5276 u63 63),Z1136,Z1136⟩,⟨Z1973,Z6244,Z1973,Z1973⟩,⟨Z2942,Z7177,Z2942,Z2942⟩⟩,⟨⟨(R Z378 u16 16),(R Z4602 u48 48),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1310,(R Z5550 u63 63),Z1310,Z1310⟩,⟨Z2209,Z6476,Z2209,Z2209⟩,⟨(R Z3206 u128 128),(R Z7505 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u76 Z546 76),Z4816,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1492 93),(R Z5797 u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2470 80),Z6656,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3506,(R Z7654 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),(R Z5133 u48 48),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1833,Z6080,Z1833,Z1833⟩,⟨Z2769,Z6982,Z2769,Z2769⟩⟩,⟨⟨Z276,(R Z4351 u48 48),Z276,Z276⟩,⟨Z1165,(R (R Z5306 u48 48) u63 63),Z1165,Z1165⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6356,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2989,Z7249,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z397 80),(R Z4676 u48 48),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1358,(R (R Z5586 u62 62) u63 63),Z1358,Z1358⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z6520,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3323,(R Z7534 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4842,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5845 u48 48) u62 62),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6692,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3593,(R Z7688 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1035 84),(R Z5177 u63 63),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u103 Z2829 103),(R Z7044 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z298,Z4435,Z298,Z298⟩,⟨Z1196,(R Z5472 u63 63),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z6410,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3034,Z7320,Z3034,Z3034⟩⟩,⟨⟨Z476,(R (R Z4728 u60 60) u63 63),Z476,Z476⟩,⟨Z1403,(R (R Z5650 u60 60) u62 62),Z1403,Z1403⟩,⟨(R u109 Z2321 109),Z6564,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,Z7576,Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),(R Z4873 u60 60),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),Z5958,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z6798,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3647,(R Z7715 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R (R Z7776 u99 99) u108 108),(R u65 Z19 65)⟩,⟨Z900,Z5066,Z900,Z900⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z6848 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4182 u62 62),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1111,Z5237,Z1111,Z1111⟩,⟨Z1957,(R Z6198 u99 99),Z1957,Z1957⟩,⟨(R u56 Z2856 56),Z7131,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z354,Z4553,Z354,Z354⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5519 u62 62),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2182,Z6452,Z2182,Z2182⟩,⟨(R Z3100 u128 128),(R Z7366 u99 99),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z525,(R Z4783 u63 63),Z525,Z525⟩,⟨(R u29 Z1470 29),(R Z5758 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2381,Z6614,Z2381,Z2381⟩,⟨Z3464,Z7635,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3991,(R Z7825 u108 108),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z5109,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,Z6054,Z1821,Z1821⟩,⟨(R u84 Z2674 84),Z6921,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z250,(R Z4242 u60 60),Z250,Z250⟩,⟨Z1142,(R Z5282 u60 60),Z1142,Z1142⟩,⟨(R u103 Z2006 103),Z6256,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7218 u99 99),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z382,(R Z4611 u60 60),Z382,Z382⟩,⟨Z1323,(R Z5557 u62 62),Z1323,Z1323⟩,⟨Z2231,Z6484,Z2231,Z2231⟩,⟨Z3255,Z7510,Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4823 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1496 93),(R Z5802 u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z6664,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3533,(R Z7658 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),Z5150,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1837,Z6090,Z1837,Z1837⟩,⟨Z2779,(R (R Z7002 u99 99) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z285,Z4370,Z285,Z285⟩,⟨Z1171,Z5424,Z1171,Z1171⟩,⟨(R u56 Z2046 56),(R Z6368 u99 99),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2994,(R (R Z7258 u99 99) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4698 u48 48) u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5618,Z1368,Z1368⟩,⟨(R u45 Z2302 45),(R Z6536 u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,Z7541,Z3333,Z3333⟩⟩,⟨⟨(R Z692 u16 16),(R Z4847 u62 62),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,(R (R Z5852 u62 62) u63 63),Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6719,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,Z7694,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1039 84),(R Z5182 u63 63),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6142 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2833 103),(R Z7086 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z305,(R Z4451 u48 48),Z305,Z305⟩,⟨Z1200,(R Z5478 u60 60),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6418,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3041,(R Z7334 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R Z483 u12 12),Z4753,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1408,(R Z5671 u63 63),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R (R Z6576 u99 99) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R Z7588 u99 99),Z3395,Z3395⟩⟩,⟨⟨Z776,(R Z4886 u60 60),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5974,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6819,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,(R Z7735 u99 99),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,(R Z7783 u99 99),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z5071 u62 62),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1761,Z6016,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R Z6853 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4194,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1118,Z5251,Z1118,Z1118⟩,⟨Z1964,Z6210,Z1964,Z1964⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7140 u99 99),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z360,(R Z4583 u62 62),Z360,Z360⟩,⟨(R u93 Z1281 93),(R Z5529 u60 60),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u108 108),(R Z6460 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7390,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z532,Z4803,Z532,Z532⟩,⟨(R u93 Z1484 93),(R Z5774 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6630 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3493,Z7641,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3996,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z970 84),Z5118,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1825,Z6062,Z1825,Z1825⟩,⟨(R u113 Z2713 113),Z6951,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,Z4316,Z261,Z261⟩,⟨Z1146,(R Z5295 u60 60),Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6270,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2978,Z7230,Z2978,Z2978⟩⟩,⟨⟨Z386,(R Z4619 u63 63),Z386,Z386⟩,⟨Z1343,(R Z5574 u60 60),Z1343,Z1343⟩,⟨(R (R Z2239 u99 99) u108 108),Z6496,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z3260 u128 128),(R Z7515 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4831,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z5808 u48 48) u60 60),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u49 Z2498 49),Z6676,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3564,Z7664,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,(R Z4043 u62 62),Z87,Z87⟩,⟨(R u84 Z1027 84),(R Z5155 u62 62),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1860,Z6102,Z1860,Z1860⟩,⟨(R Z2783 u120 120),Z7011,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z290,Z4388,Z290,Z290⟩,⟨Z1180,(R Z5438 u48 48),Z1180,Z1180⟩,⟨(R u103 Z2058 103),Z6378,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7269,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4703 u48 48) u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R Z5623 u62 62),Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z6546,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R Z7548 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z708 80),Z4862,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R (R Z5861 u60 60) u63 63),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R Z6724 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3632,(R Z7699 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5190 u60 60) u62 62),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z6150,Z1936,Z1936⟩,⟨(R u56 Z2843 56),Z7107,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4466 u63 63),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u56 Z1205 56),(R Z5494 u48 48),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2150,Z6426,Z2150,Z2150⟩,⟨Z3045,Z7343,Z3045,Z3045⟩⟩,⟨⟨Z491,Z4759,Z491,Z491⟩,⟨Z1413,(R Z5678 u62 62),Z1413,Z1413⟩,⟨(R u45 Z2334 45),(R Z6584 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3417,(R Z7597 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4891 u60 60),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5984,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6824,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3715,Z7742,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7798 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),Z5092,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1786 u39 39),Z6030,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2626 u99 99),(R Z6863 u108 108),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z194,Z4216,Z194,Z194⟩,⟨Z1132,Z5270,Z1132,Z1132⟩,⟨Z1968,Z6220,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R Z7152 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z369,(R Z4588 u63 63),Z369,Z369⟩,⟨(R u93 Z1293 93),Z5545,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2191,(R Z6468 u108 108),Z2191,Z2191⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7501,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4808 u48 48),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1488 93),(R (R Z5782 u48 48) u63 63),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z6638 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,Z7646,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,(R Z5125 u62 62),Z988,Z988⟩,⟨Z1829,Z6070,Z1829,Z1829⟩,⟨Z2731,Z6974,Z2731,Z2731⟩⟩,⟨⟨Z267,Z4334,Z267,Z267⟩,⟨Z1155,(R Z5301 u62 62),Z1155,Z1155⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6280,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2985,(R Z7239 u99 99),Z2985,Z2985⟩⟩,⟨⟨Z392,(R Z4662 u60 60),Z392,Z392⟩,⟨Z1354,(R (R Z5579 u48 48) u62 62),Z1354,Z1354⟩,⟨(R (R Z2264 u12 12) u48 48),Z6512,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3318,Z7525,Z3318,Z3318⟩⟩,⟨⟨Z618,(R Z4836 u62 62),Z618,Z618⟩,⟨(R u29 Z1506 29),(R (R Z5815 u60 60) u63 63),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),Z6682,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,(R Z7670 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1031 84),(R Z5162 u60 60),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1867 u99 99),Z6118,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2787,(R Z7018 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z294,(R Z4410 u60 60),Z294,Z294⟩,⟨Z1186,(R Z5449 u48 48),Z1186,Z1186⟩,⟨(R u103 Z2065 103),Z6394,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3030,(R Z7311 u99 99),Z3030,Z3030⟩⟩,⟨⟨Z455,(R (R Z4707 u48 48) u63 63),Z455,Z455⟩,⟨Z1395,(R Z5642 u63 63),Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z6554,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,Z7568,Z3359,Z3359⟩⟩,⟨⟨Z715,(R Z4867 u63 63),Z715,Z715⟩,⟨(R u93 Z1591 93),(R (R (R Z5868 u48 48) u62 62) u63 63),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z6770 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,Z7707,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z148,Z4162,Z148,Z148⟩,⟨(R u93 Z1082 93),Z5213,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z6178,Z1945,Z1945⟩,⟨(R u56 Z2847 56),Z7116,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u103 Z336 103),Z4492,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u32 Z1215 32),(R (R Z5501 u48 48) u62 62),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2157,Z6434,Z2157,Z2157⟩,⟨Z3049,(R Z7353 u99 99),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z499 76),(R Z4766 u62 62),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1443,(R (R Z5699 u48 48) u60 60),Z1443,Z1443⟩,⟨(R u109 Z2357 109),(R Z6592 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,(R Z7601 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R (R u80 Z827 80) u96 96),(R (R Z4896 u48 48) u62 62),(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨Z1723,Z5992,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6830 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3729,(R Z7749 u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R Z7770 u99 99),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5058,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z6002 u108 108),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6841 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4172 u48 48),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1102,Z5229,Z1102,Z1102⟩,⟨Z1951,Z6192,Z1951,Z1951⟩,⟨(R u56 Z2853 56),(R Z7128 u99 99),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4506 u62 62),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,Z5515,Z1230,Z1230⟩,⟨Z2171,Z6449,Z2171,Z2171⟩,⟨Z3087,(R (R Z7363 u99 99) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z510,(R Z4779 u48 48),Z510,Z510⟩,⟨(R u84 Z1454 84),(R (R Z5707 u62 62) u63 63),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2363 109),Z6608,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,Z7625,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3982,Z7810,(R u65 Z32 65)⟩,⟨Z936,(R Z5101 u63 63),Z936,Z936⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨Z2668,Z6905,Z2668,Z2668⟩⟩,⟨⟨Z244,(R Z4234 u48 48),Z244,Z244⟩,⟨Z1137,Z5278,Z1137,Z1137⟩,⟨Z1974,Z6246,Z1974,Z1974⟩,⟨Z2946,Z7203,Z2946,Z2946⟩⟩,⟨⟨(R Z379 u16 16),(R Z4603 u48 48),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1315,Z5553,Z1315,Z1315⟩,⟨Z2211,Z6478,Z2211,Z2211⟩,⟨(R Z3207 u128 128),Z7506,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u76 Z547 76),Z4819,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1493 93),(R Z5799 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2476 80),Z6658,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3527,(R Z7655 u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1020 84),(R Z5135 u60 60),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1834,Z6082,Z1834,Z1834⟩,⟨Z2770,(R Z6992 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z277,(R Z4352 u48 48),Z277,Z277⟩,⟨Z1167,(R (R Z5310 u60 60) u62 62),Z1167,Z1167⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨Z2990,(R Z7250 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z399 80),(R Z4686 u62 62),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1359,(R Z5593 u48 48),Z1359,Z1359⟩,⟨(R u45 Z2297 45),Z6524,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3324,(R Z7535 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4843,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5846 u48 48) u63 63),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3594,Z7689,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1036 84),(R Z5178 u48 48),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6134 u99 99),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2830 103),Z7056,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z299,Z4442,Z299,Z299⟩,⟨Z1197,Z5474,Z1197,Z1197⟩,⟨(R u109 Z2110 109),Z6412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3035,(R Z7323 u99 99),Z3035,Z3035⟩⟩,⟨⟨Z478,(R (R Z4730 u62 62) u63 63),Z478,Z478⟩,⟨Z1404,(R (R Z5651 u60 60) u63 63),Z1404,Z1404⟩,⟨(R u109 Z2322 109),(R Z6570 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z7578,Z3385,Z3385⟩⟩,⟨⟨(R Z748 u16 16),(R Z4874 u62 62),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5962,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u113 Z2549 113),(R Z6799 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,Z7725,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R (R Z7777 u99 99) u108 108),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),Z5067,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1756,Z6010,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R (R Z6849 u99 99) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4183 u62 62),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨Z1961,(R Z6200 u99 99),Z1961,Z1961⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7137 u99 99),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z356,Z4556,Z356,Z356⟩,⟨Z1254,Z5522,Z1254,Z1254⟩,⟨(R Z2183 u108 108),Z6454,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7370 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z528,Z4799,Z528,Z528⟩,⟨(R u29 Z1474 29),(R Z5759 u62 62),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6616,Z2382,Z2382⟩,⟨Z3488,(R Z7636 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3992,Z7835,(R u1 Z37 1)⟩,⟨(R u84 Z967 84),(R Z5110 u48 48),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,Z6055,Z1822,Z1822⟩,⟨(R Z2675 u120 120),(R Z6925 u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z251,(R Z4246 u62 62),Z251,Z251⟩,⟨Z1143,(R Z5283 u62 62),Z1143,Z1143⟩,⟨(R u103 Z2007 103),(R Z6258 u99 99),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2973,Z7227,Z2973,Z2973⟩⟩,⟨⟨Z383,(R Z4614 u62 62),Z383,Z383⟩,⟨Z1327,(R Z5567 u48 48),Z1327,Z1327⟩,⟨(R (R Z2236 u99 99) u108 108),Z6486,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3257,Z7512,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z593 76),(R Z4824 u62 62),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1497 93),(R Z5804 u60 60),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),Z6666,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3536,(R Z7660 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),Z5151,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1838,Z6092,Z1838,Z1838⟩,⟨Z2780,(R Z7004 u99 99),Z2780,Z2780⟩⟩,⟨⟨Z286,Z4374,Z286,Z286⟩,⟨Z1172,Z5425,Z1172,Z1172⟩,⟨(R u56 Z2049 56),Z6370,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2996,(R Z7259 u99 99),Z2996,Z2996⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4699 u48 48) u60 60),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5619,Z1369,Z1369⟩,⟨(R u45 Z2303 45),Z6538,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,Z7543,Z3335,Z3335⟩⟩,⟨⟨(R Z694 u16 16),(R Z4848 u63 63),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z5854 u48 48) u60 60),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2519 113),Z6720,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,Z7695,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1040 84),(R (R Z5184 u48 48) u60 60),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6144 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2835 u120 120),Z7087,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z308,(R Z4452 u48 48),Z308,Z308⟩,⟨Z1201,(R Z5479 u62 62),Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,Z7335,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z486 76),Z4755,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1409,Z5674,Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z6578 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3405,Z7589,Z3405,Z3405⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4887 u62 62),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6820 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3691,(R Z7736 u99 99),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7789 u99 99),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),Z5088,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1762,Z6018,Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R Z6856 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4202,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1119,Z5252,Z1119,Z1119⟩,⟨Z1965,Z6212,Z1965,Z1965⟩,⟨(R u56 Z2863 56),(R Z7141 u99 99),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z363,(R Z4584 u62 62),Z363,Z363⟩,⟨(R u93 Z1286 93),(R Z5530 u62 62),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6462,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7489,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),Z4804,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5778 u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z6632 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3495,(R Z7643 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),Z5121,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1826,Z6064,Z1826,Z1826⟩,⟨(R u113 Z2714 113),Z6959,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z262,Z4318,Z262,Z262⟩,⟨Z1147,(R Z5296 u62 62),Z1147,Z1147⟩,⟨(R u103 Z2019 103),Z6272,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2979,(R Z7231 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z387 80),(R Z4654 u48 48),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1347,(R Z5575 u62 62),Z1347,Z1347⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6498 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3261 u128 128),(R Z7522 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4832,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z5809 u48 48) u62 62),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u113 Z2506 113),Z6678,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R Z7667 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u63 63),Z88,Z88⟩,⟨(R u84 Z1028 84),(R Z5156 u63 63),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1863,Z6104,Z1863,Z1863⟩,⟨(R Z2784 u120 120),Z7013,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z291,(R Z4402 u48 48),Z291,Z291⟩,⟨Z1181,Z5444,Z1181,Z1181⟩,⟨(R u103 Z2060 103),Z6382,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3026,(R Z7272 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4704 u48 48) u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z5624 u63 63),Z1381,Z1381⟩,⟨(R u109 Z2314 109),Z6548,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z7550 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z710 80),(R Z4863 u48 48),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1565 29),(R (R Z5862 u62 62) u63 63),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,(R Z7701 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z5191 u60 60) u63 63),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨(R u56 Z2844 56),Z7108,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4479,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u32 Z1209 32),(R Z5496 u60 60),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2151,Z6428,Z2151,Z2151⟩,⟨Z3046,(R Z7344 u99 99),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z496 76),Z4762,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u32 Z1414 32),(R Z5693 u48 48),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2336 45),(R Z6586 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R (R Z7598 u99 99) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4892 u62 62),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5986,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6825,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3719,Z7743,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7799 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z924 84),Z5096,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1787 u39 39),Z6034,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,(R Z6864 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4218,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,Z5271,Z1133,Z1133⟩,⟨Z1969,Z6228,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R Z7154 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z372,Z4594,Z372,Z372⟩,⟨Z1304,(R Z5546 u48 48),Z1304,Z1304⟩,⟨Z2197,Z6470,Z2197,Z2197⟩,⟨Z3201,Z7502,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z542 76),(R Z4810 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),(R (R Z5786 u60 60) u62 62),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6640 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3501,Z7649,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),Z5128,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1830,Z6072,Z1830,Z1830⟩,⟨Z2734,(R Z6975 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z268,Z4336,Z268,Z268⟩,⟨Z1158,(R Z5302 u63 63),Z1158,Z1158⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6288,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2986,Z7240,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z393 80),(R Z4670 u63 63),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1355,(R (R Z5580 u48 48) u63 63),Z1355,Z1355⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),Z6514,(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,⟨Z3319,(R Z7531 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4837 u63 63),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5816 u62 62) u63 63),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z6683,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3582,(R Z7671 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1032 84),(R Z5163 u62 62),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6120,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7020 u108 108),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z295,(R Z4415 u62 62),Z295,Z295⟩,⟨Z1191,Z5464,Z1191,Z1191⟩,⟨Z2069,Z6402,Z2069,Z2069⟩,⟨Z3031,Z7312,Z3031,Z3031⟩⟩,⟨⟨Z459,(R (R Z4708 u48 48) u63 63),Z459,Z459⟩,⟨Z1396,(R (R Z5644 u48 48) u60 60),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z6558,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R Z7569 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z722,Z4869,Z722,Z722⟩,⟨(R u93 Z1592 93),(R (R (R Z5872 u60 60) u62 62) u63 63),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z6772 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R Z7712 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4166,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1083 93),Z5216,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z6184,Z1946,Z1946⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7118,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4494 u48 48),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 (R u32 Z1216 32) 56),(R (R Z5502 u48 48) u63 63),(R u56 (R u32 Z1216 32) 56),(R u56 (R u32 Z1216 32) 56)⟩,⟨Z2158,Z6436,Z2158,Z2158⟩,⟨Z3050,Z7354,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z500 76),(R Z4767 u63 63),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5700 u48 48) u62 62),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2358 109),(R Z6596 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3454,(R Z7602 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4897 u48 48) u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1725,(R Z5994 u99 99),Z1725,Z1725⟩,⟨(R u49 Z2577 49),Z6831,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3756,(R Z7750 u108 108),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29581 ok29581)
