import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 1062952877763674252) (lf 1116998271643877440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027415695) (lf 8264916056523206393896) (lf 14027415695) (lf 14027415695)) (node (lf 9150666052579048063176) (lf 2097307) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 8855220860888101011472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 9150593961442522431532) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1080995317913796782) (lf 127550328324104) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801122309) (lf 900827137522073616) (lf 46732801122309) (lf 46732801122309)) (node (lf 532543) (lf 109962706092076) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 7822338327135587500096) (lf 1810525) (lf 1810525)) (node (lf 9298262528114529304756) (lf 90169483231246) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88859811084653856798556166) (lf 878301993499017246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 140747891376140) (lf 7852630117) (lf 7852630117)) (node (lf 210014640652350) (lf 108864805060676) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 1080981571400237142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071971074081079438) (lf 9297969753449839362088) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68726792478765) (lf 1130517868833275972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953542185) (lf 7822284257551779889168) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650899) (lf 8265042160611307880494) (lf 16577650899) (lf 16577650899)) (node (lf 141303419347177) (lf 114354578456584) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 11677319203) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 9150666034429723279432) (lf 6510338079) (lf 6510338079)) (node (lf 136905775308983) (lf 11006148630) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 31338833174565) (lf 918826688060915747) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 7527028273677414498334) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 137999849668630) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9482761497348356702400) (lf 135255500439656) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 16308920467) (lf 112159850332176) (lf 16308920467) (lf 16308920467)) (node (lf 12396716465226405969936) (lf 9150485872852442087464) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104127639757) (lf 140754334302278) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 3277173) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548467) (lf 9298275985030361579536) (lf 1548467) (lf 1548467)) (node (lf 1843413) (lf 7822284277342989189172) (lf 1843413) (lf 1843413)) (node (lf 16577880275) (lf 1107999865461932040) (lf 16577880275) (lf 16577880275))) (node (node (lf 1843393) (lf 13423370312) (lf 1843393) (lf 1843393)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 17248821471) (lf 9150666047623862812768) (lf 17248821471) (lf 17248821471)) (node (lf 1693419988264583224) (lf 11006312484) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 127554691580068) (lf 878301994438541356) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663115) (lf 7527082316872943042590) (lf 1663115) (lf 1663115)) (node (lf 16577847527) (lf 1130537657895387172) (lf 16577847527) (lf 16577847527)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 108862792384647) (lf 3260743) (lf 108862792384647) (lf 108862792384647)) (node (lf 1098981675319574692) (lf 6715371526736136437776) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728595) (lf 7527082324569524437036) (lf 1728595) (lf 1728595)) (node (lf 9298240007368015970476) (lf 1130538762373087342) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575925) (lf 95668786282536) (lf 4362575925) (lf 4362575925)) (node (lf 12765570287955020955674) (lf 8265006136212335362102) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 139104664576213) (lf 107761535320076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414891845003001860) (lf 16107044899) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 117661166649416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 127553751547912) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 134151559610406) (lf 2056427) (lf 2056427))) (node (node (lf 59926403964965) (lf 1116988373152940067) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 9150485867354883948574) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205353373736) (lf 13154607172) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211543) (lf 9003056051943247773766) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 954873085252239432) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845521) (lf 7822203205952626606120) (lf 16040845521) (lf 16040845521)) (node (lf 9150666052579047833768) (lf 114354578456603) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42334217674763) (lf 3391835) (lf 42334217674763) (lf 42334217674763)) (node (lf 104465887019174) (lf 7527082309176361648144) (lf 104465887019174) (lf 104465887019174)) (node (lf 14832804037) (lf 7379517380278345973806) (lf 14832804037) (lf 14832804037)) (node (lf 62129856913489) (lf 891803990382395400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371475) (lf 1080971122617221136) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 9150503900445091135552) (lf 6241820749) (lf 6241820749)) (node (lf 8121147495) (lf 114358739402766) (lf 8121147495) (lf 8121147495))) (node (node (lf 127005338443943) (lf 954870333990141982) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 131956428636256) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 16845488142) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751857) (lf 17181474884) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 1117015860944044067) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 7896026211044618059816) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 1130537660042870852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401546) (lf 3211625) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11511056563710617616424) (lf 7527172381168909221904) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1108007568553951430) (lf 8855355985369596788782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464107210014928) (lf 936856480001851400) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551816850382935736334) (lf 12080930868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 175926223011896) (lf 105565196386356) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843423) (lf 8855392030659290234956) (lf 1843423) (lf 1843423)) (node (lf 1117028513516142774) (lf 13959299094) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 57728185999399) (lf 963862690173468712) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 9150341752166807830558) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 16844783638) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 135255903092846) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 29140480991253) (lf 131951059927056) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 8855355982071061905448) (lf 14027432137) (lf 14027432137)) (node (lf 132507057823949) (lf 1130537660848177232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564851) (lf 98966650126366) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 7527172400960118521908) (lf 16711950537) (lf 16711950537)) (node (lf 2007157) (lf 140753058463752) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 14227767331) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 136351656640566) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821457) (lf 91269867290632) (lf 17248821457) (lf 17248821457)) (node (lf 136905775554793) (lf 127554355527716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400875) (lf 954870334929666092) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 9150395795362336374814) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 91269867438118) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 1153030369411907652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061023700435124228) (lf 3457353) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134153036538020) (lf 7895963147455695224848) (lf 134153036538020) (lf 134153036538020)) (node (lf 16309199059) (lf 7084369473998944649260) (lf 16309199059) (lf 16309199059)) (node (lf 7584211051) (lf 140753998405750) (lf 7584211051) (lf 7584211051))) (node (node (lf 1225023080250851340) (lf 3506559) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8389107765) (lf 109962437656616) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 9150485880549023481910) (lf 2056413) (lf 2056413)) (node (lf 139104933028053) (lf 129751768203276) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99517145063557) (lf 16644333688) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 138551887888456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 135250333057032) (lf 1892515) (lf 1892515)) (node (lf 1711436585662906428) (lf 140748628885542) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 11068532865973856059428) (lf 954870335466537012) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323533) (lf 9298113863140357341214) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 13959913552) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408159) (lf 9003056057440805912656) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 11142328842320922066958) (lf 954875284275494988) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13624729743) (lf 9150368779262130241576) (lf 13624729743) (lf 13624729743)) (node (lf 16040960235) (lf 138004682096696) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217674757) (lf 3408225) (lf 42334217674757) (lf 42334217674757)) (node (lf 135252682399910) (lf 9297969740255699828752) (lf 135252682399910) (lf 135252682399910)) (node (lf 1098999269653364932) (lf 9150404811357684154414) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792662138960) (lf 13288128520) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10256632915856606773254) (lf 10940039198) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 9298122889031309770816) (lf 16980386013) (lf 16980386013)) (node (lf 7986896983) (lf 135249460641806) (lf 7986896983) (lf 7986896983))) (node (node (lf 127005875364007) (lf 1116999920575774750) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 138554572243056) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1269780) (lf 15638241477) (lf 15638241477)) (node (lf 141304224686273) (lf 17181491270) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 2483134469) (lf 2483134469)) (node (lf 3557187603) (lf 86871082516496) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192781) (lf 7896071247040891846696) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792429613) (lf 936857584546742342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 17043571204107) (lf 3211631) (lf 17043571204107) (lf 17043571204107)) (node (lf 499755) (lf 8855355968876922372112) (lf 499755) (lf 499755)) (node (lf 1761493) (lf 9150548926545760272430) (lf 1761493) (lf 1761493)) (node (lf 1153054011731804368) (lf 140750642249736) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12819095695) (lf 12214362166) (lf 12819095695) (lf 12819095695)) (node (lf 1597507) (lf 117659824472116) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297)) (node (lf 1112522164304265398) (lf 17180327958) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 57727112224777) (lf 1080956280485314600) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 7822194193255813709854) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 138004682096662) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 936856480001851448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 6641539514444890226704) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 9298113868637915480104) (lf 16174948553) (lf 16174948553)) (node (lf 132507057627309) (lf 1130533264412213352) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671480967) (lf 3375485) (lf 10671480967) (lf 10671480967)) (node (lf 1466539) (lf 112160789856286) (lf 1466539) (lf 1466539)) (node (lf 1117015867253227720) (lf 8265060178308352278580) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68727597867061) (lf 140746883760140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368227) (lf 14362001443) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 3758317576) (lf 843877) (lf 843877)) (node (lf 16712130793) (lf 135250937036836) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745468587) (lf 1135014320024813612) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 8264961087021922041886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642341) (lf 1044926383417786406) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375377) (lf 1153035866970128452) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152083120300038) (lf 3391821) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339772698647) (lf 7379472327789397770256) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 8265006130714777223212) (lf 16309182611) (lf 16309182611)) (node (lf 13503521126143666995246) (lf 140746883694600) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 114908697059469) (lf 9664225296) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980123837) (lf 123156577386536) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 8855401025763917086774) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 882782497342423052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229436549) (lf 16912449603) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 131955086458956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 9395462156) (lf 1990851) (lf 1990851)) (node (lf 141304224719069) (lf 13288128568) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 95119232770189) (lf 864791194952532022) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9298167906335885885470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388489) (lf 15838961772) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522847) (lf 1153055658985029712) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 1597575) (lf 1597575)) (node (lf 131403384971407) (lf 963886881576763476) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 7527082322370501181480) (lf 16040648847) (lf 16040648847)) (node (lf 9224444023324234301610) (lf 17181925432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136309) (lf 8855256889685120040976) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672326) (lf 7896071250339426730030) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192107217) (lf 16509747208) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256777044239291965446) (lf 13087604776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819226783) (lf 112161863598126) (lf 12819226783) (lf 12819226783)) (node (lf 1135030266232471756) (lf 8855355999663247949896) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 113038991888536552793096246) (lf 458772) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486285992611741450374) (lf 819747502097350696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101424440460528091144) (lf 6641584558137745408030) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676901) (lf 138004279394324) (lf 15906676901) (lf 15906676901)) (node (lf 1157563659344281824) (lf 135253889826896) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 98965710602256) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 7822320299542938452008) (lf 53331750363153) (lf 53331750363153)) (node (lf 110016382146554406048989228) (lf 1130533262130511942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603750407) (lf 3375473) (lf 25840603750407) (lf 25840603750407)) (node (lf 516123) (lf 9150539902853831098384) (lf 516123) (lf 516123)) (node (lf 1761481) (lf 9150666020136072118318) (lf 1761481) (lf 1761481)) (node (lf 7986896947) (lf 1107994367903711240) (lf 7986896947) (lf 7986896947))) (node (node (lf 1843359) (lf 12885450816) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 138550545711156) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 9298167936022699835476) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440295481) (lf 140751447654422) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10920940896786378424328) (lf 783720904101576748) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679563) (lf 7379481342685233922078) (lf 1679563) (lf 1679563)) (node (lf 16040927463) (lf 11007123492) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 140751447654456) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 8855148803294062952464) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178579145) (lf 9150593959243499175976) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 2056363) (lf 131951999451166) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 9298167918430513791028) (lf 761883) (lf 761883)) (node (lf 64328208916533) (lf 738667308461096972) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 29140078370853) (lf 15033172003) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 136352327729216) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 138001863180296) (lf 1892581) (lf 1892581)) (node (lf 17249018089) (lf 1153049058962374692) (lf 17249018089) (lf 17249018089))) (node (node (lf 15772016811) (lf 900815587817930787) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 7896071241543333707806) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 140754334040102) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490065) (lf 8560226107782356140102) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 7084333429808762830864) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 8265060173910305767468) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 180232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 878294295977984016) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 9150666024534118629430) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618513108) (lf 1153035863212032012) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8412526037914533249156) (lf 774708756708950046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 123159530176596) (lf 15503909063) (lf 15503909063)) (node (lf 7315726437) (lf 85221546852364) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345000124) (lf 15972810808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130303739076749) (lf 1116999922186387510) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 6641602578033813061672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 16375832692) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260709) (lf 1153056760912593012) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 1116999922857476160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966988999) (lf 6641611585233067819048) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052579048063144) (lf 2097403) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 9150368766067990708240) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916741) (lf 9298167914032467279916) (lf 14295916741) (lf 14295916741)) (node (lf 1974385) (lf 11006148616) (lf 1974385) (lf 1974385))) (node (node (lf 1243022085866012676) (lf 918841536031588368) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4228309039) (lf 112161729380396) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 7896125303430559924288) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040562678857908) (lf 91268994875406) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88859811120682653817520134) (lf 878307491057238046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 131955757547606) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 140754333827084) (lf 7315693637) (lf 7315693637)) (node (lf 210014640521278) (lf 114362363281476) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 1117010368419266646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978771065159822) (lf 7084369471799921393704) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 59930564993069) (lf 1044942876092203076) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 774698310208405636) (lf 3260771) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524816023605) (lf 8855301925681393827856) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038151) (lf 9150485876150976970798) (lf 14967038151) (lf 14967038151)) (node (lf 132507057856721) (lf 127550328602632) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 11678277678) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 136351119769646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778327) (lf 9298239987019668127816) (lf 778327) (lf 778327)) (node (lf 135805995245751) (lf 891803990382395414) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 22542605918217) (lf 918841537642201128) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 7822176178857304195102) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1269782) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 17181769832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 107763146522757) (lf 3408193) (lf 107763146522757) (lf 107763146522757)) (node (lf 8929043885775664726162) (lf 116557896908816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755344) (lf 9298059825442386935848) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 139104127639725) (lf 1044949473161969744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (node (lf 1548459) (lf 92369580261406) (lf 1548459) (lf 1548459)) (node (lf 16711852233) (lf 8265006135112823734324) (lf 16711852233) (lf 16711852233)) (node (lf 16577880243) (lf 140751447654408) (lf 16577880243) (lf 16577880243))) (node (node (lf 15101075601) (lf 13690830883) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 9298240000213807661152) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988264484920) (lf 107763145932836) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 127554691580068) (lf 900827139401121836) (lf 127554691580068) (lf 127554691580068)) (node (lf 1679437) (lf 7896017198347805163550) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 140754334023716) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 8560181070686570725444) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 22541129293829) (lf 22541129293829)) (node (lf 134153036538034) (lf 7084306408210998558736) (lf 134153036538034) (lf 134153036538034)) (node (lf 5839167571) (lf 7822230229749414133804) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 1130538762775740532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1224988445433233416) (lf 3408255) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362575917) (lf 98967321215016) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 8855301946572114755638) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 108861046964236) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413531813) (lf 16107044931) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 123158724870216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 138004279394312) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 135251071254566) (lf 2072701) (lf 2072701))) (node (node (lf 33538124849165) (lf 819754099167117364) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 7822338308443889827870) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 16845930564) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277079) (lf 9076843028238220197958) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 963880284506996808) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988943) (lf 7895990182247599030312) (lf 14966988943) (lf 14966988943)) (node (lf 9150666052578913616040) (lf 127553751547960) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 24740152582149) (lf 3539291) (lf 24740152582149) (lf 24740152582149)) (node (lf 1107989974220161190) (lf 7822230214356251344912) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16443482325) (lf 7527091332868290822190) (lf 16443482325) (lf 16443482325)) (node (lf 62129722695761) (lf 140748628738056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30238650327047) (lf 1116999919636250640) (lf 30238650327047) (lf 30238650327047)) (node (lf 516143) (lf 131952938975276) (lf 516143) (lf 516143)) (node (lf 8389369941) (lf 9150539929242110165056) (lf 8389369941) (lf 8389369941)) (node (lf 8121147479) (lf 127552879132686) (lf 8121147479) (lf 8121147479))) (node (node (lf 100616656707719) (lf 963877533244899358) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 136354475212896) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 78069083889678) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751841) (lf 114362497499206) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 1117015865977405536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 8264961092519480180776) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 1130538759554515012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 3309929) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11511308765289750364200) (lf 8855337954478412857360) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101255893) (lf 9150503890549486485550) (lf 15101255893) (lf 15101255893)) (node (lf 1153054011731837160) (lf 1044942872669356040) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960982613777399830) (lf 12080144436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559295) (lf 109963242962996) (lf 17248559295) (lf 17248559295)) (node (lf 1827031) (lf 9150539935839179931724) (lf 1827031) (lf 1827031)) (node (lf 1117028513516011702) (lf 15570108438) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 57727112241161) (lf 963877533915988008) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 9297915704756752678942) (lf 15638012101) (lf 15638012101)) (node (lf 7047274535) (lf 138001863180310) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 17181818990) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 136349106503696) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 9150503887250951602216) (lf 15101206733) (lf 15101206733)) (node (lf 132507057823917) (lf 1107999867945271376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480971) (lf 3539321) (lf 10671480971) (lf 10671480971)) (node (lf 1564843) (lf 100066161770526) (lf 1564843) (lf 1564843)) (node (lf 1843401) (lf 8855337974269622157364) (lf 1843401) (lf 1843401)) (node (lf 68727329415221) (lf 140753998102536) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 14228414548) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 138550679928886) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843409) (lf 137999849668616) (lf 1843409) (lf 1843409)) (node (lf 16712130805) (lf 129753378816036) (lf 16712130805) (lf 16712130805))) (node (node (lf 3154485291) (lf 963877534184423468) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 7084369466302363254814) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 137999849816102) (lf 15503777959) (lf 15503777959)) (node (lf 3211535) (lf 8560226106682844512324) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3195211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 8264898028930557345808) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8264961094718503436332) (lf 14295916691) (lf 14295916691)) (node (lf 7584210991) (lf 140754334695542) (lf 7584210991) (lf 7584210991))) (node (node (lf 1225023080250851336) (lf 3539327) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389107757) (lf 112161460944936) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 8265060179407863906358) (lf 1810587) (lf 1810587)) (node (lf 139104933028021) (lf 134149814779916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125906229469349) (lf 16643981379) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 116561923440716) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 138005219033096) (lf 1990891) (lf 1990891)) (node (lf 1711436585126035516) (lf 1153035864956862502) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 11068532857727317475340) (lf 1080962877555081268) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 8265105202209998159902) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915945) (lf 16846028880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 9076843033735778336848) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 1080976073842098252) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681615) (lf 9297942731852075089960) (lf 16040681615) (lf 16040681615)) (node (lf 15906726059) (lf 138005084799032) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220161190) (lf 7084369458605781860368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761367) (lf 7379562416274619760686) (lf 1761367) (lf 1761367)) (node (lf 1657386792527921232) (lf 13959299080) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10256777031044682629126) (lf 10603749406) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 9150593972437638709312) (lf 14832804045) (lf 14832804045)) (node (lf 7986896951) (lf 17181032462) (lf 7986896951) (lf 7986896951))) (node (node (lf 127005875298439) (lf 1135014319085289502) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 138555109113976) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 2056212) (lf 15638241445) (lf 15638241445)) (node (lf 141304224555201) (lf 127557308317776) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 7717953587) (lf 92368640737296) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 8265006128515753967656) (lf 53331750395921) (lf 53331750395921)) (node (lf 59930162339885) (lf 1130517868967493702) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 17043571204103) (lf 3244399) (lf 17043571204103) (lf 17043571204103)) (node (lf 499739) (lf 9150503874056812068880) (lf 499739) (lf 499739)) (node (lf 16711950551) (lf 8855446057362144362542) (lf 16711950551) (lf 16711950551)) (node (lf 1153054011597586640) (lf 936857579513495560) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 999903581552459918) (lf 13087719478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 9298167931624653324364) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 936856480001851414) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999369) (lf 1116985077504344104) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181279307) (lf 8264916051025648255006) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 138005219033110) (lf 7986798663) (lf 7986798663)) (node (lf 3457285) (lf 1044942872669356088) (lf 3457285) (lf 3457285)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 6715326490739862650896) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 8265105207707556298792) (lf 14027399313) (lf 14027399313)) (node (lf 139104127590605) (lf 1130534363923857512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 8265096207105371308084) (lf 778333) (lf 778333)) (node (lf 66528305913909) (lf 9395421196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1400995) (lf 14362632278) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 117660629778496) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 10402332680) (lf 876647) (lf 876647)) (node (lf 141303956283625) (lf 17181212708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11611234443) (lf 878301994572759086) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 8855256897381701435422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642313) (lf 1130531060959739942) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408145) (lf 9076843027138708570180) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152083120300036) (lf 3457357) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 65424767508519) (lf 7527046280379342618640) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 9150449846254446313516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 9529573384) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026940559) (lf 13087408144) (lf 14026940559) (lf 14026940559)) (node (lf 12685058221) (lf 131952670539816) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 8855446061760190873654) (lf 1826971) (lf 1826971)) (node (lf 139104664461493) (lf 1098955282677432332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6641602578041397330052) (lf 16913031292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 136353133035596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 10403020812) (lf 1990819) (lf 1990819)) (node (lf 141304224653533) (lf 13959299128) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 130303739125925) (lf 900827140072210486) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9150666011339979096094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388457) (lf 16846258284) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178789) (lf 1153056758496673872) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1117009268907638868) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845455) (lf 7822230227550390878248) (lf 16040845455) (lf 16040845455)) (node (lf 1941613) (lf 891820488761327684) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737953558569) (lf 9150404794865009737744) (lf 35737953558569) (lf 35737953558569)) (node (lf 12617996332616565440534) (lf 8265006131814288850990) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419363561) (lf 2097160) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 11544059948) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 116559910174766) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 9150503904843137646664) (lf 1826911) (lf 1826911)) (node (lf 136905775538391) (lf 13959299092) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322021408760414342) (lf 864783498371137576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532530700077023240) (lf 6715371534432717832222) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443547845) (lf 138005084798996) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344150720) (lf 17181573200) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 78582687194285503361908741) (lf 3506491) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 16308936883) (lf 100065222246416) (lf 16308936883) (lf 16308936883)) (node (lf 62127843385361) (lf 7896107275837910876200) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091627) (lf 1130537660177088582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 417835) (lf 9298113855443775946768) (lf 417835) (lf 417835)) (node (lf 2040023) (lf 7379517383576880857140) (lf 2040023) (lf 2040023)) (node (lf 16577896691) (lf 140750776483848) (lf 16577896691) (lf 16577896691))) (node (node (lf 15100797073) (lf 13087801408) (lf 15100797073) (lf 15100797073)) (node (lf 1614019) (lf 105565330604086) (lf 1614019) (lf 1614019)) (node (lf 193520556818512) (lf 9298276022413756923988) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528306077753) (lf 140753058463766) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128104447402149) (lf 878297596391964716) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 8264925058224903012382) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 16845668388) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 140753058463800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337380) (lf 9150296708473952649232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 9298167911833444024360) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167116) (lf 140754334580840) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056347) (lf 136350046027806) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 7379562420672666271798) (lf 778315) (lf 778315)) (node (lf 112434528969722038816768052) (lf 1153011673955860492) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29140078338053) (lf 15033720928) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 138551351017536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 108862053597192) (lf 1925349) (lf 1925349)) (node (lf 1153058410315284712) (lf 11140530214) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8633859947400709554314) (lf 900827139535339566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 9150449838557864919070) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807456308923179341512744) (lf 458779) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522833) (lf 9002947965552190685254) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11476770955) (lf 3244369) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258007) (lf 7379481334988652527632) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509879364) (lf 8265096202707324796972) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194287) (lf 107756703105032) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422740499) (lf 774708755769425936) (lf 3422740499) (lf 3422740499)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 7527172407557188288576) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513076) (lf 9529622542) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113556504708) (lf 878296495940796446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 131955623329876) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 1130531059214909452) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513899808129212) (lf 16375513144) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 846771849111306380) (lf 900827140743299136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898083468) (lf 6715389554328785485864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803241) (lf 16846323828) (lf 136905372803241) (lf 136905372803241)) (lf 3309861))))) (node (node (node (node (node (lf 155655) (lf 3260711) (lf 155655) (lf 155655)) (node (lf 1062952877763625100) (lf 1135012670153392192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730823) (lf 6715398561528040243240) (lf 16040730823) (lf 16040730823)) (node (lf 8855486620552901755048) (lf 138001863180344) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 9297942718657935556624) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416787) (lf 8264952088618760306734) (lf 16443416787) (lf 16443416787)) (node (lf 62129856946281) (lf 140748494503944) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678052057092) (lf 954870333050617872) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228309023) (lf 116559775957036) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 8265060184905422045248) (lf 6510321741) (lf 6510321741)) (node (lf 2023543) (lf 9529917454) (lf 2023543) (lf 2023543))) (node (node (lf 100617059377319) (lf 900827138461597726) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 136353804124246) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 747682759824424974) (lf 7315693605) (lf 7315693605)) (node (lf 210014103650366) (lf 127556503011396) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 1135024766928781398) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978771065127054) (lf 7379517376979811090472) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129722662989) (lf 1130531062973005892) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279119913) (lf 9150449830861283524624) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577650887) (lf 7822338317239982850094) (lf 16577650887) (lf 16577650887)) (node (lf 141303419347153) (lf 17180327944) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 138550143057966) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 9298276015816687157320) (lf 6376054815) (lf 6376054815)) (node (lf 135805189939383) (lf 458774) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112241189) (lf 954855490918711336) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 8264898036627138740254) (lf 15638012103) (lf 15638012103)) (node (lf 7449944167) (lf 2056214) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 135255768875116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 117657408552976) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078722576) (lf 7822338313941447966760) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 130307900154029) (lf 1130531063778312272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671497359) (lf 3342711) (lf 10671497359) (lf 10671497359)) (node (lf 1548443) (lf 94568603549726) (lf 1548443) (lf 1548443)) (node (lf 1745097) (lf 9150449850652492824628) (lf 1745097) (lf 1745097)) (node (lf 16309182643) (lf 1099005860212703240) (lf 16309182643) (lf 16309182643))) (node (node (lf 123158188507280) (lf 13690830915) (lf 123158188507280) (lf 123158188507280)) (node (lf 46734412161093) (lf 123157516910646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 9298276029010826690656) (lf 1843421) (lf 1843421)) (node (lf 1693419988130267192) (lf 108862657576996) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 15570641062) (lf 918828892922937388) (lf 15570641062) (lf 15570641062)) (node (lf 59928551710789) (lf 8264952079822667284510) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 11141341222) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 9002902928456405270596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133315338245) (lf 3342663) (lf 40133315338245) (lf 40133315338245)) (node (lf 134152566751396) (lf 7379454313390888255504) (lf 134152566751396) (lf 134152566751396)) (node (lf 5704933395) (lf 8264952087519248678956) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007367613317292) (lf 140753864188020) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10035389073414974177288) (lf 3441023) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389140541) (lf 100066832859176) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 9298023804341949300790) (lf 1810643) (lf 1810643)) (node (lf 134706483601589) (lf 114358605185036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95119098552453) (lf 16107724912) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 131954818023496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 138004682096648) (lf 1990887) (lf 1990887)) (node (lf 1711436585663037532) (lf 17181229094) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 59926403915789) (lf 864790095440904244) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 7896125284738862252062) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404873) (lf 13288824902) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293463) (lf 1153049061244076102) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 11142112669538808283150) (lf 1080973874818842696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040730767) (lf 8264925063722461151272) (lf 16040730767) (lf 16040730767)) (node (lf 7449976939) (lf 138004279394360) (lf 7449976939) (lf 7449976939))) (node (node (lf 42332338626565) (lf 3318163) (lf 42332338626565) (lf 42332338626565)) (node (lf 135252682399922) (lf 8855247882485865283600) (lf 135252682399922) (lf 135252682399922)) (node (lf 16443416773) (lf 7896026214343152943150) (lf 16443416773) (lf 16443416773)) (node (lf 13577312605488510992464) (lf 458760) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830836371463) (lf 1135014318145765392) (lf 47830836371463) (lf 47830836371463)) (node (lf 516127) (lf 136350985551916) (lf 516127) (lf 516127)) (node (lf 8389369933) (lf 9298113881832055013440) (lf 8389369933) (lf 8389369933)) (node (lf 8121147447) (lf 129751902421006) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005875314855) (lf 1008913529518686238) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 138553498501216) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 1130531059349127182) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751809) (lf 127556637229126) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1117024662070427760) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 9150404808059149271080) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 140750642962500) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 516157) (lf 9150485859658302554128) (lf 516157) (lf 516157)) (node (lf 14430150857) (lf 9150539919346505515054) (lf 14430150857) (lf 14430150857)) (node (lf 1085498367919587536) (lf 1098986069003108360) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399822) (lf 13087703092) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559293) (lf 112162266251316) (lf 17248559293) (lf 17248559293)) (node (lf 14967038111) (lf 9298113888429124780108) (lf 14967038111) (lf 14967038111)) (node (lf 9150697582724241866934) (lf 2097174) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338833158153) (lf 1008898686447255592) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638077641) (lf 6420241643651337650206) (lf 15638077641) (lf 15638077641)) (node (lf 7986864231) (lf 138004279394326) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 17181868148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 138548129792016) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948557) (lf 9298077839840896450600) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091597) (lf 140751448268880) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 1564827) (lf 105563719991326) (lf 1564827) (lf 1564827)) (node (lf 2040033) (lf 9150485879449511854132) (lf 2040033) (lf 2040033)) (node (lf 64329148440629) (lf 78074720927756) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 417827) (lf 14227767363) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 109964048269376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2105569) (lf 1269768) (lf 2105569) (lf 2105569)) (node (lf 141303956300009) (lf 130852890460196) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3020251147) (lf 1008913530458210348) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162573) (lf 7379517371482252951582) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 1130511269750145062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244303) (lf 9002947964452679057476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605864921497911300) (lf 3244363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772796967) (lf 9150341744470226436112) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 9297978762848117375020) (lf 16309215443) (lf 16309215443)) (node (lf 7449960495) (lf 9395339272) (lf 7449960495) (lf 7449960495))) (node (node (lf 1225023080250834952) (lf 136352529055779) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953559221) (lf 116559507521576) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 8265096208204882935862) (lf 1827027) (lf 1827027)) (node (lf 136905641205941) (lf 135249326424076) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517413499013) (lf 16644595832) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 117661435084876) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 17181925384) (lf 1925315) (lf 1925315)) (node (lf 14020088509751603462204) (lf 1153049059096592422) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11068532865973856059404) (lf 1116991674574110772) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 8855446048566051340318) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608430249) (lf 15570526312) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473695) (lf 1153049061915164752) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 1117004870861127756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040845511) (lf 6715425583125804515368) (lf 16040845511) (lf 16040845511)) (node (lf 16040943819) (lf 138005219033144) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737953558581) (lf 7379517363785671557136) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003799) (lf 7527136368864564609070) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192107241) (lf 15570108424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777044239291965458) (lf 13087522846) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819292335) (lf 105564793733166) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 9298239982621621616704) (lf 16980353237) (lf 16980353237)) (node (lf 7986798679) (lf 140747018272782) (lf 7986798679) (lf 7986798679))) (node (node (lf 6715398561535624495238) (lf 774711505823563816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 6346436652957855711262) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 16844783636) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250817) (lf 129756331606096) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 94567664025616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 9150449844055423057960) (lf 62127843418129) (lf 62127843418129)) (node (lf 68726792233005) (lf 1044943975603830854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (node (lf 516147) (lf 9298077826646756917264) (lf 516147) (lf 516147)) (node (lf 1843415) (lf 9150593962542034059310) (lf 1843415) (lf 1843415)) (node (lf 1990771) (lf 1044943972181000200) (lf 1990771) (lf 1990771))) (node (node (lf 1302673) (lf 12885426211) (lf 1302673) (lf 1302673)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 9150666036628746534988) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 1044942872669356054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10920724715757726105608) (lf 1116999921246863400) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5167996939) (lf 9150359766565317345310) (lf 5167996939) (lf 5167996939)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 1044943972181000248) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 2617434119) (lf 2617434119)) (node (lf 64325524299797) (lf 7379409277394614468624) (lf 64325524299797) (lf 64325524299797)) (node (lf 16175079633) (lf 9150548923247225389096) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 1130537662458789992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745353871) (lf 3416479) (lf 11745353871) (lf 11745353871)) (node (lf 2056371) (lf 117658348077086) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 8265105214304626065460) (lf 761939) (lf 761939)) (node (lf 68727329300533) (lf 140746883776524) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1466531) (lf 14362001475) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 123158187999296) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 16844783624) (lf 942183) (lf 942183)) (node (lf 17249018101) (lf 1044925280483213348) (lf 17249018101) (lf 17249018101))) (node (node (lf 15772000427) (lf 864786790262095907) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 9150404802561591132190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 1130534359494672422) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440913) (lf 1153049061109858372) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508503) (lf 6641611572038928285712) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 7527172396562072010796) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 3758260232) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 878288798419763216) (lf 14026940557) (lf 14026940557)) (node (lf 16980091061) (lf 136350717116456) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 9150593966940080570422) (lf 1728715) (lf 1728715)) (node (lf 139104664330421) (lf 140746884055052) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113757855906) (lf 756694358199435294) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430052551) (lf 138552156323916) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 16845471756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131228) (lf 15570108472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103915460010125) (lf 963877534855512118) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 9298275992726942973982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899561) (lf 15973179502) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 1153055660595642472) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1135023667417153620) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159878) (lf 8264952085320225423400) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68727060930667) (lf 1130512371275055172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524816023607) (lf 9297978747454954586128) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672278) (lf 9150449847353957941294) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192074449) (lf 107756703383560) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 11543273516) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 9298077857433082495048) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538359) (lf 2097172) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8486322024707295297670) (lf 878307491728326696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 7084306415907579953182) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 17181138964) (lf 16443547813) (lf 16443547813)) (node (lf 1157563658807279808) (lf 129757942218856) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 105562780467216) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 8265042157312772997160) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873101) (lf 1130538759688732742) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96216999387275) (lf 3482023) (lf 96216999387275) (lf 96216999387275)) (node (lf 11584834534455200006170) (lf 8855401004873196158992) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101239497) (lf 8264961099116549947444) (lf 15101239497) (lf 15101239497)) (node (lf 16443662547) (lf 1044949469739221000) (lf 16443662547) (lf 16443662547))) (node (node (lf 1581201) (lf 13422362659) (lf 1581201) (lf 1581201)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 193520556802128) (lf 9150593984532266614870) (lf 193520556802128) (lf 193520556802128)) (node (lf 1693419988264583272) (lf 91270471270436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11342758052) (lf 810742501865848876) (lf 11342758052) (lf 11342758052)) (node (lf 13758980235) (lf 8855220868584682405918) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 137999715598372) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 140753863868472) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 6346436645261274316816) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579089) (lf 8264925065921484406828) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007368016167084) (lf 1130537662727225452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361898509) (lf 3539325) (lf 44531361898509) (lf 44531361898509)) (node (lf 9224227824150015983770) (lf 138549069316126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778267) (lf 7527136373262611120182) (lf 778267) (lf 778267)) (node (lf 139104933028083) (lf 91268860657676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 55528894341157) (lf 15033172035) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 112163608428616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 138001997414408) (lf 1990885) (lf 1990885)) (node (lf 2072827) (lf 114360350015526) (lf 2072827) (lf 2072827))) (node (node (lf 1417261) (lf 963877534318641198) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 7527172388865490616350) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751456828358694338600) (lf 1269816) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195157) (lf 9076734941847163109446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 7527055287578597376016) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 9150548925446248644652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16040943791) (lf 108856348950536) (lf 16040943791) (lf 16040943791))) (node (node (lf 115460667555987) (lf 878297594512916496) (lf 115460667555987) (lf 115460667555987)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 8855337980866691924032) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618382004) (lf 9529638926) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368103) (lf 878297595452440606) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 136353669906516) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 1130537656284774412) (lf 7047258181) (lf 7047258181)) (node (lf 9335178535360133824700) (lf 16509747256) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1062952877763674276) (lf 954868685058244672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027415751) (lf 7379472340983537303592) (lf 14027415751) (lf 14027415751)) (node (lf 132506789159081) (lf 16510050422) (lf 132506789159081) (lf 132506789159081)) (lf 3326245))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 918844288233209928) (lf 1433647) (lf 1433647)) (node (lf 14027382927) (lf 7379481348182792060968) (lf 14027382927) (lf 14027382927)) (node (lf 9150634525732254580904) (lf 138001997414456) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 7084360451406527102992) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 7084369475098456277038) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946257) (lf 11140382728) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30238650327059) (lf 963877532305375248) (lf 30238650327059) (lf 30238650327059)) (node (lf 516151) (lf 117659287601196) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 8855355995265201438784) (lf 8389402717) (lf 8389402717)) (node (lf 8121147507) (lf 107761669537806) (lf 8121147507) (lf 8121147507))) (node (node (lf 96218610196615) (lf 918841536971112478) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 138552827412566) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 10403037198) (lf 7852564549) (lf 7852564549)) (node (lf 1720439936224313406) (lf 129755526299716) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 1080987068958376032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 7822239234749645635624) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722662957) (lf 1130533261996294212) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7527046280383705464964) (lf 3178857) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 66524816023593) (lf 9298023783451228373008) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164807) (lf 8265060175009817395246) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419314385) (lf 891820483057057800) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302559) (lf 12080021539) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 100067638165556) (lf 175926223028280) (lf 175926223028280)) (node (lf 778271) (lf 7896161338824648720460) (lf 778271) (lf 778271)) (node (lf 1117028513516142806) (lf 13288128534) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 31338833174537) (lf 954870334661230632) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399365) (lf 8855193846986918133790) (lf 14027399365) (lf 14027399365)) (node (lf 7986815079) (lf 3758317590) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 17181802604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579237) (lf 123154966773776) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461164236816) (lf 8265060171711282511912) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104396091621) (lf 1130533262801600592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745239183) (lf 3424633) (lf 11745239183) (lf 11745239183)) (node (lf 2056381) (lf 95668115193886) (lf 2056381) (lf 2056381)) (node (lf 2040021) (lf 9298023803242437673012) (lf 2040021) (lf 2040021)) (node (lf 9224480056519836713138) (lf 1108013059601661960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 13691805772) (lf 303139) (lf 303139)) (node (lf 46734143692805) (lf 131953610063926) (lf 46734143692805) (lf 46734143692805)) (node (lf 17248821469) (lf 16844505096) (lf 17248821469) (lf 17248821469)) (node (lf 141303956300021) (lf 114360215797796) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15570641060) (lf 918841537910636588) (lf 15570641060) (lf 15570641060)) (node (lf 59928551710733) (lf 8855247890182446678046) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 16845684774) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 9076689904751377694788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675319574692) (lf 7527028265980833103888) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150867) (lf 9297969755648862617644) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 140754334679156) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 3473791) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094074925) (lf 105564391079976) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 8265042165009354391606) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 127552744914956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125905692598437) (lf 16643981347) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 136352864600136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 138005084798984) (lf 1892547) (lf 1892547)) (node (lf 1711436585663037500) (lf 936839987327336486) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11068316684945203691532) (lf 900827139937992756) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510062301325) (lf 9298077834343338311710) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 16845946950) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 8707908152260916215888) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 1135017070347386952) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681671) (lf 8855220874082240544808) (lf 16040681671) (lf 16040681671)) (node (lf 7449960523) (lf 138004547862584) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252212596902) (lf 9150395787665754980368) (lf 135252212596902) (lf 135252212596902)) (node (lf 134705007206597) (lf 8264961095818015064110) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662171728) (lf 13153894408) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47832447049751) (lf 10603487262) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 8855401031261475225664) (lf 15101305037) (lf 15101305037)) (node (lf 66528440148023) (lf 134149948997646) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100617059360903) (lf 1080971123556745246) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 136355548954736) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 137999715434516) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686305) (lf 129755660517446) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 1135039060579942512) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 9297978760649094119464) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792429645) (lf 140754334285892) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 499763) (lf 7822338300747308433424) (lf 499763) (lf 499763)) (node (lf 16711868629) (lf 8265105211006091182126) (lf 16711868629) (lf 16711868629)) (node (lf 1153054011731837136) (lf 1107993268392067080) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922748) (lf 116560312827956) (lf 140750441922748) (lf 140750441922748)) (node (lf 1826975) (lf 8855401037858544992332) (lf 1826975) (lf 1826975)) (node (lf 1117028512710705334) (lf 135247849521174) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 57728185999397) (lf 1008913530189774888) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249747652) (lf 6715389548831227346974) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927751) (lf 138004547862550) (lf 7449927751) (lf 7449927751)) (node (lf 3416479) (lf 891820483057057848) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 31339638464533) (lf 6420178585559972954128) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 8855392010868080934952) (lf 14027432081) (lf 14027432081)) (node (lf 139104396091565) (lf 140754334384208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 109961766567966) (lf 2056383) (lf 2056383)) (node (lf 2040009) (lf 7822338320538517733428) (lf 2040009) (lf 2040009)) (node (lf 68727597867093) (lf 76969572204556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351843) (lf 14228676692) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821457) (lf 2056200) (lf 17248821457) (lf 17248821457)) (node (lf 17249018103) (lf 134151425392676) (lf 17249018103) (lf 17249018103))) (node (node (lf 90068884478223274941366282) (lf 1080971124496269356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 7896026205547059920926) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 9076734940747651481668) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205152082650513412) (lf 3293515) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772796951) (lf 6715389541134645952528) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 7896071249239915102252) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 76969572139016) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 10939924496) (lf 9731956877) (lf 9731956877)) (node (lf 12953559213) (lf 117659019165736) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 8265105215404137693238) (lf 1827019) (lf 1827019)) (node (lf 136905641074869) (lf 17181016076) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125906229502117) (lf 16912769148) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 123158993305676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 738675560435449868) (lf 1925283) (lf 1925283)) (node (lf 141304224719085) (lf 13153894456) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11068532865973856010252) (lf 1135006073083625524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 9150593953745941037086) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 16846225512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 9076897076931306881104) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 1135019269370642508) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 7379508369780556333096) (lf 14966907023) (lf 14966907023)) (node (lf 16040943787) (lf 17180327963) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772813353) (lf 7527091316375616405520) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 7822284274044454305838) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363565) (lf 16375513096) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10256777044238822162438) (lf 11275624488) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292319) (lf 109962840309806) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9298276011418640646208) (lf 16980353229) (lf 16980353229)) (node (lf 7986667575) (lf 11006148628) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486322024707362447522) (lf 878296496611885096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101532530700077023300) (lf 6420223629252828135454) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676933) (lf 138001863180308) (lf 15906676933) (lf 15906676933)) (node (lf 141303419248833) (lf 134154378182736) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 95667175669776) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 7527172394363048755240) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824881924623630630988) (lf 1130531063107223622) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 25840603750411) (lf 3342703) (lf 25840603750411) (lf 25840603750411)) (node (lf 516139) (lf 8855391997673941401616) (lf 516139) (lf 516139)) (node (lf 16711868617) (lf 9298167915131978907694) (lf 16711868617) (lf 16711868617)) (node (lf 7986913395) (lf 1098987168514752520) (lf 7986913395) (lf 7986913395))) (node (node (lf 1581215) (lf 12886237248) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 136351522422836) (lf 614467) (lf 614467)) (node (lf 193520556818524) (lf 9150593983432754987092) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440393785) (lf 1044949469739221014) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10920940896786378440740) (lf 1134999476013858856) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12175328511995280900106) (lf 6715398556030482104350) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 6912794663) (lf 1130494776941264932) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 1044949469739221048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 7526983229984559317008) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 8855446054063609479208) (lf 16174948497) (lf 16174948497)) (node (lf 130307497500845) (lf 1108013062084804712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1400987) (lf 123155906297886) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 9150593965840568942644) (lf 761931) (lf 761931)) (node (lf 68727329169461) (lf 90169349013516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 14362894422) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 131954281152576) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 107762541953032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712114409) (lf 140748494667812) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745452171) (lf 878307492130979886) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 9297978755151535980574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 1130538757541249062) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 1153056757691367492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033287691) (lf 3178833) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 6715398548333900709904) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 8265042159511796252716) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 91262015422472) (lf 16175194343) (lf 16175194343))) (node (node (lf 114358941237388) (lf 756694357259911184) (lf 114358941237388) (lf 114358941237388)) (node (lf 16980091053) (lf 138549740404776) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 9298167919530025418806) (lf 2056403) (lf 2056403)) (node (lf 134705544077493) (lf 1153029266142167052) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8412490009117514285188) (lf 878294296917508126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 117661971955796) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 76969572261900) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131196) (lf 15838576696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304812884133) (lf 1008913531129298998) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 6420241649148895789096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108474212521) (lf 16846274670) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227941) (lf 1153056760107286632) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 1008923977362178134) (lf 131404458745999) (lf 131404458745999)) (node (lf 999913480043151502) (lf 8855247895680004816936) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68726792478797) (lf 936856485035114564) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 66524279136297) (lf 7527136352371890192400) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134471) (lf 7527172397661583638574) (lf 14430134471) (lf 14430134471)) (node (lf 141303419363537) (lf 108856349229064) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 221203) (lf 13087637548) (lf 221203) (lf 221203)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 8265105225299742343240) (lf 794719) (lf 794719)) (node (lf 136905775440055) (lf 140751447654420) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1384489) (lf 900827139132686376) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 7379454321087469649950) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 17181925396) (lf 15369543845) (lf 15369543845)) (node (lf 1157561459784024256) (lf 134155988795496) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 109960827043856) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 8855337967672552390696) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057873069) (lf 140750777180230) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 3539313) (lf 9731956875) (lf 9731956875)) (node (lf 1564861) (lf 9150666003643397701648) (lf 1564861) (lf 1564861)) (node (lf 16711950549) (lf 7379562419573154644020) (lf 16711950549) (lf 16711950549)) (node (lf 16443662515) (lf 1098992666072973320) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843345) (lf 13422362691) (lf 1843345) (lf 1843345)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 9298167937122211463254) (lf 1843423) (lf 1843423)) (node (lf 13872496543863466164280) (lf 1153012775078117412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127554691580068) (lf 878300894926897196) (lf 127554691580068) (lf 127554691580068)) (node (lf 1925323) (lf 9150368773764572102686) (lf 1925323) (lf 1925323)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 140753998102584) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 103366241173668) (lf 6420223621556246741008) (lf 103366241173668) (lf 103366241173668)) (node (lf 8855446076609772716176) (lf 7084360466799689891884) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8855504637150434525356) (lf 140754334613612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 94569274638376) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 7822284278442500816950) (lf 680011) (lf 680011)) (node (lf 136905641320629) (lf 9395699724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 116561655005256) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 138002668584968) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 127554489745446) (lf 2056435) (lf 2056435))) (node (node (lf 24741897609229) (lf 1080971124630487086) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 8265042151815214858270) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205487591464) (lf 2056248) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277077) (lf 1153035867104346182) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11476787339) (lf 3408215) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 7822203192758487072784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 8855446056262632734764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040911023) (lf 114354578178056) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122323) (lf 810737552788455440) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 9150485886046581620800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9150688575524852891828) (lf 140747017994254) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30239724216359) (lf 878300893987373086) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 138552693194836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 140746883817484) (lf 7047258149) (lf 7047258149)) (node (lf 210014640652382) (lf 2097208) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1062944631225090188) (lf 963877535526600768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730827) (lf 7895981175048344272936) (lf 16040730827) (lf 16040730827)) (node (lf 136904835670185) (lf 16846340214) (lf 136904835670185) (lf 136904835670185)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p39905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc1b25169809201ba8aec59122b9459e29584fe891f0cf42dd83a5091d0a1e142828705b945962a890d4918b20fc4625163919e227c2ab419b82a2066a8b0c5bd0742164430350e78292012c039c5b521cd01c6038800100e5457e3b78664a2bb0e84300515b866600b41a851598d761dbc37c50d983b20b72428d0d910a1455e0a485b7030545562d990d4a2a7224429a5151866a05242db818306e209ac249872ca24309c439d8253055644828a7c0090032166c2468366a29b413c42e514b911a201a8a4c85b109d451e2e09039228b15ac34051438af217728a0c5dd227f0dbc89ed0c5114d44ee32e91398ad61be289bc7c7107e21941b7436d866a0db289ac6bb0b3615d280bc33b202d44ce016806ea26309f4890512f866a0dc4089911b10c144b62d9849706e144ae888804d11561f160378291911a1f12147c28f05920a42894c58f0eae181a01ac1470069449e37c823b0cc944860a49120a24b052413981a90306435c2ef47cd91861f32891c149034e060486e806ea24316ac02a8182a23f052407c82710306447608b8805900a446e45a87e284d305a4132c26905820992826c05f2099319e1d485910c01317e6338cc705d6317a633c2e505c20b8c6335119829e00f40b9470385fe148485b46fd8772107a332c7030aba1bf2330c6650ab6198288bc50d011e42bc31a81ed11b2205e45e8816a22b1b443698d0ca227109420e808101ad44462d485dca21f072c109510d8b3e05ea885c0790145442635d859b0df5067618b83190339441e18a8288a20b15cc01151038ab2156c3405011a022084a466c08f16dd216e466885b06dd057e0a3803103ca057a880c6bb207143fe03c80d6a1fb01e4053472f8eba1e6a395c72b0aca1cba87dc1510b92067287cc31107ad43de475883d857a213441e50f5850243ce472882d919220b2878c1fd040a074c05250ef80f20292876c125014943ae23486c69f2f3e5c7c950e982a6074c01150d5809a4352873c2730305439600b8574a1c716dc1b7c33506dd230645a88c0a1c308dc16e50df82a217142ba50dda02a1ef2545d0dd15221b3c54550dd8da21b4c55d50db80da1fd63fa90d9919e1efa86bd015114d435619a836f00da434e42d88cd0f7943461ca83891ab9433e0e882209b37384c1278d9a9f2f3e5c39a8f98a19b15d43af86c109fd432e1d58600a19316e430150c7857a2104470883291a70bf419047af91a61ebc4488536918f235c3a087b18f62231a3b2c5070ec90d3e199834ea18b233442d50c389d613f41f950c1828e057a85fc2e90ecd1ffe3af87fe905f0ccc2be838f069d1ffe35e84fe806b093c2bf803502c10aae15587ff119a20ba85ec1d100fe035a85dc6f50ef102b62968132815302a400580aca17310cc07450b7a15614da85ac51306a60fca812c2ad2049422e17e908aa1671bc43708574a1631c2c3bf50af85d618d43b550ad8a7242ae19284d7912e226442443d783a2089a1e9c3d309ae0f5a854c5030a65429e3ae85150dd21df2852c49d11021faa3bdc5170ef5428e3ae87790ef61aec2ca85748f4f1efc3d2c0070f4e1e92850c539213f1e1484ed005111d426e2c88360a133164c0dd8604a12f15fc0af4f2781c201247938f28891f12941bf4487890e123c27f50958a620512849c07f042e035a848c23f05b9423e28983f6a11b08dc145508b85ca0c92844cb73011e2c32418c8b51061421e24f84fea1030cec84050858676053c0208022a107119c27f508186d211241b3507f8b2e0fac1b0507d8a2613fa3eec8cf0fb941ee1768144a0f341d445450778b3e01041b25075919e1fd23fec6bb0e591eb63d687fc810b049404250738b4a169c7d450718b86172c111506f8a1e0ee422583f2a0c70594011505d880e418a3f3d05d0fcd41ae33382269e4f0124023906b1e4d1eee3f387bb20db223c29c4f2780920134793506b880e3bf2834c7e70f76419e447853aa0cb141c5b45063880a089a830c1510339417e06a8226a0bb2384447505b9bd2101c6f25059a09614e282bc1510b9606723e4c8c30f911f7e45a87de915f230c45750558d761be2829c51105ea41463ae877aa09f233c428504d8b96066a409c8d51025412e80688909107226444148818f62220242bc857111a1fea824c51707f1411e1779030a08b214446788a899270c041858c92a0871b441748768a08305647a4503f91be1a3a81ec1d1044540ee2dd86008c17074432b816703f9182630485590c1540e62e0872891bf237c47088b891770c345e647b58f6a22ea81bd00511a140d614982d1045540ce0a9815505b940c60e88200a05f0b0c111502d8eba0bdc32c877ca0330bec80c47d9a0360c823dbc7b70fb140ae0b182f303f5209e46a8826a0530cfc1a084fea04f118c24e50258c561daa811c237203d40861728b68a03f074417982dca03b0a8c36883210ece406e8068842a03308bc14050178b360d9a80ac8cd0ffd404e1948326913b23ac425c3210f731ee442547a38f4622742ab50118f0a403e473881f917a207a40dc8e11035403646a88d2a0172104804c8e10fcd401e47487ef91321fba802c8e111bd400e17981fca0030c94194c8df11c22102193c329055a0c9a7ffc11d0a420bfc095453d87760fc229dc53d09a614ea7fec61905ae13fa7fdc3bf0839) (ReplayFast.packedGroup 6 0x21b43e0458984a2162290ec58f0ea6180290dc58b069d483e2d8802701b6483a2c4c58902c148661c3836ea42b16bc90a52178752181290ac02701c243521ddc3bb0c31484e11b828ca42316c402580df241f082c03690dd029148361d28606a4170e841b250d38b960662035c36f21a601aa904c3c306de45341a75207869e41142ed5205806e093c0b0520380aa09c48ca52018b3a05e283cc039070a058483c9110a3ff08dc18a828ca3fb0bcc81851678b2605da233c46722cd47ee28991aaa2f316e48bc51f98b7e164c8fbc19b033205e48118176a3eb167c0bc51f3859608028f8c59f02ed47be295917487f716ac0d5814887eb0fd427383faa3db172c0638198a3d7194435651858afa461485d51e9a2a20ee4271841ca3cf08742e29060a04b0874812512ba25642ea8f2c3170519478e07c8110a3c31b742ba51df911e14da03dc61300f544d6187832e888300cc1e5844090f314dc41b88908883110443c8877209e431489a51dd8d123d328edc23704bd47662e48198a3af08fc87551d591c61e128e9c1d90ae9474611382d103ae008c07e91cf89da13d4211419d833a472a8e6c4f309fa107a8a0c5a90afa45028e5c52f0265472630b807b80f6076a8e3c5b90b1a1a5430151c58b1a180a8e1c3c9105d232607c88c8a383163c2dd87490c0546fe1dc83f0a37b14443ba51bb8b2e0da28d2c36f0d1246928dcc6bb0e8e46a28dbc57b0e76177285dc033217546d62c383508f971f2c05d51b38a5e0c5c0994007800e02ea865c2712195469e3ee87e0a2f31a6c30051718b761d248be515985a20a2255eca99021e2af2003c7cd000d45461dc83f28bc321b442945df8bc215442ef514b8b2e46aa461c73911850ef61de8084a06b0c5481a5135a2f20d3a897c757092144b62188c3ea257411488b512590820c8a88ed1170afa00dc454904f06a1445e2be85daa1c7170c1bf50cba1c6452c8ab50bb879620ba404c80921c542c62fa87510eae1b1c2ba509789da13d420f48658782008a404c86510120522812c5c50331235627188d4a03314a437e4ffd8b960dfa470c5bd06fd2356273841e919f01648a848c980ae44ba461c5ab224922f61c6912a916b16ac8d342ab80960aaa452c0592239228e175911691431d847fe4899867646ca2dac2730b6910960258424912f0cec89a488d80b245c2445c335225922260a39096910f141c812487b8eba42ea43ac52321610d362c890ca82530474094412d823a04b20b0c14702c10cce199834c86e30a5480c412f823a04ba095c11d0255060619a8370829305240c04373866a0dca426c74722b11fc642687f08fb721343ed48739132225a41fc89910e91f3e41f87ce8f8f20fc3e34825911a20923d5c88d0f55218e44688628fcb22343f2403b917a00ea438c8bd10e521a645e8868901b22f440647d7917a1f5a433c8c910cd20a6464882890172324405483791aa20da407c8d5101d21be46a88709073238441c482b91c220aa3d9c8b50f650ede46183b68f53230c3d4486d918621ea41ac8cf106908d646782348aaf22942ab486b9146155a41dc8a10aad138644584e09073221c2704837911213821dbc86d076d20d643583b6904b21bc1db42bd90760af2411c8370579204641c82bc901f20d415e4235904608d23d9c8250469073e40881ce8f53203c0e7403b8f6600ea003c7a9000d1eae3d58006a2771dbc2ca913aa2af01648ab419d82a20672886c14f221943ae3af90ea82bf16140af50e380b2438a056c12101591dee3ae877a806b06bc01a507f867641fa84dc33b213542662df9098a127016c84940fd824603f2363c75f0d8d076e0a981da833305440cc419782a2065a0bdc14f02f505e60a7817882eb053c0ba4177829e05da0cac15103290d8e19d836286d30cec1b446198ec218623bcc75d0ef11dde3ae87768eeb1d743ba437f867a0dfa121c155048511ce1a0847282e7053c0b94133824204ca3bec75d0ef90d9619d836486c30cec1b0505780be415a83bc33b20ed40b628b902ca3670f8c1b250d785a20b2c14542058f3e1ba43ce41838b56052486b818283ff07fc1618204a363139c21151af8cf61ab28d6c075017545ae2cb916aa0470c548114809907e20228d5c3b907ed46a62e08726a24306a489051a783521ce403990d7a1ae17728d2d13d0bb5468e27a84a8a34314bc8cfc3b90839467623d889110fb235443e519b824e05128ccc52f0289465e0a4820b03010d461998350a32b05240c1519385ea0b728c8c0db00d945662ca9158a31f16a41b7518d805201ba8c5c0cd0045462603e84fea30f16a489f5185a08a44428c1c41709fd227e33885571162233c44f511f80aa447a38cc7230ae916d60d3804b0b6a1cdc38c5181837a181a850c51f2141109612987370555108621084ef08490aae0d38273055601ca459c8c3116545fe02680f9223b09f424b911d22ad20ce470883305791f8e3f188b50f8545762de915ca2fb1aec393517b8b1a184434a865ea2f315441b7504d8f8e20fc432836c918b0544826471980e61adc38c88c5101145de390828e86cf0cec1b3516b867600fc8b551758772108a039c14900e5448e02585b5224518e63068638a2e7159c2b48022a2e30cd413e912d22ae452e8a58862a2df0134037516d867a163401f83a122d7)) (q (ReplayFast.packedGroup 6 0x7946dc8d911a9a0d0c01284eb09f21f7c645834f10b21f1c9ab81750b3a37e4248847916d54d5e6a68025033e4892645c2d7059a0b4c1c98387072237b46f28de91e4610142478407037641746fa8dfd0526361c6ee8dc5041609cc64547df9a9a0b1416981690fbe0e4c1c38ded1bca16f49ab82628fbf09146c88025069e21543ef810301f2368a9acc4eb09fa0d0c1fc8d731be20f3c16282d704022c0a9abc38122514d560248068a6a7163c3ab8600a6a31fec14892248d6b1ad43d1534f8a0e4d3629087e6a47f16fc0cc5217894a0a324bcd34d12f1271619e842693730494090921692f325e416282d7040213f409182cd09d604940908df11ae637d46dc89c503ca0fdc1fc833b004605441118dc51372082c6c39217889e035a4bcc2c505ae080427e812309d604946f88d73269a36e40f289c507ee0fe419d802302a215846e29217033e48fc0af8de50fe616dc02c9015029204844bc840d089e361c05a88faa42f05446e285690ac226540d28ded0d3a485a4e2cdb903ca048c09289c5079a0f3c6f48de10676008c0a885611b8a0d941d48d4d0382068c4ca534d9ae637c427e812309d604940a7908500460fe46f083cf128d4d2e1c38d4ca6930bfc19149c5824604944e289c7004548fe27e84eb074248fc1b243a1874207029a3c38721a926e60918125137626e4011487b8a2a0bd443d5345830a07129a1c63d0c9215d230ac7610c2a13fa9a0c15302a2088299fc1d7044d4cf619d833f07e14cee323863b0ae94ce637186f30ae94cde28f92db213a14da99ac5650ab21bfa999c64d07f14cc60c29107038a0b4434d8222a5b70c1c96d532f8a7603a4996c7db11354cae03380ec8fcf04b40f7c7e70a6d07ae0f782b103d54ca68029009061a4bd40968667015e109a993c52b2346109a992c44d22e93f2e189879e9d7b3f2c75e83871fb14c8e1c8838f1d914c867e88eb1072a3f5298fc18504494c76061837b08414c6e893825ea5b30b8c96c5319830e06f298bc18b037908a6295837b084d089611482cb04494c5606393138cf6089a857c50520b242ba674c64d07e133360c2828e997733a4666829d197533a6151829519d14c463328faca61f435c11152e38b9e1cf246cc8e50f05235e36882eb0c561d9c46b88d91052205c971530d86521e0a985cf7b24923d02984c81b04194c1e2e48196a60b141c82153038396228a980c46f01f94bfe0ac82a50baa3d5297ec2f120a104be293830d0e2e04ba97dc05b03294be64628420a5ef19ac97ac30d0a4e1e127d1c5d51f454bce414825a810b0f0404252f185d62da2977c59902ed45162b29144a5db14343b550f78e1a08bc87b8782a5d71b04239412f821e1e1c803812ea0d702bc83552e99042084a973cf531f4e4b962cc817490431fbc41052e382b207a4970c2bb04b54b7e3358780a5bb05d42ce85990ef94b6e28f924ca5b3072c0f652d78a1a42ba96ac18700454b4e22b867b018e108a968c5fb038d0df61be8420a59f19947de52cd8dd61de2965c3c1017e0212964c17d25494b1e0c79106a58b1eac2ab52c38c9618fc2ba52898a464a22960c3010f054afe15088d2a57b0ba436b8768a5170bdc94552b181364ac295dc2a106414ae611b92b782c6097a95ac5bf0c014ace3358784a563025401152af8b1a07f2956c16303794aae11b826289df13bc1fb52a98b2e0d9a953c7d90ed14a96382828ea547149c92752a186424a7e80d876aa53b14443bc529b82fa09fa140c3050a4a043c387812f05024a6641687eaa517144494552978b8a065a94ac70d0f06495439f5293a00a1e12948c23d251f11ac07e528d83463d7a465c7b911954a2e3c7926ca5131c2c3c1528783f64a162cc8178a507175434952818c361daa93fc76f03f949f60b18260a1e743cc13f527ba0862caa93cc3790ae949de0bf827ea4eb0a7c7ba52738e1a175439f527180b6008a937c66b207d491e2ae9246a4db193c828526b90e614ca934d24f0d9e238c8068764a4cf027c100503fa07e1e125dcc30b061a2ee2932c30d0f06498e803812ca4c31ffc37f525f85a207f292ec2cb03f9496e28586cf0ed1496626d83d4a06f40dc3b452578e8249563d888e4a4a7121427f52518e2e1e0a927c307249b1c343c1524b845e20ca441c88311d149262ce8174a48f15ac32d52458e0a0a3285cc18504413c8e2c981749d1305d40b985590012066273ec08f016a04b485c87d70fd939de7918e7d00b2015c73b4e7d9e463a2402a8e7c9e470124025804d1e45490e2c792428feb48143fa8070a3271bfc37c82372325479e02d91e687f715fc01587bf0f7a41d480a888902c20fec17381cb10214896912806e902316ac02583fb232a08bc1818213103e2042921c5b90d361d4c30152418d3a18128dac4792369409602d9024a47f10141fb43ed807e0fb41b2523d807a05da91dc8410649488e2cf9222a47300240bc5237837605e291ac1992046066a43fc87f093148ce01f8362a4631cec01488bca45f167c0208368a45b009c86a522b83b60b72914c61703b5489e2b5855b0dfd46460138047232148967938070a44701041b3522187fa421e251908691330e7444c51a58b4a469290fc58b069e43041e181dd21f9216e42d87f2913300fc44c51f9837647e2905c5912415460e20891828f83) (q (ReplayFast.packedGroup 6 0x5da71ac3e921d9388e7118e348cc30b1427586610cbe16543bc5357824604942b6856f004505862cd8160a6970b5c1628125014a02a401e81fca68f048c092815100be008a86dc58b0072436c860526589fa13ac09280a9014600fc1f84071836601c2912c4c5245d45fe293812c8bc317841a751738b8e0dfa8b2c5790356176a8a4d00b0645447e6f6838d1bc9434e02f90d2a1bb205c42348a5824205123eec31d02891f2606180f68c0b163400b801905a613e42dc87c8891f123c6b041478b1a1812082c0031ae604146c380db1a99041602e805b1a9a37946e28da301c237a486e80e11bd216dc013854b028e36446ee80f9034e480c452911f100237f424987dd0e9e134423a8104a1bb16dc0138381075a37b46ee81b3240643749124e1b87120e3c70d512b867a107a882c33d083942c6390828c9c470e0c7114d6f85ae0b34092812101ae106411143cd879a18026adc06d0f7e413c8b2834e9aaf149c9324161874e0582645c5bd084d20462c682c509d6181430485630eae1d643bc865a8fe716bc86a43cd858a13ac1e6457f8056009c6b7448f9ab60e146ab41df8f7e01a20b0c48d06c1051e16282cd024203cc2a5832f0289046e30890de806b37846f480318b2e046a001c1471bda000c35a8d4c8007051c6f6803107f6077c0128d73000600d41c08d4d07260e541c68de11bd2379402083e11b720d848b981610ff60a446454035828e37b401880251ae6000c6a69225006a37721fdc57d0afe37840208db886cb05b40fd4035852222ac3df9075209e009401a8de10afa0d4485d84751bd20fec2ee83650e7237f21fdc5a50b5237d42028de486cb46dc6fc884d1c0100d60208db9006a36420efc0310006165c2cc80428063048c09283fb0046157c092812307f6008c19e8de50062051c6f6800303be37841c28d4d009a16a42be8d7300660d9423a914906a10d9601881471bda000c0ef8de1024a048c1fd80231a9a078c6b983651bf2123c35ac1b31bb9123e19e8de5070a35340198d910fe646d21fdc1471bda053c6dc81511b8a06940e0891686cb37b40ef8de10afa35cc019833d1bca0d943998ddd1a9a06cc45e4365891e1be20f1c123024a15c488241df8b2e0e9c08dc3e106c900c60a38ded1ae6000c16b812302360b140928de90d6a008c0a781510ac215bc0fd8db91b8a00c42bf85ab034a42c41fd912b0bb622a445388ab20ea405414890c102c2078c0ef917325520e7c6a68de5242a46444085173891a364412b8df8a2570e546a643fb8006051c6f6812502461ad401185610ade0b1416b814f03f605446e285ab1b7206948588de906860b4c341865d1c021dbc6fc83fb07020e242e983671bca0dfc6c88267095e095c4f643fb9bd237b4344814f1b7205446e281a51ae600c408d8d4d0382038402588f700da03dc05783faa16337a46b984fd09d637841f9838f22561a0c32f46b59bd2051c6f68d7309fa13ac19d833d1bc20fcc1c783cb02bf0ebc503414789fa048c275812502be051c011833b0d6a37a41f98d73067637841e589468d6b0494091815f028e008c1a180030d460cf46f2833b1bc215b42c682d7058a0b3427582d3075a25e49a987590ea21de46fe8ddd0cba07ec84c934b1b8a0a2c13989f2828f057c1a180030b1a0b5c16284eb029e15bc0fd81470d460eb44bc865d079b4d4c35a4147858a0b5c0a781fb0ade057c001858d09fa13ac1e683f3028e197a1e6c14f1b720b1416983ab1b220d9c2468df904ce095c4944343824604948b9415f9a9a0d0c0cf83cd1bc235cc00184fd09e642c46f480e10722057c1d28de5009a11042dc841c88831634220868326a2180a0afcd4d00060d0c858819f0b1a057c27e84f30b7216f420e50b1833e163435183ad0c0a319e6ee85bf034e3712630c5630cc51fce42c87c72449123e3b78e0086870f346f080251ae60b5c166848f0b4616e42df85bd044637946a68343268d1f7e1c083a5075a379490a8de8891f0f346f080030b1a35cc24786950c221f7c1d68de92186010c1e5865f02ca2baa247cd91079a378401280030b1a35cc6fa87f31a9a4d444bc8de901c20e4490a8de5074a181c24781bb1b8925e62c686a30fef0eb430047f380860f36001858d008236e46a6809307560f340a393510c011f7e00780110b1a0b4c27c87c98d2a184430090b10c091ad63ac8778891f012c470848f1b46124c6fe80f926aa09f43f18116879b36446a685bf0b7a16ec6e287f31bc90d0e092812101b2036c06b8d8682bf18140a3c6a11c01000e4bc83431bc201046dc8d4d0006024e0d68ddc800725e46f88d73068637840208db903ca3534012815f0fee1fec3e48291028e37b435a8de9079a03841ca8093000601b235acded1b72057c3fd82911a9a322c6f2838d0fbd051e0208db91be235cc0af87fb052236446a68025001e004435a8c8b028e37942df85bb1b8a1fce6fe917f1b451ad61d58d731be236e40f28d91058a0b5c10084fd09d60b4c1fb8de921360f342468df904ce095c63041478b2236e46f8815f0ff60a443f98585028e322c6f286b50d3a319c9a8c7591c011ad619a8df109fa13cc27584f9114237d42ba860d0b5e1ad2645c4071b46361c06d93548fbf4d440af43439ae637c44bc82c505ae080427e84eb0686160c1e783f926b2) (ReplayFast.packedGroup 6 0x37e41e181dd03f2161c6dc83fb869e215c86041e3808e11043a883cd0756378401680311be201c40a48de5006a013403584fd09e6078c1fd806d0f7a405486288cf1b8a107c038806b029237c46f2803500620fec2bf8df50b5e35e22bfc1250242087407780d687f737a46f2804d09fa13cc09080d901be361c87f841d040e08741fd8dc4888300c40a484fd09e6107403581491bca37c40388035006237a402383ab1bc200b41f484411bfa16cc1e690d50242036406f8d87043a43fa220c4411bf90fa66fe83e901be361c02d84419b8a22346d143e9a2aa37f21e6c0470756378401680311bd237c403881491bca00d4026858d00d613f416b82c509d6000c0828d7307e6006400b806d0fbe0f2c3df87bd1bea413c80a86110b7245ec1a78575088207ec2c381bb1bf237746e286bb00e637f21d4c5b91c0203d627e84f30afe034c20f4031808e0eb46f8804700e200c46f0802d0292379401a804d00d603d41e183e9020a356a07acdf10292011c35184fd09e6152c22f80f501e6000c302842680630ea4018403587020e1c1c58034829319841c083cd00ba361c19e8071268e3714025804700d637c43028df50292082c40187cd0f8a04148d68d728f8b0e0419e9347024a45b46f083911bd21a8c1f48811015607e40de4661879a01746c3833d00e24d1c6e2804b008e01ac6f883a50c0a37d490781491ae6201c0a38291242201b46f480d91c690f3619e8071268e371402580470b7a01ac6f88123024a000c0119357028e45b40a78de11b72162c1e6806f0f7e413c83a921b21820f0c70543cd8b1a0e041c88de90d460fa41e6865a80e3011c6f88009000600fc6f08071070e0e446f28de90b7a4d444bc40718012000c6c8803d1b7200fc6f0802500d6377403880491b4501c603887c50ff50fee2db880887df196c050865c80e3162c90240479be201c4023838122d6319a023c0471bd90e760a7803d0045011e038839d008e0fbc6f88de11bd2165c44c43ef808e01c40358df1024a0fbc00480451bd20fa471a80ab01b207740fc866087df011c1ce83fb07de011c1ce833d00e201ac16b82cd044637146f48df500961fd401e81c10746101c44b8c068feb37c41f4806b0246049471a8023015603640a781dd0cc3436c6dc43ef873a01c402383ef07f710146f443ef867a4d1c01e82d7059a0fbc11381c721a50fbe1b5905a808f01c41ce8661008e00fc1f7803d00d636e46f083fb1b221fd46ee43ef80d637c406c80df1bc2361c20c8df50b4a1a2488b88a9209e41d41f7885b0151011e330839d067a01c40358df1268e222489880471b0a42ec0364d8582460494022804b0046053c6da404780e219844449131073a0cf49a3806b02ae070488f806d008e3612898cdf1024a0364051885b10ae0fba6c2cd8500d9447e6f890bb8f7e413c1f74d8582460494022804b0046361407788f691130e7419e93470cc201c40358125015643b40ee80d9217622243fd829100da012c02380ef1b0942ee6f88125015607e46dc466180e2051c6f8439d80e237c41ce86110cc11eb689f91b68cc301ac6f881251bca01342d487ad028e01b43df8291209e41d4455885b07de02ac01f83fb1bc236442ed911106a246d4341873308ea37e489d866087df0f0c1f483ef1bd220bc6f0485b80d637c40ee81f9111236e20a3c125028d1eb60268df1024a03643d68025005a02941f78de08f5b03640358df1024a216c0528e3501460f0c1f78de903ba07e46f0882f1b7221643d6888890b703642d4806b007a36e442d803f1bc20fec2d49208873b01c46f8839d01b237946fa804d223e009485d511f89fa13cc71a841ca17716a40358df1007a0fec6dc91a51bd20fa442dc0a903ba216c4444e0b83ba02aa1cec07100d637c4092839d028f00940a34d799bca054402d90d502460494012802d00460cec6f04147805a00ac6f08db907de07e40554071828e37940018045020a01ac6f6838d0b5248b42d4838d226e01c46bc47498afa0d3a2bfc6110d2e1a021ced11f1bca37b46fa85a521a9051e3a4800300be051c02e800900d637c4202839d0afe37121cec39d006115fe6fa857f000601140828149100e0a440368c679bda0e4c6f041498b62052444bc20b1b0d051e001805d00be01140358df10e9210140a38df51bc237146c38ded1ae60e4c9074147873a051a3a4c2cd0006017416b805f0442005c0358df11b8a361c6f68d731b4637a42d58027072a48448c88df50f7e1ef414886110b86413c80a88ab217644c46f08dfd112e37e42bd85db0d061a0235ad0590ed5051e1f0907680d737c46a6806b01271ad46f6406b833e13f416284f309d616340498d610006353463385bb1c16017c02d806b0c221a548e381470e9a1d243bc865b0892107a035cdf5033e024c6b08d4d0006382c02f8de518ce01ac2dd858d070237463a8860680d716bc0cf80931ac235346b9802700060114082806a98cf35346338dd09c1737140d38ddc9ba3024c0cf8d61000600248b3858d003213f42798dd1238e181c4bc83a5083937460a7858d05a613e43ab86c70aea18fc26781469ac300f49ac40939a9a024c6dc4d53a672098a6a4cdd11ac235240d48d529ba3374470581ab1b91390e2e588c500be485c1bf4dd18366069c6e84e239c46390a9acc59903f2)))) (q (q (ReplayFast.packedGroup 6 0x9dc057852f10362c245b781cb264a199c13cc279041d09de6299363168a09dc17283251082401471a8e1789762e0213bd36305ca0c945a288411056206c3b1879b17160a749e5870d1c2e4edc419820d04ee3cc29e7c2c9057e098a425ce0b10954f068bf8ad698a72c7c8458847101a210c8068841200a0b949e893c1279e4e0c132815709762d1471a8c5302fe347c629829b00ce06d29e0c2f302c64f029e8d251099e4f3e3b1879b274a3dfa908d21104c94f3614e8f7ea72f207c10a4cb3a72e32ca9e5d08b1082206c10981cb16114f2636f8262a78f4c2458453c5815e04ca9e1c133272b03449ca53c184be099446786c90c361d9a9dfc31f201604aa9ccc6ed27314ef658f80b515ad06e603385d903714eee06c8144a77308b441953b78576082413f53b5861204b29d9d00d0ed5462e069918aa763048c11c901e819f0b2412f40c9819e03229d7c16d04c94eb678292fb1eb549f605a830924f94eae9d58b8aa74b4eb49d28c58a75b0a9c14d8cf4a7570a745a253a988b247aa984c2fd2116072c9848840a74f1be41315379a3e24de29d2c29d18554e8e6fc8144a667144c99953a1a0160c929cfc35307e94e762f886aca73713145bc539985e6098a9cbc0b517d94e560658022a72717fc0e2539183920b729c7c17f05363d6a9c6c2d105860b5c8e440c98192008a4e2c33f13894e2e9b6938985a20b0c131538784761b1a9c2c62b18f14e0e36486ef0ed2142c5bc53818a1a2dba9bfc76b26fb49bc46e537b877e18629bcc1d105e640f411391fd03fa054403c805b2696058c0b691f7203e159c9bbc23900454dd614d8f7ea6e70bcc80f903326e308ec2ba4129841a09dc094536f87721f129b6c22326ce089a9b5c4eb09fa49941fb51d39716216c5bc51c9a066474c16e4083a392076c04183f6a6d300f4885536385fa4d8a9b3c05b03354d9680692d716114d8e17d8c8ea6c308ec16e535f816a04b29aeccb5016a2fba9adc55d0ab21cb29acd21504cd4d5e16e903303aa15d2882c33f22091b063608574a6a302bc8e5534782fe3d92999c35307e14bb603f81daa5c305b40ff52378a2648da95ec1d507754ace17d87d8a52b17f4356527d8a4a04b2938c4492355228e17292d71146237415b926f8f720c92934c31705b94966467825ea4a317f4904523786a646fa916c10f0a4a04aa90fc237205d486e31492eca43305ac0e352178aea1c7c0c8828aa42b0b44101521182ae07aa38fc71d0e3e15d2907c6730cee15d28f2c23723c948260b181c6a40b14ac21151f185e605bc8f6c1d103f919e622886a88ceb19d433c85749cfb0c2473e51b5861649ba8b2c3072529368e1888da287d31d541f445ab8b56459223fc50308fd46b628f9268a0f3162c83c5185871246128a0c3852281469637792aaa04f0c2c9594df1877237c2711c51d204d051e0a38e22a323013490c517b80524d528b6c5172665235e15288d6a2ab0bcc93e514b80be47b23d9c14d0f6508d60a68234839f052c0e747a982961ea21dbc337076d20d619b8834904b0cdc41250a38a4e428a71ac3071c69387e2948e1e98cf0bd463348578a1e215a89bc50b257944c601b91b4a23f164c91b488b80ae222a80ec2e5203937e62978df88cc31664330510d867a4d1a872c04123e13ff602f8ffca1b7010488650d58a0a10c429c50bba5c2079a2a7c54f08bd42e646e90a58f72422a851c30d0f05416e17a86f504c540be0c291069c6b148c9284e318e3a1c7c9a14e1f8772112c2114e1b85c60c7a705c5272012401409582750f0537e618c80d50265129e2e384a706fd37d628f85369be3452c1f94de99bc215d43af823b203d379611c88989bc3062433c903c9ba31484087849d1ffe13540f74dc5a14a04aa13cd0050f0a1e0426e8279106536d614d83269b4740bc1974d918a4214e4850888f0cce402487c80af025936161dc8517205a196482483f703fe166c02090810dea05e245dc307117535e629b8d73a13a1e0a6b7c3152171356e18b828898cf1bac3bb48cf85a20b040b181fc9133088c113807924e1225e179925f04c12226179816324be49f242dc2e524b5215e1dc844b07ed20461dc87c507ed202607487d10fa6402443792590259200e02d90fa8f8b1f1421147f58cb21dea3efc7bb02591f3622691aa8f8b43fc02e841c84db09b41064661807a07e40bd43eb87ba0fac27f46058b2a046a2bfc5130772119a220c5bb1ba10e76091812507390fee252872a87d31dbc1e6c5490f310ea622486fc830709c40c143438dd21de20f1c3e10cb500c60188d4c82930a3482b41479c3638c41c28e1e81eb1944052407180ba35ba023c05b01ad00d600c90e48063011c6f881490062078c6fa80350752000a01acdf101ea051c03881491bca00d401884fd09e645ac6f0834301de107a1a1c06b1be2049405280a3078607740fc8db90b160fea0f1cdf1028e03d40188de900e205246f28035009a01ac09285af242a43541b78d7301b2037c42e916b0146361c82790751bc207e490f8db8828f009c0a38d7281eb00c46f48df100e205246f28035008e01ac1d58de1005a03d42dd83e9068503d61e680470756378401680311be201c40a48de5006a13f4279844103c6107400b80191be2163403582c509d6184434a80f50aea428c35d865b0cba) (q (ReplayFast.packedGroup 6 0x2eea5f5d45b1dfa514c05a935d17a24c9c14f8beb0e1e3df277ecc2b27ce3bf49d682751e21516e3ca8c57277a514aa2cc5c9051903767398e6d01ba3a4aa2bc6f904c151561dc8426a0f306bc83c54539ce64eb4a28c1b31e1550ce9569432a89f179c2ba5433a84650caa26cddf1b8e069c6a75433963e50cc5a2544ba17a43fc1005433826e0bcc197943315e205fca1c8f5aa8671e5462b94331d0e3d6c0d987591ebd51263868d56a88f4f9c05a935d17a205fc14f8f5aa88b0dd4a21c52b08394ba69748e8aa88305bc2c78260a73308dc9cc543f9c32396c0d98d6ca87b4c9c5dd543b8cce1082a0bd4171de950e614f8b8aa86f174c3484cf399e6323aa1ac47309fd50ce0bf8cf29777323c6578bbb27bf14941868e35021e4f7a679ccf317a250c618493ea98af303462b8c2b174a0c0c9f5542f86164a22a16c55d0c054f0e29793c2a7334e6438f542b82da097a0dbc1b716a950a606a8220a84f1c143c35397816a314c33593970fd9361e06c90232762049401881050046186c050934a808f04940238d86a84708dc14443ef82da07f41f781faa7d30744110903d015e199c9f4917ea62702bc989529982c6508a141d29905055096067832e9bd347c431f8de8a847071c9f9c75304c906de18e81b6a7d719ac62993e9a00e4bd29e6c22d04cd4f0629190269ef307447bc53798632407a8f8c64b23e13de618c8f78852705f43828292a6a34a5c82b92fb08414ba674281a51d914b663339324a42f08dc9cc90230ebe485a62ec2e50ed1138633592e888ef2ecc6298c5c878b33b46758bd10a1211dc1e2852709c1417e2dc81c684ef210419341b7836e09dc9eb93b706020c9482f8841046e402440d8b89163e2c24629866b03962b5c107817d1ab5417e9db8301064a210440d8b89163e2c245a2866b039609e27bcc67b20bd09de9eb81b7276e09dc18080d9064a210c409935101522c7c7bc8b6f1612023c96c861b26f22dbc04793ab1dbd3de618093b7064a21048048c53103608dc7bc8b08a6a306dc9db8301064a210440d900904ee4f0411b9350a7830bd432685170efa1b249f78789276e0c0419288450f622e2c5a293ab0e1a1d029dbc2e316114d4658f8b0918a63de60e5935115ad06de9eb8277036e1bac9fd8277036e4e9437582f501b23de411b939904c2053c4af93c09ef32d145788b1f053605fc5c48f5b0cd64a5c7bc53a58c9e4de63c48c66a6eb199c9f552df8a4e2b5a93bcb1f0cd62e22839ceef01b63c4a0dbc2770eba06dc9ba827705ea06dc11b825f02c6098c37986e30eba03649f941b7836e074413b82f520e6058c13281fd0ede4f32839c1b704ee03649d29073284549ce5c48b45171649cc5785073914a074417a875d0c9e47c40fe91fd029e05b40a28319203e08ec12e902d26f2029400f8674836f09dc0db82f502c6097c4648b4527560c041938841200a2c7c5c58b890e1a4b7a464c64f119d1e069db8780836f09dc5a293a5064e21048048301163e314c9d28327108220ac17a830115e206dc12f822d27d249da0dbc157274a0c9c42090051c6a211c4068af102fe06dc0da80671e323d6c4629297260e3dc483988c91e49508e3cf8f7ea42f08dc81183150ec2485aa10c20d283f05f4147541d8a563ff2a0dd0e504c950663338786a42b0bcc90a825ea82f036c752541582c607faa09c16b04c9504632881fea81f0ee41fc927124450df633f802323160df2a06c77d2672502e0ec937aa65710bc9954809886a14244045409816a3c4aa03ce1b21ba4b62094c0b502514dd606c9374a80b2e2c1538af0a8071dc4814933884ef09dc5c6540182d2097a9ffc5bb1ee94f365c593cd16894ff63b78264a7f7058c13253f985a2097a9fbd16107e94fd60be80af04194fce0a281211ab60c5c16e828d0b92075401a8198a7e3386c58453ef8c9a1dea9f6c65103f94fae0579324a7d31c345c54ca1994202d45ef53e7981a02d45d253e586ea10829afd35f18d54f8e217834507a5379616482d11bc94f8633d844d0d614f7e803812aa48b491485153d18a5e19ec9e853dd89ca13d41fc53db8bf61aaa9ecd33f00454a3e11c928ea7af03649d153d582ae09929e8c0d526494f1e0aa9376a7834f440a2506ba5ea41ac8bf5281a01a4a0213bc0d904ee0512277c4e309dd09de6fc8276a6eb22948114277963e09dc3b1908b1082401417e879d26ea3dfc5c4866b278e1e045a282751e594dd658f83010ec609dc17283251082210c80690050f3a03649e093d326ea4f540a25375a2aa2d149ba8af0a7ab0b94180832510824014421900d27a64ebc0aa82c904720c041928841200a2d144af8e3517024e5405653d38d924e0c3b48b8b09a6493c5a2427784ee4f4c9ea5351862e356c0be935104194f5658f93c786020b9419288412012314c56b82e506020c944209005046e0c5c6ad817d051a1c143c1851b026602bc9e353d3963e4f0413b53d182420c5c146871f27971d840ea82dca7830bf417283251082210c8049005201a4f2c9de93c0a79708dc18b8d5b051a1c142e487830a36134c099876901a21b248aa819882530474804881b025220ca13bc277163d4d962959324a6bf32049518bb284ef4d8c17283251082402413b8f3195ae314e293935e84ef314c9b182e5064a210c5a2884126ca) (ReplayFast.packedGroup 6 0x3712934c23724d14e5e15e8c5289c302d42704d878772361a270c4e118a50af63f782bc902311344084477816a355a094c1b7163e4e5c094879108ed322e09b8ad682534e5c09482f5191550b628b864d0ef93bae76f8eeb1dca1cec22f83ad1dcd4f4e80290a2a72f4e5c0db539982fa0a2a13cc30b103609e29cbcb1f06160bb45c6804716120bac0e58129026e2b5c08e8c530fd2203c1168262a3f711348fd535f86020c923c0c303200a20ac3c08832a51b072c0f3527fa3560fc492ec03f221511de09b8476825304a40db5259a1fe0024885522b861619ac10950078a260fc2786c5d30d251b7e37686df241d3bee2979324825304dc0948f07163e1bac176804708ee1e449f7832f01b202a418581cb061e2b5c9de8b8b168a2dbc629808f0fda3b7c3eb881f053e03a41068af1085e05f40e285fd16c512763878463021e12724d6c5c90e5104a609b81288f4f1e9c037412982524f2223bc9ad15ad04a658f93bd02520c3c78381cb06162b5ca118c5302fa3bea094cb1f05da011c1858b45277a3c34197879508ee401c56b82eb039604a462988d10fde23a49e9500797e251246a2447788ee401c9af4f0da77a2d147838b8d15ae0cac08e8f0d1efd3cc62fd86b284db09b46294f0d83960c2c1758f3104db1fa43f6880f103e09b2783c04716113bf627d8081077e48aa77dc8210419371622684230cee15d49a18d878b360fc26a6c4631a9314946e24cf3a1fe00248774cb3918a109a30cc6191e924a3474a46198c3206ac0d88f3c98af0de47814bed8a5e40a21f7c2d104ba07f2023c047036d033e9fe81fc808f0fbc02382f3019e0cbc0b193fd1457058c1799258819f058c17980ce944f1e44327925d065d1a3674d8f6503463d4a30cce83034a3a1a023caf107de011c0e882f306220cbc3c8878d0eba2fb411b90230062186c0fe814f02de1a3430c818f1b0e28ac51385d51bd92fb61f7804703a20bcc188832f196604dc3c8878d0eba4ec406c8c5717da055411d8cf30b8a066c00980192882046c8fe81fd014a09748164cf383a20c4487c936d0ace462a659c2f302da49fc9d74bed83a240f465993e917d932ce17990c9238e05bc0fe4c5783a20bcc16e80310c3607f40b7868d0c3232ba346d03d2192352226dc6eb18ce186c34683d50b9e136ca13875a977717143404047826e011a4d7c2f30de619543bb49ad86124fac5c446198b7e35321e2c5bf0c05011e56b8619078a0bcc4d6832b19e608dc1f7875d05e60364186942302fa2c7c05a8c53008e1fb416e881f21263bf24d6c32f061e2d121e2c11d07de0bcc06c87910c9e21ec9f7832f05960be418781fd0402323c0b6922f016a314c8778efb0fe23c341e28f068c330fbc06c826b060a2eec6068c530a4e1fbc4748c57135a26bc17987910c9e4e949f7832f0eee4bf462c82cb0dc61bcc27184e70e1a07f4100878702da199c8778618977709ac5dd817d20ae065c94b930725f616fca2980b5287932863c8864f0d552eee13583ef177632849cb829f0e1a3df46ab8cb30baa3dd42dd942d0e514e5e1828d41196a05fc9cb4ca187de0bcc375878d19170cbc1648262977709ac17980d90f22193c9d2877b20a20cbc3bb84e309ce0b2c37186f303fa08040a7816d014a43bc00f8bbb196a0a7c30c9039273118663558619191615d25ddc26b02fe32821f7c3ef17760c4418c93baa88f199c97a54299efa3a640d98fa0a7cf0ddc2104bbb977606da9e4cb89163e50c456b4bbb87de0b2417992b707de0c3c5dd817d032e4bec2df830f06264ef4a298af097774ab41f7830f17762d129b3c651089a1aba38dc46d0e364a6636f93869e074b0c6f4d37b0ae9328678194471eb64f9c03381b3194217e47af4bbb95e20fbc1958f6502fe2c7a1f7c3ef17764eea677c23b0e512eee6fc8bba87df50a45dd83ef05e60cbc0a8895f25324d9c0e882f302c607f430d80311bd12e9667a870b19dd0fbea148bbb174a06440c7815107de47c44af8d870ebe1d842ba43ef87de4d9e17992758f320cba5f6cbed17a22fbc2ea9274974b50a45dd83ef026e0bcc19781d10f3219ec87c936d015e17245d2830d22fe1fbc4749366974b2e945e88bef053e4e663868f7ca6cf2e2c9518b4487df2eeca14815107de063c9b387610ada361a9b3c237051a257c9cc43ef977650a40e883ef044e17140cd80d903a25104179867d006a08ec9e443efa8522eec179832f0f2a07449b383ef26ce159c0a8918b04724ec4a19c4f701f90fbe2b1855905e60fba759c3851d6550a65dd942928655106004801305e605bc0fe81fb0cae02929f4c30d27d150cea118b4515ae0c149f4542997760744a1453e782fe3a1a839d0731d3503d607a81fa9d9b08dca2c8198977706dc17994331776058c8ed8163038e16fc830816305e6036412f800900260b4411d88cf20561634052864500692eeea198137177539ce7398ecd01c23c229c8c4e309ce109a77ecd89272208326a6d35d0c052eee179832f177608dc1468af10b92066402d801921a605446a68efd26ba180c9d6c6a70d3610829aec2f328813bf69de8e7328a23c126a6c23705e64e643a693cb15e232be0498d4c97d7353c6ef81b31bdd2eee869817d032e4a5c98392fb0b7e2fac5dd8cb5181a323c14f8f7d0e1e4c9c6574bbb8976))) (q (ReplayFast.packedGroup 6 0xa8467049f7852e0a6c66149cd840207f401e9200935b00f412f498d974a1c3438b8d3c907b4f4c420480985c607a23eac70d24ad06de213837508bd011e02381b689b70bd4131412985ea00446a9408580224e0a023c12909b6487c06c8047025220f417a84db0622523409b832f0faa1dbc134941310121d7430d803120661dcc4d682d10472263404249ad825220f417a84db0622523419787d50ede098a4c6c98d13ee4f7c50f48098c3600c418889ad28d632cc8859361023608823eac83d18f60bd43ae8129008e1f540438e73020a145c819877d0de62734008940105a231da3eac83d0252011c06c87d50a2e20240aa82d1077231dc19d90491967007c00880a298ef0bd43be86f30dc619fc11181892819202641e82f50a2e1df43798c7b0eba04a402380d9280220244e6c517077249c41b39048901351ac051812505b91f560238b09008e03640548b89139a3ba226dc047025220f417a83110faa31dc11b948d09b6098c379876f19661904a118151032220226c0c527061a04aa659ce730cbe360478344db808e04a441e82f506221f5463b823709b639cc28b877d284604140a881911e0e20264af933889b7011c41e82f50faa31dc26d948d1012145c3be86f31dbe39b47678af098ef08dc91e480981b2011c05487d509b6523409483111dd220245c489cd8c5a2dba404c129107a0bd411b81051e0e1d74819804701b2273463f8c8118f2508c21a819126723baa3edc311065d1f5640484db008e52340948311107a0bd43ae87d50c361dbc0188263206608ec63b8e7317161f6c329864112be2e2457894690aea17549ff8f7c98ef011c06c812928f232ca3eac4db008e523409b883d05ea31ec70585170efa1b243ea808715ae2e2c29387db18ee503ca384c7798fe31ac63b8c008fab20f417a85170efa1b24023948d02520c443ed8edf1cde1f543d892729d9f069c0d98edd078a3b9a737c0d9267e002401f923d05a248a405780e9077210a41f84e0b808e03640548e7319671f6c76f4c7b85ea1bd428a877c9013136c09b948d107a0bd440485170ef21b2456b8b8b0a4e2d145c48af10fb631de2ea9164917f0c347054817861a45fa404c04701b202a47398ef509b61f6e57894391689136ea46813702520c4441e82f50dd61e3413182d1046e136c023883d0f1a0bd437587790a2e39cc06c80a910f61f6c77993d5008e3b648728ef11d9e11e45bc47db82520c4409b883d0f1a2024023883d05ea1bac3bc85171ce6098c11b82d10fb520260238c0100ce133c63b44db808e20f417a86eb0ef2145c73980d9015239bc023883d05ea1bac3bc85171ce6136c3edc4e709c6319c09487db11ce1fb45a28ad7060e149c8bf812b015e09d4a0c8cb28fb7186c40b921089b720f417a86eb0ef2145c28084e709c6319c30d887b008e04a45d98c7f18f631e41868435101203b405787d10fa61f6c659900510de22fc33384daa91b04a4188883d0f220bd4197548b88a217941bb83aea913144c1fc84f50921521e175884126be2d5250fca1f0a5640a2659ccb30455521633d93249d1706a47454d318c6a34c2a41c2fb063d07860f08766a903164c2c78264a8ff199c0578224a5f34be4112547d8ad6158c396547b913a1e12a3ac15302a2088aa38cf771e82079476f5263a5ea0c342939262a88f06c4746538384be51040bb52d5831215d2042d18b0442021496a483d907a06da86cc7170f0d20f609b883c9e0f1d8486c483d971a04a49c18f070cf620f2783c12906220bb493a483da70620f411b8f0702520c44176826305d608dc09486c91716256c4af8ad7284649140c888d125ae496c3b38b6f16f2186c37b86e50aea07641dd5383907a08dc783812906220bb456b826305d608dc9c1924511a120f609b883c8cff19f433f8574a7370b542bf49ada8da51ea41ec9ad02520c44176832f0f3226b456b8f07107a2e3281fd005288e0c1408e9009200a45fc13d80af28e220ca41ec2eb168a0c1441e86671712149c97a862b11c640fc806843b0ed62d8c285939aa8e7401497a483d82520c44176883d28ea51caa3dc31105da442ca358226a8eb02bc6ab87171c2d20f618282eb023a04a49c188d111ba4024802917f25ea09ec0578667107a51c60e48226935b2e340948f07135a19ec176812906220cbc3ca947b0d9251d40579470a8f70bac094804701b251c40578b8b168a2b5c95188e3201a19ec96b87690ece089c5b785010c3651ac3e649ad85da04a4188832f0f2a26b433d812917162bc45a2946928de0a7c0578f7d044a17249c55479a8da4cfa4d6d46928e22bc40578b8b168a0a7c7be91010d7626b41125477830a508a13dc3070a4e428c13d812aa8eb0bb41889473844e0b441315471a8d251be6ab8ad6a6c31d7c9b0546d807a0992a35c2d103ae5004051546997161c345a25229a452089a99fd10b0146004c0eb933f245308842e2819aa107144c8414e73919a2c2203fc07f2451037606e8e7301b6037c772546781523bbaa32c8830931518e23784fea8c30ca4a2fc2e3064951762959454a8b7098ca2087ff0df1514e0a7815504c149e62118421077e49e2a28c3172161512622686fca47b510491e825ea48b4014922544184be1674131543d8e0a12a226fc86f10fa0f4426f847a9b8b0ee422684230ce6) (q (ReplayFast.packedGroup 6 0x1e5409786670d56186c32893811d9d04be0978e16823303640a2830b05de0c3c8f08b8927d62b5a002c00515e1045611790f6800b2c7c09b8a1f16aa0014984804716660b841928841200a2d145c5822f052a1c343c084dd2581001658f8a1f026e51c4397879b0f3e0c2c5aa83170242044417b90330c9e011c08a8b3302220bdc135812703ba03641708325108240145c582a3285e257c5c087191eee3c940128165000a3d043f0858520ea430208acb330a2e0c5c09082f72066193c1708325108240144af8b8b285e14bc1dc87cd232a2e02002c119000a045238cc31702424f0c878823d02ce356c14693cb0e31465627f846f232951c609b8a1f008e2ccc5aa8b8b05463dfaa33c6b3081a1aaa50fca1f163d48b6374902c943f48b4a338a1f290e1e24a385487808e2ccc5c68b45211621044219005201a38d489b8b81095e2de250fd467245a011c5998a1f168951e614a8cf6a8d70ba490d5467826e2d52a0fc3451f0548b658f922d062e04dc023830b283e1e245aa9467015a45dc057817d16660b841928841103649dc108541f862e48b4088946b0c9e17eca0f54718976519e0238b330616519aa35c1370616011c5aa84bb1666519e1708325108240145c493c1170148b609b922d163d51460b281c6a45b2e340238b3316aa48b48455439829e05440df541f8d661aaca03c40d23954bce2678ffc868714541a14d7788a235da94dc78d065d49fe0b280a103fd47863ca832ea32b02849e1516d847a0a3238cc18d0e3143de3868780a0d70c04739c2a30645354632687748223044458442158e1a3542088c0d9042a04440a24e09852a0a7466b4da7854633d2411d2f31045362e19d833f196645b213cc51704f135de2fe86b299171c1433390348ef7199c11541119bf2044210ac111042a011c188877b0f1a2bc45998b8b05ce322c5a294691aa237e456b4d51860e0a64117811d0a4e428c6ab90f711ca02bc0e4882d25360882402c61b1009322e8e98c8a900b1b243be477b82220854270c2f10fb5086635d872882232c2408880d90432051213cc6530dce1dd2136c5170ef61de4320865323c108660888215008e036417882190f224fbc73980a915ae2ccc58f93bd023a0c2417381cb226a2d141368ede8433044456b8b1f1712072c18484e0842716f42ba4111961204dc13c8b1f16aa0bf40e5804716660b9c10a8111168a08bc14a8219108220cc40282fd280e186c06c8d770152145c1dc844d07e2382401f910b1b16037c6a8411185fa011c5998af1042a04441518b8b0426201604388cd0fa3145c32687cc842717ec18b81cb008e2ccc17391cb015e084c07487d10fa6206c409820d03ce05f40ab81c28427036421484cf16c610bc5b7811f8a2e19341dc927e82230c5c13582fd0396011c59982e7024e386c42088431036472c0578213041a41ac337811f1b4e0154088880523295066374877484f3011c13c8b32a82740148134279826e0b9c58f8b5524ee072c18583251082206c13c8213168a4c7e05791b2a6270364a33530f8b760a3a984c30b060e323a775d00b1db1228e0c29034842b2e3410a8af115ae3bac984930f16122d54a4388a320122dbc33d844d0772205c057931f240a2d149ef8b80a61f2b5c5aa82ff16122c7c6299009290d4c2658493090622011c59982e915ae474c5a293df207e2e04468913716f212bc5a28ad7061a149c0238b3305d204745c5946921ee51bc0e493129d9f0ba43b686d71d9d4c2656b8b1f0612072c9de804716660ba408e8c530fd21fb4407881f045a08bc1068b4502fa0c3c145870528dd3bae10a8af101b205145c48ad72792474c5a28b090c56011c59982e9062200c481f8eeb11a2380c89b8ecf0f31474e18a818523a61fbc47490a325ea1c14333930ea3a7205c05790bf9ade3bce168902e842b2e3409b8af1008e42fc5998b55042a2e2c15183271082210c802900d1de6474a835c1cb05fa0834407817d045a356a779cb5506024a24835421596aa2c240238b331de60a545a28b55008e2ccc17488a3290e4d7c5b790051036210c806913716f250641808317039608548e58b81015e148c10692c925813bce5aa804716660c9c1808ef31086403489b8b7926122d1471a84af17014c265848b5506023bcc2fd9309268a2c7a984c04716660c9c421900d226e2de44518b6f060214bc10a8b810a464b043c287050cce4c94057941f2611503611e902ea17f04dc63b8b0916aa2e24315940d17160a8c3688327203642faa06caf1026e5034a0954199bf22c7aa09cc7716aa2d1414a82e9290648b69168842a81b2e245848c7705d22d54315935f290e210c802900d0ed6134c96090270e0a333458f421985f6386a03fc21900fd4ffe0be820ea7e30aec12381e6a1eb0c1c38b90f51c694f560c78220a7a71c9c146539f847a0b729cdc1d1206207f499fc03d24e7164c0bc52719dde44647a9522da01a484689b8ecea3eb4024802924505a23bc210ac12123e9084610a82b7042147d69cd9450a2ff164c0ff516588b24e7a835c4b117013bce47590050f72521c9f88c709de30c348354eeb85d240fc9ef88d11702486c89b8b6f0afe2de276cc30524593b3e2638b789cdf12ec5c54e0b83623eea69ec04123e931de0238b32974b163c37d4a1f852a3dfa4fbc9f7197a) (ReplayFast.packedGroup 6 0x298e9e3826294bb535c9c144dd94be298c26e8a5ca6374c6c13251ad8c6a46b2a99c35d221554260a79508aa6341dc132552f8c361ab2a96c42b156554ae0b48042933725d4a5b899aaa53226c3dc83271599549e04e8022aa4b141c57b4b9d972a2e7426e8b96aa4715842b7866298c31564630552185fe0c92a8fc1ff03fa43c416889acaa3b1bdc130551b8a0e14145ba4ab58a0e141455a400b8016002406b52538916494aa8cd32f15d6023c56f5517807e54569fc81fa99f710cc67d55138b2e1ab29abc2f326ad5446a6a94c31ebe3a347ba8f73072a2e7a9fbd3f70d59543e283850316fd54369e492ad0155542e8d1841caa1305440de55078822540aa82c14f0b324ddc3315503a10e13429bbc2f303e605b49bb54cb8b2e0d82a61d4c329962b0aa80c52120b153fe1fe908706f64d2c00154fd85e650540b191ed19e553ee17182e5161d07be29081ef025553e651894f7811e2b42a7ac51d0a6d299e21c842b14cd4d66179803f26b153ce2d285daa9e305bc2c78896a9df1a842f9836707e93d7ea778f5b1ebe06cc74354efa9de3a540d48e8ca9df06ac0d38f74a73b19249ce54ed86fe159423954eb8aea51d48ca54e98046534e11c80fc9f2b10cca698f95079e3e0aa73c05b28452f9e283850517cd53962838c5c9a3b10e468e54e3a0664dde9bb82dca60f4c1c99354e1935a51b489385950b1e1ab2a6fc5650ab21be2a2bc14f02aa515aa6ec4e70839536e364937d85ca4df462e54d98bb21d12a6bd12704c95356a6a934c9f333e647498f5d1f263dcc39c82aaa9ab52dc1848305190d534e219932ea8af15cc2b09456a9a3216c17287d8a99f403496b54cd8a420bfc3ef54cb854e0a6c5ea54c9952631a4a5e8cdca98f0bec13f44dd85fa0b8c0e5945f09ba42da8a4d14902595316184934ca9872e745ed829f1795137642084dd1065530621c8433193d52fe2198c36a97b10cc047932ea977226c3dc8326a973141c28285031a5909de17f812d201209da611cc2318622e7429283050fcd52de29082ff0fcd52d627a84268d77098c35d94b0a9674a3c9ca54b1a8824e9aa57c8730a7552b628e90b6a957173c35651a781f2044c081d1a70205340e6888c6f25ae340aa0cc51d09314b262b885670e593bc6802900903a20c54778508f8772027c227908e9e1b10b4786489d8602227494447878a2a5062107c527200a206c3c392c9041d52a60e5820ea94f439497294a5a2320fd2a51c379095152660c280c7044140760c7828e9a730bfc80e4cd399a634e466c4cd38da2334a8cad195293215d2a3cd0db02f616641f849f793ee30ac60e82951865505ea3c8cd89e2b505c78a54a1a40205e42cc8776a9273d6ca498f40a93f176475e549d8036005406b46c1a0521b0427f549b85420a946895499806a007c06b549784860b72a4ac6550dce1ddaa49c1a31d19521e76e8e6d03563b9a9e4c16903794b9e3618242a4e3056461950f5823a2b5a7d1c89d1c69084680782108ddf1bbc13148cd821e43d2002c04716662334002927116a9233646682ef0fb604dc9e44585860e161263bc30b18a5233663b9487119a011c5c48005161205647a98f231f462e2a8fac31523e949c61508f7e919b521c023800525ce2c240ac8f5324e205d413c88cca5cf00140238b8916120564973862b1719334e3678cd2a92349249728776a5370bc4187929aa91f0bc41a1548d84163d92a43c19f00094076315901ca8f70b841718c64a8e30dec030546f85c20c92a34c2e50ed50456802811509ba493aa27c46d09fd43362e390cc8107185c04153eb83960b9c407476d85d21db29ccc0af084106de29581b724094e162f5818d0389322e0578c8a9a8740343b38813101e092c0f44d318fd21fb4407881f045a4e641064c7f98fe34cc641862d1a8531fe63f8629270931fe6988c7e8feb0bdc3fa50f382ca43ca9dec6670f014c268059482a4ef0bdc16e524b881a46aa908c5f3289d47862fd81c4a363166432d5195803a005c06b50f785de0cba69cc6d31a710c0e181924aa1e702840fd46c58d8a11bc1214005800a2bc2704c2f70cb227348164da78c9e27343bb483da9060446386883c800b044400293ba997b369c6618e091979369e8798e091b4d43ce689829919c1436611f828a9d9f061418a93e8943f08bc12d481189c646c23c0c185062a40f238cc30128f5090674d8eef01c23e6a002cdf9000904be3af824105b904460028111008e0c4409b812f16662b5c5c591d3061a4fa45a2946902fa08bc14c90f32145086680490051de104be1778311008e4a6c5998ad7171a474c1748b45207e234490841198cce1dfa002caf10222046417b8005008e04bc5998b1f17162b5c9de830b2862314c5c490090fde193c42088e904322d54140c2e120d508662938b8b16661e4489a92fd0eee2d14a3484e509c6145411782990f0e4cd4140866704322e0435784a9080e3c42097c119000a044406c814515ae4ef417b878d226a2d1438c85fb1942199c0974719a4ee04ba2c2c52321b104660028119163e31dc18580d9171a2e2c56b93bd28de0ba43688c5328621c2c3f487ef17122e0480688e920861d9c97a85012702186c333852b102104660238b33000a044458f80d9023205141858b8d168a2b5c9de8c5328621fa45c4900d0bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6c0e2805b038e05a487e800305da04dc84980af06564d84298879b05da04dc29d8891201a223c8029009297252c411b9507aabe555a865c4dd0a621e6c1769549026e067c02a80af0a32559c08294b92aa602bc2988bdd1d2637ac7b98f831e525554a8386bb1f1608dc11d838721961ca42e48f5caacf52e4ab2d31b1461557ea6e92d72abb2d2c96d8b9297bb10e4219931b17b94e2e28f8649aabe14da26ec53100aa13748d6879b089a0bb4aa7955d0c361924350813706564e2aab1c5cb26854e2e01880af0a624e2c51993a72ac314ecaafc88f201255629d3c43915d14e2e5f58f5f00b64e9c849936105ba1be411b938b118a17245fd9554aabb11341dc83f727ee2fea8d6c44d023d137602a84dd0d4e10a429891ad0f22051406a80d10a62051409880af297a3b34aadcf5f14653b3676692fa955f14142818aaea35b02bc298879b026e14ec4479009297a46b2aacc8171585555e40b8ac4a97b14ec44a87d72a3203ac0338b010a7622543eb80eb00ce52f45ae5547815e551ca8bcf5f2a32545aaa3c05b274d4c6e186934c89bb0154aa995470f221d74057853117da02a40a2812101aa034498d804302e2468c35687730ede555426d91d9045a3d7c533951909b9468e8d186070b7a2feaaa3c0550a621e6c17685192a8e1ab430d8c61227200c413182d5046e08ec394955589a2541c295950aaa8f14c43cd80550a320bb4aa382d305aa468aa5fc43908662d728d1c4d12a0e14aca40841d0882468a533ca67297e2992238c47129614e9e0cc8565274d554e83b83612aa3166c13253a780b6066497d8559046e4e9a82ac23728460a340dd905504c1553ea70910aaa9b3dcc74981a71eb92a5e2159337152d552e2f39060a273165489c8662aa93538487e5547aa8a181c13185650df155162c7859304c1550e2819336aa77145ca9c925d07ed54b6a968aacaa6b1a841f882178b220d9a02ac0550bfa482410b4d0d8a0e140c6865359825a402ca2f519985c62c328acc301216d31f6180937c94bb412c3b444178a3e14dc447889b200a1ee420b8307266e38d45ac945f18f9105e28f853711361ee4a64830128be2bf210bc4cf00aa17f422886ad0c3600c410b83af082e1e440e281c7245e0ee420e84f10a3614bc84982ed015e0cac16e82372a1e54fa20bc45100aa17f410b83af0d5a14c43cd8a5d2a69085e02a85fd08a21ab430d80310a620cf4208841706ee456417687912a1207148cc863d268646ec9b0821725d946ee187831120ad46661ba82ed0a323a628acc53108a201542fe86ad0822105c1ba861b00621e6c17a87730ede54ea5f6c5050a062daa52ec169038d0156267805486b301049ac405580aa11441ac8a5d17da0ebc35691eb23752fb65f6879114ba0d6422880550d42543c057832b026e45641dc841d09e213cc28d91992a7d55063868b42aa7f14dc44790092a7b205c9abcadb266e2b2a8ccc2f32046539ca255159aa1e0bcc05790ef040247f4849915909722f3e77e8be5111e40246bc881715b64cdc3858bce97cb14dc29d85210a3a10cc5f24d798a3e35e46ab830b060e2eda5f6ca5d05e60d64228805517f614c43cd864f0efa1bcc5f683af06d20ee48cc841c97db14c43cd82f30c9e11445fd877d0dc61bcc39785e507de54f45f68079237e02925f6c2f3040247f416582d703aa4d5c5f69194aa7b0bcc19d8369077210742799357059607f40a78f0287df0bcc1f755378a0a140c508551380b6512a52ec35908a201542989537075e544c52e553786b2114429885f114b9545e28f950f2a6d4fe611b938294bb4c6c176879114b94c6e3cd814505ea14bc06580d127063e5688293c686b30154228835905e605b47ca9517075d3e561ac816d05e61a849fc81fc9dfb292c99b8a3a86b314c402a84511dfa0ebc1ac80411f2a0bb43c8931a9f2b1e6c132876f0d593bf62988055001e00442288bfb0d4217942f88efd281615d4a6b823b0f360bb47ca804104bd3e5622880550a621a842f285f11dfa2feca0594d70f360c441768011001e15d411d80af04be538435d940f051a3e52a9bc537111e40248d6c81714613e56a8794dd1f2a46b2a6ecb73266e2cfa77ec00f00222fec00581210a5e10747fd85750476535c3cd82ed06263bf2a6bc00f00222ffe17a93390ef92fee27194dc972b2fec5ff93df172946b65268a4b1486290451a91ad14754ea6536933714c14e7628f8537111e40145708af5285e2bba4d4c51f1af125d64d4897527be2662891c75504c901c61398739185901562678375082e1044228853100aa54f4176879100e2448c3508e990a324ea49ce8a5d82ee2972891c0710f220dd402e841708220cf422886ad22c2448a038d10d00e1448e176832b026e3a64274851907ea01e488590ff278e407a74cd43528b501561ba837700ba105c208833d08a20e0434185312a7a0bb43c894e10006535c35695370d7652c402e800305da0094122832b026e4d840058217040e3d7c7cc8a3322463a1c73c8e951d1a3a6402a88c2a247038476f8edd22463bb2a6bc6a129ad54f61ba841708221144298879b05ea0e94356861b0ee61dbc018953ba86a098aa9cc51707e150d611c9434aa6f003c006823b286a4d0c28c55358c8e19341b454d7801a53849fb851928b650d616a823b2869) (q (ReplayFast.packedGroup 6 0x2f323b2c53100aa1e6c179944b015e0caca73951b09622f3a242c4f109f61072042c3b1004e14c4042844d08a2102c3528401090a17c63ca8144890b31ec05785310f360bb424280d306220df437280a9000612c49298a5f05aa441c14681910e4d122e283850518990df6057837c890b14c463d879b05da02bc195837d0dee1b94242848b14be228411b942328b246521bec263046e297a042c027098e0ec401380af0a620214356876501a603340a282ed0f220cac26284b10be20ee4289908d24d20b4411c82231ffa1074276837d038e0974842849086fb0ee420e851b28ea4db42b3837d06ba4bbc998cbdd2ac94bbea9f85072a4a41945c98439293d49a62898263091a45444d6910aa11b08dc817825f247a43941f947658a62009c04286ad0c3600c41d880af0016051492c82ed0f220cac26284b10be20ee428983f309061234132826325de0b5411b81c507d605f428d8baf0eca14ec4479009200a54f4283955c975f2ebc5eec50714992ebe98d8a528ecb10e4832853714d2223c804881b1772205c10681cb14b517c66308a5f046e0a3413186e50e4d021601386a1010a0ee428987cd2a66401a042c531004e1a8463d879b06560bb41d880af0eca502c04285f12662297a2f8d4810c0e16fc2dd908d14bd02162f285f1252a2ab413186e5010a53aa556c2d1046e4db23b2c531004e1a8463d879b06560bb41d880af0eca17f452f8237284606ec12f4a5faa360f5429d888f11224024802900d15591d9601383b10a6252043508c7b2a36002c3cd82ed015e4e0c168823704764dec97d91950bca12c49ce954d07ab2f7454a43b1804e131c013853127e614c493486ad26ee04c406880d5004e49a42979105175e3b34a118f5f0d5a186c0658121015e516c533853b112221bc8068a5f05da1e44a8d93a9297a52cc04380a5135a51b416a86c924a61d941d883d5189952cea1994b302da4fdc246826494bf14ec44790050a620354057879b00aa12c4a8c8a5ea8b713140135433829e054c0fd53f782da010a9f9c6a520a94dde3268f94975f54245d781c6a4d3009c29886a120ab31ec7cac1370f352ed6052816d24be26b25d7c16929652ab6a8d950694b72ebc99b8bb494a7294c99b8a5a952f14145204a95952a2a5ca964a95955a4cdc54a4c57824249a202ac64f18f5009e02a87950a62009c0a248c997d64fca013c055004e2324226875923d5232602a802705e62324352951f01960bcc0b680a504020b443aa8262919304c402a80270eb21ab4891852f220a03440658121029e05b49bb9395278e50ca02ac02700aa232462b844d0ca247ac3c882f306563e54a78905503a240f40fe85bf26bb058c3035055889a47ac32883b90016512ca9a805d17f53e5622691eb07720bcc29780d501960344882841d1f2a058c2f981bd20aa415a7cad1eb0b7a194417993f70c0e53849e3935c98af23243c8802705e614c4abb851918ae102c35284012ade33cc10082d105ae516a62bc8c900aa009c1798791065614c462b80d3019a0744aba81fb000605b49b084d1296214ac7ca4c57aaee232467985310f22146401382f328ae0caca5c8055015e134429594fd0d5a186c325803118ae0174a73841d09ea12a4abcc7051af1315e295910505e642f4889936118ad53f617986a129e253f4100844105ae0b64aaa5577826e2322abad4e10149232601382f300aa14c43cd864f11920ee42268517285a54e41fb86f32ae700fc1b355718a3e14e2ab7c2f3019a07448fe81fd007a0292464c531028a009c298879b0c9e1cbc1798055024214bc06580d10262134446486ad080e558cab480a521e2157c2b3954f282a47dca11556385e605b49d783ef04bd553e1a085710ace552639484a891931344aab82f3024204c4819852f0c9e1a9ca78910523464f0c46494009f33054c0fe4ca58a0a140c6804c8999fe4cdc66d4a6d8a0a140c6524a6999464cdc6444a5f94da297ca178a689e4f52fc7934027804e1e243ca8f99085211342058401212a532606a8121015e14c4098851909761d3c3aa9435051a098c16f853b11361ee444790052992469c29d889b0f72552499754c9a6be532471a8c6ea7e7379c6a78def2196378a7ccc0270f2a0154aa793f30d423e6484a4a1d8a0e140c50e53a785ca4d7a7ccc3b90a5e107412284bb0e9e3ff40e28f991ebe4e9c51953f38d5a4da49f9554f804e0154aa787892ac61e5484a556d9f323d7c533556b89760dfaab1cc610a5e034425d875506fe09947fd85990cc5553e01394ef8eb21ab29b4d22326d20fd28a0d22307e943866b0922322a1432e026914089bb07143568c6120c1009e02a853109ba009c8d6879b05da04dc8d6844d0656553c87094ef21961ab4893c61b006143860b4940104d2010c2cd9126a197542422694ef0d5a0714954909323d24d8419e9562804f432c3c8853109ba051409880d101aa048417a875d00aa009c35381c5038e05a4ab485670ada418497690e0aad30514090813120664f0c268955788de534aaa4c08f16322d3c3f1c2fd28bd009e86587910a6213740a2812700aa067c12284d10926009c7938e931e523c6c07c804922f61f8c08951a7947a28d487ec2e326bd3c9e520842b147d009e05494bf1d263b947948f1b004e3c9c8d350cb89ba432c21486a70a62) (ReplayFast.packedGroup 6 0xcf440884d12a06555c1bd83bf07820ee47c295752a0a532c0215055804e14c40ce8f95028a0bb4195879108420ddc2629055211b434c4628aad210b1aec1465055aa1e3d7c112942314663ed61d885212a7e02d45704f99aa12181a7cac027275a0e942de833d0d4e473c40887590d420674298948106aa181c07e9509028a0bb43c8832b04c6097ca0081630376508c7c284d111c212346f491bf2a36037477e4f85867a48141bd8864884713c427d84229e4f053c0aa825e9e074d0c71892989d3f13b4a5a4de9802600240514d87a8164b524ccc18727b1225e2e585748ddb0bfca2f435582aa0d5236fd0d328464ea21bed20506fd0d56168823b1bd10676298819d06aa01542638f9486ab26641be819d05e61a5c07286730cee1a7c34d852f004e14c490486df0dfa235484b841f2aa60cfc1aa87550e9e1bb49c3920e86ab04dc1aa46df85e61a5c072833d112e1b7c31f499986fa1a7c34d8697033a14bc01389991b0e107c1d7833f091a18fa6c3c2f301ca0cf4207839f200e315c0b7920f04761b941314999899e0df434d819d0a62009c34f86970a5e225c37e83af245e315a44bc2f30d2e03943398677067a18fc99c8f948c7f0bcc072889704c605bc31f437d804e26641be4d799d3a0e1474f4d739f0a0e1c7c64a699f660e1c7da48f9a27a4642376c6ed11f10d661ac836291f305bc2d047718aea0754781437d804e06742988a690a5e4c941be842708420f043528f9505e6015426880ad176a47ca1bec1370a5e4c94090872f0f360154327837d09a21ab4a7f877111f1315e179951e86fb193c17986a70b7a108c07284e7077e0df2534c0270a5e4c940ce853108a24f9c21184e709f60efc1e0813705e614bc090879b0c9e0df4a6b80a528650676298819d14d2131c34b905494d329a4263819c979f13d42738bae94d304dc5344bcd9d2a3a3c1c28e9094d3009c297932514d20674298879b18f61bd428a86a5084613d45d7d53109212e6e2ac837e94d306740138531098604dc228852f0f3631ec37a85150d2e108c21084f5073e12420cec0270a6206744cc81370f361dbc47c4a6385ea1df20cec027133206724dad26b11d126ce6b98538934b0bf4a56499d8a3e4b024ccc75511f34f3c8e5463f8476483a0cec1370c7e067435381c52a121a7c228852f0242009c298879b0e5e37e447c842709a2139c1df837d0b924c9a47cd1b320ad18fe09b819d0d4e1a7c228844d004e14c43cd82f509a246cc0568df917da0b2416582f926f6097c9c1814f001204a40ca83790b9a1c144d4448b8a3e0c0417190ac833b009c298848b2a1218fc34d86770ce6071409b852f02421e6c397837d11aa017c0ce463f891654242978121004e14c421184210d5a139c27d83bf0b7a3e541bec2f506f9122e09b848b0ce619dc33d869b0a5e009c298879b06aa145c46a80a921a60374aad43558a621e6c17a872f024240a43be86f30dc6500c86f81531ebe315c1aa448b8a5e009c21184210d5a139c09b85bd0a621e6c17a877d0de6483220bc2f50ce619dc1dc8517285a54e46c394d706cd0df6a01877c8263147c18090ac80ff52ec29d4027804e1a5c33d86770ce601fc179813106fa105c44b816f232a08ec131437d826e14c40138697026231ec263879a8263009c34d807f02621e4490490251ebe543c0578137271504c609887892a1e009c34d807f241240947af869705e603943338531028a032c06884cf06fa1b7c9d78a6286fb23e44cf8439010a2672098c531004e1a5c33b8673083601fc17980e50e5e1e6c34d9209204a3d7c20c869f028a04840989403284650b49d783d52ad2299caa792c91f2e26d2072c14f1f3101fe07280270ce619dc33d869f0d2e131c63d807f082614c43cd82ed065604dc20b84c506fa4dac803835b0915105e37b86e523290d564d989a52a862662072c53101ca1e540a280e50f121e54013841b08261a7c34b84cf06aa4da489143559e4e5322072c02700fe19cc33b84190cf61a7c34d869701ca0bb43c8832b06aa496420b936b07ea4d848ca859f2aa1105e92c800b00fe02bc1ea9567082e041490c848ba6c2465220bd0251ebe299caa343d5875e48bcaa8836886ab04dc072411f875e0cec1aa857481cb14c40a285310f360bd4397802700fe1a7c34d81210262315c9b091e72072047c0e280af048a2fb4ab684b9082d021618090a0804f0214072844d0d4a55bc01343b197524cdc5cd4027810a039435392090d4a1134214802700aa0bcc1d8944b00b63d7c263848b0a621e6c179944b015e0caca73853b111e40246bc881717521c345cd40e581ca131c01340e5804e021402a82f30a621e6c07281d123e20c4411183d5077219448f5900703fa16fc1a9935c87ab009c1d88531010a01543cd80e50622074411182f3015e546cab786a10c7e482453481fb04be021c8778237007e23141d783d5265e4cc2534c61b0062074411180cd01a612c42628ffd090a48d42b395048ecb0cf424240e5810a14c401380550f36039435092090ca20ec4057832b098a1d947af8a5f80b63b323b2ca672ac10396042802700aa0bcc1d8944b00ba2fec3b283b9200e1f341a9808700b614c43cd80af0656539c9568baf14be10e429d888f112a40243eb80e500ce556252fd06514d25314450cbe1266e))) (q (ReplayFast.packedGroup 6 0x131c26784bb1ffa147c242841d09da543c5ec8237270a3c0c29b8891201a1f9c16f876b12e51f9e16e82f90fce24525ecc51f063641842b394e305be2fea5e5cbd91c6a2f2a5fdc53729aa2244806876b15b92fde210920525e52f9622b809f23d619441fa81ff0bf2423c9114a5b81061d64013845701061e543c488a10d5a296c28f84bb099e131c3a780c7018a02bc30d91232a1e43845fd914b1ebe0a3c5fb4a5b804e115c3568a5b0105228604188a117ca308e2fd92089817282c4f993df13092fde29b94d5184622445d582e527652f960418789004e2284a8d82f30f2a115c3aa8759275e1ab452d80c5018e030c05f8b95815e098c1648237278e3b34a6a8f5f12ed22860418789004e115c45085fb23c24b44356816918c22e5402f8bcf899e55aa5cac4570d5a4864331856d287210847fd80c3017e13b4a7448a19142020c3c48c610d421e540138457026a296c05780c7018606647af951b0e9e0a3ca6a8ac294b703dc6b091229143020c013845729dd137628f8537111e226c80287b909ba530c52d88a1172a0c24a2f8c35285e30c226ec89b0f720c9c26e4a5b89ba36d41538b4893333a4c0d18f5c8def401496d421b8b76542a041c53113321e6c17a872f004e115c52d86f7010608dca20825f04c6053c917876f0dc61ab410d852b263a12e4aab910524f202fc0778023000650048d1421b89a245c4a4585fd074a0a3c90993ad00b6086c0cc46f787721934a9c85170f9a1ab437b84238b2255ca041ca5b004e04d429889990f360bd4397845717da108c29584b92aae44145e7831b01061ab430d87730ede191c018945304c608ec93c80af2af25552041c4b92aa614ac8829557263a520404180bf01de000c81991a32a56008a041c4b9084203dc041920520ae181c1e0950c979f115c2959105018e089497c818925a610840a883bf1f0a4ce4134442397da14c43cd802708ae134428f872b0a6e108c5e782f50d5a1dbca29826304ca08ec917948b075e0cf499d4bcf8bfa0e949d680af29aa530ca94442388ae031c11292f9031210848e78151252a0cf43b7842294b7009c09a853113321e6c22b8c7b20b61bd426285150d4219340aa82c905a208dc11d8bcf175e4c541a084ed239e4cec20e80af0b963d7c0e29511138b14145754999827a009a37bc3b90d5a0eac1d28bfb07e117c64a789730d9e25b21d8c89b0f720d56a7d935e833b0e7c268408388424f9c1bc84d0806b007c86f4027806a19dc33d869f0d361a5c333819d004e14c41aa85f1010614ac25d84b10dfa1e6ca87837b14b641847af81c507621b7e29089c50a6d020e0ce8531010605122f8c3b90ce619dc17a8c7b2a72145c20b833b06ae0fdc5ff801d01ca028a041c035033a1bdc04186de823f12341314083806a1bdc3ca879105da0d5433b867b0d36067419580832412065c7af95251331020e01a86730cee19ec34f869b0d2e0674013853126d617c4a87945709a2020c131823b023e415c7af81c513330ec44508865816a5312041d50f10ca48640e286f920ae4d8446a808290cb065c7af939c8be30ee433d8513200e020c99e848d06b64d84a29920e86ab067429885f1033a14c40a280350cf61a7c34d819d004e1e444cc84b10972296c432835494b712c41768237061e4212432c2ed0656219411b908490cb546c333886524124a5c7af83b114ce14ec4e2d473111d26663c880350cf61a7c34d819d004e1bdc4cc89c48def0bb418786f6938b546c77e4999aa360bb43338be50656223c80286f710ca482494b8f5f25ea0ec2432c0a901b91bde11b828d2372098a36fca4514764f7c51844dd96762d4c9ef8acc88474e1c99d4355952e3bf201ac19d0a6217c401a425d8a56109a03dcffd084100d601a8f950a6206740e38169038a48649049439004e05141768791065609741aa84210d5a0cf42e5805f221a108c8e884dd10220e7c1dc934307e601ec9b044dd8d5a482489c92ab09b90d5622886a509a214acaab89c513320d54993921320ad0d5635d85c906a9097625884c51ffa10849c88e9f085211343528baf0a761b9412e888f1122402480286df031a4f4a36fd51b0dbe361c77e900d2a36557c52d830d18a62fda36fd00d2a36557c48f4035833a3e5401386df0852113422886a50a76223c4489009200a3ed417687910656546c43284b10dee43e4ab180351ebe508c9d483b10a422284602c0b52769228660593df180900d662b907702de546c0be8ffd27223a7c24886e5006a172490981950026029410081c91dfa546c67788a115b60ec403385d91d2933be29d888f10362fdc05a830904192fde591933716251bde8068bf71ffa4e4474f8baf0dee1b9401a85c92426546c806955f14b6148457e924f161900d639392130336065ca05803497ef546c7af94232abe2e52432cfb506561e4417686df0d4a114422684290a6206747ca802709a2515c28c852b2aae27146778bf72ac6315c0b79055084e01844325055889a53fc1bc875f0ee133be29590551d3e12a435d85c9046e33ba82ac37921192fdea8d853b1122403444790051ebe0894a1193a90762545caaf80b517ed3ed6298819d02891b7e298819d1f2a009c21086ad028a0bb43c8832b20aa108c2588ffd1ebe0894a1195250dbe54947da44238846186c01890330842) (q (ReplayFast.packedGroup 6 0x41f61dc907ca0d70b4c16682888b1300e42c450558602148c98693a69ff7147c4da92c09f6b0afc1608ffd05113e562908539213a428a68ccd19155610ac5584d19887210cc68c4f858a3e26ca554c437087a2aa2781cf471fe209447dc4efd85e21dda6f2c5d5053e1d126b9c2e51bea26a4448889b201a1ee462e87370645231e4638c5c98a708ec33f8de497bb0b94315929f28bd2a5e3758a628d1f1a3c452c7b51129105654b8bdd0a06290c20a8c53147a0c044528a4b0dd235ca6e8c64d19dd22966298a3d0a06290c5ee875d152e14c43998dd10c9a19643cf8a3510f622941718a39054622742bf8a449ba3314c51e850314862f7463d8a3905c2105461a4d73a05a3b3451a4c538a06290c2588c529aa70bc43c893ee98a72f742818a431b0e292c522870b18a62a5c269844d1492354c81390a31e05354e20a899a98a7140c5218bdd152e14046298a35205a196424691be98a7140c5218a9717ba3bf451e8dd1082a134c7c2861b0062314c3ae861b0c9a2924018857f148a07741788a4b236a1c2c51b8d731466354c2ea86f51fd64aac3954d739496291438584c5149628fc2e98feb268a1caa629cdd114962a5c5ee8f850c9a140c521875d0afe29146b98483069a45741f585b90a5e314a6b9ca451ba2292c54b8bdd03ba3e1432685031486140477e8a3d05e21bc48a88de91ae6180447085b92342314e210870b18a53e165ee8efd147a0bc42818a43152e14048df848d0ef93bf654b8f851ba2292c20a850314862f7477e8a35205a1bd451c82e1054636441904f8585fa0bfc781ca371bf228c277ec4151d9b3644a2f4dd197ba2a5c2818a430dd240b451a8d87147a0b8c20a8301064a3646a5788489b0f1e34a474d738a0613145214d53947228d45198d03a94e31860ac8f4698af179c3564c358a76135c835499ba13a14ea20ac99b082a10a42818a4311de23cc5ee8a970a02131451f8437149219348df835b18c228c462b8c350a5629143858a4b19df1e243c34c35877230d420e4c618a5e30d48d04c5791de23cc6ab90a3015e23ac21087b9241e1b84a16902d05e2469a4cdc50314862f7454b899b0c9a292421b84c5147d314e0578d571461266e20a84290a06290c5ee8a970a020ee48df8353147e10dc5248677083a10848d0852b015e54ec5188a450fea355c3c4870b149510562148bdd152e10544cd85bd06ee28fc21b8a490c9a1ab24cdc4150852140c52188ef11e62f7454b8501098a28fc21b8a490c9a1f348df835b133640b4370877093370ee4a9d8de906f9105654b83b90852140c5218bdd11de23cc28085c3082a30d45248437147e0d4c85a91bf0ca619042ba90b308d2266a61ac3b90eba193433991bf21660d6ca16920f05820b1436090ea9863292c51e8bfb85c20a8c44e4bf78c820eea378c6530de21df25f2c30d25112f661708e7286fb0df42104bcb861626a25cecd7307260e347c04b95832e06542ac923894b705cc0ba80090ab2066a4cdc491073e45aa24ec52509390fa635283e892eb0bdca4a47478e8e4402450c5072701226616b80310c360b1410047e7861a364235ad4751131192617390ba8c7f149c99444dd8e1e374220dc5070d69105e1838c86825f048c09743d58a3e427c29b43b1a66e2d2a0b8c2eb0ed105a628389728157171c8be4083911e40143bf4035810619cc33b869b0d2e009c22b8531006a030c05f8413083605c4a1c81c52412071c8f38169046e04f405587550e9e0d5611b8263057e0a32055c79b0e5e0d543f380aa86ab0bd4001940304c505c601a8083204a009c06280af0d363d7c0b887890a3e54943244171806a020c812841b004e02fc06180c50ce619dc33d869b0d2e14c41aa813d0f3631ec0b8809f1b0905c67af85310e5e05c43cd4355810600d4812869b1ebe106c2098027017e030c06286730cee19ec34b84570a6204f43cd872f05ea31ec0b895390a2e50b420b833b29ae12e499c93f912e905c607782f5015e000c5f6899b280609945ca8263002205c49b84035810619cc34d8697004e115c07b813d026a0f543c487550e9e131c26784bb224651b4a87922306aa478490492191ffa235484b91bf270e00d40554355804e115c28f8537111e401407b946d0cee19ec34d86970cce137431f8355237e2354869828f25ea0ec45e544dd803206647af891886ab02ac009819906a90f56041802708ae04f407b86730cee19ec34d86970a621e6c1ea9439038a48240e3816909ba02ac1dc87e7aa72145c19d8bfe89bb0bd4009801f20c24ce495543d58a62009c0418457027a1e6c17a80f70ce619dc34b83d5077254e4a16809f067648f40aa933887ab020c01384570d3619ec33b86730a6204f43cd84dd1ebe1a5c63d82f5026a03dc3338bed07aa14ac45080e50fce0cfc89548a1a47a08b436f8b9c89bb0bd40a89297033208dc00c8d5287ab009c04184570d2e14c409e879b18f62fb417a813501ee19cc33b867b0d36134426e80e501360f5419e87e7a67218fa26ed23d046e137231ed2d715fd0d5628f828f0a6e223c448889b2012401480687b90c7a0d545e5463d8c7a53ec381463d96763b6468140838106009c22b88a107722f9452d85fb28724784356863d17ee02bc06280c7018602fc97684570bf61ab430d803125a205a41dc87890f2a) (ReplayFast.packedGroup 6 0x1d7c3ae888d1c2a38146ca874b006e1be423a8351109e431444b8dcd1b52124c02b8180912f372c0d58d54911b06cc0d48d4b0b3a1d7c3ae8d6b0e961be42588dcc90ab047c70988550366359a42ac5db0bba1a0c39983cd1ccd1eb63d6815f00e62154706870506d613c416782d509ee36b4254828d092e09d4614485582be2faa3d6cde30f5a057c5f5811f1a9e16cc34188f9222d1eb60af87ad1bdd214e0af8dee900f1d541e647ad8f5a1c143dfcd4722791eb60af836b11911d4616a8262879b1d741e6415f875a057a2f0d0c523210fa648686291205057e0af80730b26178408f82d9059e0fa484c8223289a30fc3358c0687d31a9c701415f80e6164c2f08df6823f0e041f4811f20ee057c3a883f911191d463a8838b070e38823a8cd5f070635620afc381023e41dc0af83e91aba38741c88e330d1339041fcc54907f117862dc9240823f0fa40af8381023e488c2aa854b1b560fe63ae83f88aab01cc27d84e907e635841f843f98eb21a9c3cc411f87d20e0403982c705aa178430483f9267e047c1f480730702178430483f91ac2057c27d84e907e21a9c6d543f980e613ec274855521ca0fcc35183f88bc30fa403984e909ee178469e912e8bc30b1c16a86ee8aab0b64163865104010fa62aa815f070201cc16382d507d2448a2aac15f070201cc2da8d3d244615542dac5b51aba0e146ac459fa1a2357c1c68e328aa738941c18e4482bf057c1c085528aab0b1c16a811e8aa701cc16382d51bc60fa66468d3c8557178471383e91c5d057e0af83931a9d057e0f1815f1ac5078e0a785930425057e1c8802d1c8a0e040a4ce0d00e61d7c167875d05aa36b40248e431ba60a240d38271029239648738807052201a44fa815f0e661cdc3858e551852167425886f882bf069c3ae8073185e30b415584c7048a309c90086d71ca905263af875080e70b6416782d500e606ec0af83810d12172c7fe912b03c6154c6b18391029239122a9c3811ffa0b6416782d507260e3c0a48d5e83c70e047fe82d9059e0b546ac8e25072a38840a4d05d094a05220afc1e31bce154c0af8d4f00e606ec0cf814f0aa216642ce8def0aaa167a36dc04910c5167e6ef8dfb1b4a1cec0248cf10bbd15566f98deb0d0a10146fb45539bc6078c039814f0b3d057e0f18073029e057c2ce855282bf353c03981bb033e053c0af85550d12172c2a8912b0aee37bc34585db1152413c31b8de28d13078c6f34637805a470a2cfc59f0aa515562aa85991be515560f18073029e154e6f385518ec21d7c19e889682bf353c0f1807303761d843af814f0b4644ac0af85511c6e394419e85990ae9154603981bb03c6353c2d1912b029e057c2d381e30ec213ec16d84f109d2053c6f38dff1be60cf42cc90cc82bf057c3458dee82bf13ec21484e90c360fc42d1819f0ec21d7c6f183c90aa248642ba833d02bd154627d842909d2186c1f885510aa600b41e4834f10a6215482788af118222a431b8def0b4e177c39985551c76398c2528dcc8aab1b3c36885550aa21b6c6678cc90e661c242568dcd1cb21cec70a41e39a9e01cc0dd81e31bdd01be826806e83c701cc0cf87610ebe16a41c687ad0676167c89590df0b92377c6d091b703c61ce46c68e6283c7450c2ef86830d121d843ae8df303c637aa344c6891bed1eb63d68de31bf615f4016804d033e1d7c3ae859d10c622f43df8733209e1be423a8db28f5b0e342d4804d033e35943d68e049acb067c1c685a9009a44fc6b24dcd8ebe37326b2c57b0b52444488b91b70e661a0c6b24dcd8b921c9a6d9c57d0726456a65fc74f1cb532ee65d8cdb197e0a6467f4dab911a3902109c7610ebe0cf41094da1871a01348c34d8d8b3e1d7c3ae848d0df21d547354d65941638626a3c75d0e660f32678c8ab0522218a646c11f244527d601e8d7b01b6101c6c648b5891a1be2025c04b116927ce2028d648ea3171c3a84863872644ca0c1c04b067a1d843af814f225615d42bb859d10c627cc3a88db31cc61cec0c149f38ebe27ca431c75f10c627ce3a88e5890c71d7c1c98e2b0ea3129439845b5871a0e4c70e407385aa0b3c144819f09e213dc0e287510b6a168c2f585e70b7216f42548073141639aa039ce77059e0b541448ddf1bce0b64167822300e636846ea8275092e27cc3358cf080e701cc403886321c236924f9cc910e163232446ce2f070e35b22dac14f05aa0b3c14481c50b261d443b0875f09e213dc8958575067a12a444687570eb217fc4f98dcd1bb239044fa83871b56381471484970b6927d66aa8d4704e6125c4fa488d838a13c427b833d09520b541678289111a27cc6e68dd71bb335ac71e83871c55375e4fc827304fa36a26e6cd4b1b9e0e1c6e6488d867a0b541678289033e0e042fe888d1416376427884f7067a12a4735827313f327d438589f894171d742a68798911b372c6d48e07111a38524f9c4f109ee0cf425482d5059e0a244f98a0b0e2e38546eb82711b651d463af85bb0ea21ca289ece190e7239aa89cc5c31bed44ae3b0875f029e0cec2cf8574a24738dc71283871ac517862be857b1c51111e1e485830bc2111a2a1c543210d44063ca87daa1d710c4314841aa1c3015c24b83729ae70c042838d72a177140c6fa50b58cd6428284fc2ff0a4242b2846c2eb0c56106a842c29d2905)))) (q (q (ReplayFast.packedGroup 6 0x14a488245518aa20cf419f834106a2153429f8545070638fc72084fe8aa30cec2a6853f0a8a38bc71690288a8f0e4c7594541846e130e17992b68797052c0a6880e86a70bb488043518a96153429f85451c9a393c81440c5867a0cfc29780c5083d0aae2a085472051078e47a8433130d060e3088613044d06062ac85630cbd05265ce8bcc823f1bd4955407385d618ac283876a80df01bc5d385d3175101be2eb85d917e5012e01c8350806f011c5354033886634d2000c037099e000401b803300e634f427d82db058e13c4274875d00960d4c74c404b8002489401bc2c70002488c24680730ea234f2019c001097212c491140018096078c6f7814f009600dc2a8859d0066078c6a78001023e1a2c6f18637209e22a46fd8beb0bbe1cec6ef40379bc60004019811f1a9e012c0f18def0d1618dc82788a9006d00ce6f98033000201cc6b08de3079635d2019cde30096078c6f78d4f005a012c00084290aaa047c2be882f10b2413c3e388a9029201bc0c080330d0653ca037c14900de353a0a4c04b03c6353c0a78def1be606ac2cc85511b8d00ce19e87610ebe053c2cc91390ae9000600080330292358c0f18d5c829300cc6f58001029238dc0008688829300cc0f18e251bd6078c01683a3029100ce1558deb006600044f98d5c806700cc025c0011bcd00ce1558deb006615e420283a30b9e047c03982cf05aa38440d9804b1c860a246d88dd5184a09d40c1404b8b96171c6ea804b1cc10aae6f580330af2173c08f86850b4a378c6a78beb0bb622ac14886db1b4900de2d58dc6806700046f381e31bde101403982d9059e00cc01b85e8806700cc6f1406f8db636ba019c0330afa0cf408f876109f60b6c27884e9029e37dc6f985a50b32177488b90cd0d061efa019c11f00e622a48278df31ac235d40198749078606043528e02806f417486940018986378c000855506d601cc3b084fb0ebe13c40a7806f006e164c2dc85750022459c155861d0d02107c81280d51be60b3c1e493e9130d187634d8e0285571d843ae86950cb500de6f7806f00020dac27d84f1083e01cc8128dc7055600da2f4cdc7055706ac6a741818ec21d748d8415f8616141c4d4406f86d6000424240379bc600042aa8335023e01cc3b0875f0eba053c6c9803700de160c155859302be0f2461b8c4d134626841a78575109e168c2f485b90b7617946258c490d0e187473087070f45057e155859300de160c6c980370002155408f8073029e057c0c0847506a221643e3916f1abd06063af875d0eae1be20afc7610ebe13a43ae84f7092239240af8479030231444d386290aea179462742ab80de364c01b80010aaa047c03984e90eba13dc155859d09221c4c2d4874b1c9211e46288c450c5244723a5d1c3208a1d2a389ce451caa0f2423c8c44855701bc2c18d93006e00042aa8335023e01cc3b0875f0eba053c15587ad1c8a0f2462689a313420d3c624861d0aea213c34385a3202a394c3d190df0b82374c72c871322ad1eb6155806f0002155403984c307921a2c62444c3800237aa155c06f0b06186c6c980370002047c3af875d0d060aac2d485db223a22a423a8479209e1acc8e18e490eaa1be2155c06f000215541b5811f00e639141e483af186d01be6c980010aaa047c3b0875f0eba0aac72385990cb61a0c0378e450b52447423a84791c921be43aa8e4e8557364c0008555023e01cc26187ad10a6215415584791872269c6f980730ec21d7c3ae814f1ac216646bd85750bca196a42ac07307962baa429c0010aaa130c3d68d9300e6214c1e58c4508f237ea429cd930002130c3d685cf06d6047c03982ab08f20ebc61c47ad8ebe1d742ce86f90e661d543ab8e5b230a397c0398d611b05130e6c980010aaa0dac08f80730ec213ec3af84f109d213dc0a784910b3a1eb4446885510a630dc2618c4a90a713c427d836b083a053c278875f09f61d84039811f06d616744468855083e409442984c3097e225a429c073059e0b544298c550e0a1c5c1458c2c912f267c61e920f2259223625684ab133e30dc61e8575086230fc33b841c90ab16741b580730ec213ec3af84f1059e0b5442987050e1626ac3868c290516437c20e48539bfe45c46f747ad88ea1d843ae85a9223a1a0c32d8df28e9716a43459116855701cc72e8d611af9060662689a3188a15d436785e91895057e3ae8c3918861b3c62087591c9d01be3508e4e800301bc000811f0556057c6b68e190b5246dc45390c5030238ba0afc2ab02be50fa155c00100de1eb40af811f0a921d2c399874f1c560aac8658d6a8e9715ec3ae87990d062fac2d485db114e43146f181811a9d0aae70a81b31ad501be3d6815f1cb232fc3d6815f1cb238943af82ab0ab21c9c2498dad1ac6015c08f802d17d601ba155c7ad02be39640008e0d1c4a1b2403987610ebe0b1c27482d509ee053c13184911b3205e412984790022306c2ba8d630b92069c6e9400190a600042be85790555000642a88a9114e22ac82790c5052200047148d67030316a48c84001a18a1eb408f81810002365c6ac804d231900062ce811f0ebe1d743a586f908ea0d44000918e8e971d543a58e6a90ab16a408f875f0eba21542ce81810bb617743418733079a1be423a8e2f1b3e00dc1a888590f8e35b40268862830316742d487ad023e) (q (ReplayFast.packedGroup 6 0xe241ca8ea686a303142a5855484cf31544fc87171445051e4cc8f468287099c3d640c58286051c1a880c512be116c2bc865106760cfc28783f31966186c2a888f90cce24ec4b9891529f60c04293878511c640343b5850b097a253a0a1c0c512be0d44287814708b615e4328833b067e0fcc0a18cb28aa3031409d895e86a315441a84553a5ea1e14291898a8aa3031409f895e86a303144af83510aa6154426589008aa703144af8947085e132c4a04351818a0d444af40c58cce154c06289a7010a24ec06285530cce30da183c30b060e274a062c5f10c3a03142a986670c6e261c18689a707a918de0a386370cf6199c282842b17720f5231bc553028e199c33d8701130e18dc4be47018aa6199c18683d50d1714142818a108c3b199c30e81470aa6240c33d88fd0c6f0c2c28283d48c3b10cc2a989468be317c42a98147134e10a433380850d1517c62f88553028e1a7c4d384290cce187485083071265187617691348be3199c2a98429186e18dc2a989a70852199c2f8861d0a3e428429c830d111e260c80288750efe27fc382852d185d17c650a85f1140518de0a3869d0d3e10a4333861d0c6d1a3e09b89148c6f131c25d853b111e401431b893b25361d4231bc55f0ae21c043ad87050a3e1dfa30ec4290aa6199c4d380848be3141404245df860e42822d2c1591dad154e0a3855311f21a7c48645538bbe051c28f85530cce0cfc19d89730a0e428429c82ad06020c1c448893b126640343b4876b0c36401c4a785f10f2a16922efc44d028d0fa675883e91d75154e19f833b0852154c1f88501028e199c33d85ab1249154e214814711f2186c32881470cce25cc48f851f0a0e0bac33d876b124a2344185929289c303bc0014409881213847fb87371f75138639a873b1f7d10267de8ff90e723fd21f4c3851d910aae2ef8a2f13a218b450b421f85fa0c920a3c9650556159c2b68681081231142af833d067e051c294850f0af2107c30d821f043a00c4814875d0cba4fa448a4147828e159c2b686810812311433383e912bd1326347853a87d310f429d888f200a4bd448a41478556159c2b6868108123114333833d067e051c1f480c7083e14a44af84c713ea27ea1f4c6670ada159c34084090556051c62288f50a4e13344af863711d221cc26784c713e642a44824147988a159c2af833d06760fa447a890b25ea149c47288e9110221cc264895f0a52143c25a84c10996241c482860112021c2c23181470ba612642a99028899314ec29b89f30a06131448243e9988a0cf419f80c7083e14a44af8915061a4bd41ea88e913ea21cc2628a690a750aae2b3856d0d02102419e833f09c226ac294841f018e132426584cd0c3a32fc1f48a13121210bc4178a0b05550fa62b6855f0cb6275c481890b07d210b42e98fe6997f28345038901086a0d424ebc9d7085e10ec50944c98ace157c2648381099a1802264ccbf0992250265fc55f0ace132c3004c558e1a27e2628c00103f9312e18890f6935713844af89ab0ace15b43408409188a199c4fdc6df122920be19e833b1fa23f7c1c28fec89c3159c2b686810812199c62a851b0a5213844af8c4518951f1e991932089c320bc1c0856d0ace3154294895f08121a042af84e10f1a180409e87c713ad20be2b6856718aa14a44af851b0d0210246228667105e04f4628482f92be32fc3cf895f134e133c41789fa997f138465f4c4b934e312a65fcc4b0a0a140c5038a11898a2842625c537111e40141ea92f51895323617a92cc98ab1d742b3856d0d0210246228667067a0cfc20f80c70c3a40a4288895f18a31f1c4af8c37028910262a5840912be10a4333833d067e14ec44790050a3e18fc3c282f9280e245261bc137186d313e2da9122989b0cf419f863f1309312e180898293f702144fd4c4988922502622c33d067e14bc06a841e986f269c850830d12291f1e3e389090866284a309c613121130be19e834109511f1e21887c698530b9490d4c2785ca42da60dc29505c24c2476c4bcd85da0cba5cec91f211a25ca554c50714d70b943814a69886e25024fac503129d27ce4f98909087228324f9c43d086e24024f4cd1908622aa24ebc33d0676275c75e838513bf0e3475449d7867a0cec7e085471fb121c64388894938f135c191490d921a1fd46c549ab8a0e141450b49a78a0a251a4d1c9011386281c4c28e7d13b5268617b864f0eed267e17b926c921b117447cc5170d11216642c8a691d4523262af85710df61bfc460c515117b1e4432792fc915f193c8f648ab8f2221ea454d01b2691229e17692aa912f1bac26d488d8cce02bc382932690b335e41c683931f5d215619d83410dea145424848538f3e0012427c2e5254d1f6617487d9226d20be503843114191f1e21e89028b570c2c1ea44bd8aa212f44a0426784ce40a419d8e2d068236742488479129d099e16a82c70002099c0008dc3067638bc1a08d9f092216aa3dfc30113511eb619f83411cca399c27f4751926638d44ab474b9122403489b474985420c9a389c4330a711a2e33d90a10616275a344c33f067633a231bd2f511e9187600c801121da000a309c98f016a277a2efc5df142618d44e745df8c5218ac4e345dd8622433a2edc311207916ae23c825713d11696187832f25360bb44b99137125915e6287933c8aab) (ReplayFast.packedGroup 6 0xd44133801102891d4621080af296d1cde4479009025a02bc30e426784ce1cdc260895e8e6f099c09086350e6e25b46b989730eba1454814852d12ae2fec42a892c8e6f131c133c6350272099c180895f13ea37d44d4888f11361c1480287b90ea20c5c909946f1259099e09c895f13ea18d419e83410a5a12a43828267111e40144ce45558c6a0c042aa47018e164b0231ac0111275184e21e8d908be31e249f7456d8602159e28f840b8a0e309a133c0c5067a0cfc29b853b0a3610a420e425d887a14ea0b4c2ff184d01ae2b6855f152e32343c4865e802304f400888f2803f1e343fa4011826e007c035835112be004412e831103a21c043c6816912ca10f42f8425d924a007c2054011802225b2049c30f2425008628f902680231ccc03580c500421c1404987f700221e0413380198a5630ba008c351018a01ac2ed83110e66007c177832f0f321d7448c85670032007c2af87330c0600442ea8ded23ee029a049c021003e0d444af80c50ada159c2af833d067e15c409b91950c6a024c385825d13b9024e1a8895f003e159c2b685710abe465404986130d1f10f4247c30b2169024e1a8895f003e159c04994c5131d024e21e8f091e0a1cdc39c8f0f1e160eb49a940218e6615b42b3855f0ae204dc0109195124a245405a88071e2100863478733003e01ac1778351018a0c4487c81d101261e0487b848f0f321d740108dfd05b9008601080110ae2090c81588cf0cb243ba247c7330ace15c43944093818a01ac87c80af03a20c4409b8733003e0bbc19788b90ace00640cd801f0abe180c09b806b05de0d444af80c5067a0cfc2b8833b0e4e1e64417852b0eba107425c8287085214ec049888f091e313245cc5670abe1ccc301882f1172355c4c748b98baa3e82417cd5712ed1fde00f89648d1f04dc34785670ada15c42af80c500d6176c8ca8733067a0cfc3fb4807818a159c19e833f0ae21fde12e87268f5b3c4ca468faa8d1f01ac062856d0ace157c2b881370bb646543d6868f1e211eb6062806b0bb62492347cf6304163ea200fc7ad027a007c347835112be04dc48a88f310ca24923d6c7ad003e1a3c1a8895f00d6031419e833f062243e40e880af026e25b448a85f11aae10a4385841d0a56255a30ec0c5067a18723d6c56d0ace157c2b8813d0f2a04dc38088f3124a4654a048914803f01ac17780c50abe004400f8ca10c9e354c3c889a10fee232409e87ac8fef0bbc09e8bb50ec91eb62fd817921e11d968f9832e8e03312c035468f86a205a44af46858a3e1c4a331c9b525b5187622b8420870b1e3463343078a5612a20edc70b1f2906c6283817082874ba40d181b11ed9029e7a48e95035a3dd2035c0a70852050c1a8895f067e0cec09e81db026e32cc18383850a02141c4d3896d122a24644b98d532092259430d85d500d61a4c1869029117214ac802928912ad0e1609e88f30d1e029c214835112be148429c888f2012076c63b89250622402440b80af018a159c00c8219044a0b44922819a860f076c1c289651232029c09e8137060e0e1465980110abe076c0bb891506a2257c6c389f50852147c29c88950f6a223c804878d11e60cfc19d8817015e133c22f8f152092186c3498441836606bc742438586a20c1c3c682f1026e04f43ed85670ada15c42af9195121a257c062833d0676133c28f89a327221de43ab8148860f11041a880a7085204f409b895f070a1e540ed80c50ace00640cd8da3060e1a12220c351014e10a41c2879503b60c3c89a82c1051a10a41c280c50ada157c22684510cc61104355438592be259428f8b9c83b70e1409e861d03b51a1648a88f3124a25cc05a934e8c3b159c2b685710abe0c4c8ca891511e60cac30e41db803204f46598003070a15b42b3855f0ae204dc8ca81db122a23cc30ed4091249076e00f856d03b6029c214814306a2257c19682dd045a187448a811d0a42249448f897303960bac2838309101e454a31bc11d061a4e5a30ec7910c3a23ca31ac4150c3b2494205c965286224521c2c0a7070a102c30e878d0d4e159c2af87f68c3b0e14053840b0d4e0d443ac87988817006409e83111966000c053842902860d444af80c50fb60b0c09b8227081640a428085f1922a148410c906c870b157c00883850fb60bb430e43858be218d42b6855f0ec6197409e8cb3014e0cf419d896511e6247c3158f9d1dd23e1c7c7808f070a31244a34635814e10a44b9835112be1e3409b89150a7625b49a28521111e0c344999005249917c62af80110be218760bd81c68be30d4409e802712bd155613389a8879b031c11240a7827a031419d80a7067a32cc8f441e38a0e4c6a053c13d0022007c05388f303c6247c772808f128d0aae31691b483c704f419e80c5084202bc19f841d0a5e0d444af81e306a2257c4d3931a828713c427485670aaa0aac1d683f9079a4d4c0a142ab855615543ae856d0abe17c4226865c8be30aac19e833b1be6313c1e1833b1bc60cf46f78de70b06000406285a91b7637dc01c8685240e06c46a742ab8aaa1d742b6855f067a0cec33182ab1be60f342288c4f140e270c31a8a0e879b0b1c16786a7065d0aae2b6875d0abe198c000833d06760aac71c8dbf1c4e397c1fc8807079a39447078e5d0e66094483c45798f5e1daa2aac0c50ec9154616c8c50897b))) (q (ReplayFast.packedGroup 6 0x82c6fb869f2352129434444f18e0a084c07985e91c060004163875d05aa304c60884f1105e098460186d10af113c610980f30bd21d74609870501e2380c278873b0af315242a68c0c8a93141c28f89a90a6e0ab452e44f19c0a0e4c6aa4071859e00042e781bf0bd20b541458dc71bbe01c46ff43f9842603cc2f485cf1c06000416782d50e9e1d5414581bf1b8e377c00082d5058e09841fc82731bfd03c607982130b9e00040e1821301e617a470184f1042603cc2f4875d1886380c00082c7059e0b54283851f0a6e223c4489005201a03c4382828b184a4cdc71a8c4118761d542578261116903c610980f30bd2147c3ae8c430a0e14dc447900501e20b641678bcb0efe1dec60344f18a9a30f2274c5070a3e15e2078c2130b9e03cc00081c3015e17a470182d90ebe0b1c3ae82d504be305c12b87550df616540fe8bfd0ea2021c27484290a9203c461e932f14c913a610985cf01e600040e185e905aa0b1c12f8c1704ae380c3aa875d0ebe1bec2ca82d903fa2ff43a8868b09f613a41f88deb0a9a03bc5338c3c81e7084c2e78001038e03cc70188ed0ec213ec27882cf05aa22e402d8427083e1a7c5dd41e38c6a380c2a48001058e1d7416a8a0b0d161a94130825718422fe460e87510a3e0f8c8578c1881e7380c10988ed0b9e000416c82c7059e0b540f18a0b17d6071c397859f189e1a7c352868b0c6a089c13080f304ae2fe43a883e301511cbe701821303c6173c00081c717d60b64167875d188615343978c3d0a0e147c29b888f043204dc5cf41e39192084c47681e30cce380c2a6800105aa0b1c3aa82610426173c3ae8beb11e6305c6108c1d0b3e4344627851f0a0e14dc34f86352142224460f8bf9201a221a479c75504ad078e10985cf1c061d542a682d9059e089c5f580af1192000416a82c704c21d7406a825718422e640f18c1c9193232410948ed85aa0b3c72188c98b9e00040e348b9a3b20a340ca402b805645a245acc17226e30e242ac62b1be520be12f9108834b20bc0d28dbc905f00040d781a91b6d121600082d5058e09841fcc257182906960d781a51b95084e6f78e030ec21d7c3ae82130fee0fe43ac8a0b100e00046ef8dbb04ae353c6f581ad0909201e00895092421121660b83910716378c8b08de68427004400087610ebe0b1c16a82612a8a1d4c40382130aea16fc24281bd0c1112162f38484900f15a47cc47f78ea62e9212bc00104ae36f46e082531b1d095e6cd825104ae36523a8c0011b7635d40f28df28e6f431c190468b8ebe1d742cd88b48d13167c6f7463580020b6416381fb22d61542242c6090d361a9c242457d8ab21c9a2b8d08b201631da2afc43d21591556008820103fa01e4831435180220c540e8823720464ec40928899135a008ca7393d486830de4993433f85a20b0c12f433d82b207aa04bc011012e549a198c0110b32046a183c011073a000a133cb090c5a2e22062c2af0645006617f81ee8023004406287050031031606280110c6a0c041a8895f04ce0cf41a084b11312140c4d48705060d01ae1708c3480230044035835112be099c31a83311322262c5fd8d7312fe264c42a84d086630cc4062cd57015e0d444af86350a3e4b044748873018a0cf429d842908410cee15394ba8663255c035870b12d9004619e80c50022114421080af067e511431a830106a2257c26289f5135252dc3444169854e0c9a008c3310fde23a4008816906a2257c281806b0a3e18d4062833f089251142628a190e02286a198c011066205a4062833d102e02bc224842086630d444af850304ce13144c4416986a21a2c4af40118c6a0d444af851f02d210a429c888f200a267444d87b911224034042801100d61e7c062855f067a0cfc2b884c509720eb42aa8689296e02bc1988a191446288442d86ed0cd6109c9c88a251396277427884f305ee0c540e891930ef10cc631a835112be52dc18081ef009e04744ce85ad002201ac3cf851f067a0cc419d87010e22042424b849511da28b47e48fe51d7621e4334857d005a01dc962468980d6099c344416980d618d4180835112be099c25c89a902d252dc344c9910e16262a0b4c0c5067a4e62035c4cf02d2223c035835112be147c2638a090c3b140c29b4169899e1a2431a835112be40240b484bb0602099c28f812d015e01ac605861d120231dc8fa89da8d1318d41a8895f200a267438284bb0602099c28f878500d6133c6058a0d098e19ac50489db0a0647fc4f3855385c242da0b4c06b04ce133c4c2406b84ce24541a8895f0fee01ac31a83010a3e1cdc03584c706a2257c28f85370a761404a9b8a1d08521a22035c7f7098e12ec1a8895f100e05a429d888f00d61d444b286350602099c1a8895f0a76223c8028553105e3bc4499482f8cd624923a8c63506a2257c802899d0e2e255a035c63506a2257c26387f70976201c0b4853b111e40144ce889b0f7201ac38b86ed139505a61a8895f0c6a031419e842913ea1d42035c6350602517c31a835112be14ec4479005133a1c1425d84c70fee201c80483010a3e04b405780c5067a27244e789c10a0610849c88169216a0a3c22789d1137606140358997137e0b8495d48078c6a0c041a8895f04ce03144c4898b131e140c21b90b5135237d44be8717113626043dc831528be031c1eb897a8fef) (q (ReplayFast.packedGroup 6 0x68a279c8412012401438f44ab916219c20d7c2e525661da200bc96f002e13342b6895a802f15bc4978969053a25bc17d801729a2252a00bc96f12d215bc49782e5029e005c09381af210a256c4218507201a539482186c904ca24a200bc01712d225bc48884f312521eb4255895a89e7005c4b4856f125e25bc0a782650d921d1c279895a802f15bc4978969053a15a42b989530e5a1c3c3cb801712211e5e2b7892f12d20a742b485730e5a254c3878fbf063a049c0d7879a89e70a7417d84ab09e51d1e17294e511ba1ee4842456f92de1d1c4b4879712221fdc49487ad12b605440aa9107124615c42b747f782a205540a79423057e097a3d6c50705ca0a8c45490428f2f05440aa8d5a8eab412ca7a474792de05448bb895302a20a3c38290548e3f205ca3f92f48d0f000c49b456f827e23ba2b1c5070a6d13ce4a594d112dd082e1058f5c8837147c3c243138e82232c19341bf80e215fa0d2c2fd216d068e19188cb0e85005e0878f2e8007005c00182bf1e4d05be175862b086e106a00bc003062624440b78003061e24a4497813d023a000c17c822f03461fa463b801711f5068e00182f927d6246a0b7c0030622248a00ec6670f59005e117811d27d61fa463b813d11dd000e00181a5002e15842b9875d0df624a42b18dfa802f069400182c70eba15bc2b0832f0f2a19740b78017287200740d189b682df15bc2b0875d0cba15cc3fb81bf0eba095c0b78df2837f095c4de41a580060b1c79341a390aa26c200bc151029e06946f7400382a6055400b82f10005051e3c286870a7100760a8814f037d005e00b81472a1205440a7801d0d1a265200ed509001e007448b84f3034604f405144f382a2053c0f284f287df0fbc74141a382a2053c76e8e6d03463b5a0a3c15302aa0cb4001c2dd027a000a00bc0312066005c0a345959e9e3d840d18e968ac725bc368896883431d34145414785da051c0d0814f02a204f447d815909e73a0c7a083ef834e3cf20d0c13d11fd051e0a8814f037a04f447b4017806240cc2b78561002e1974a91844d001e007406c80a302a2053ca8481471dae3b7476f81a1122d051ea848151029e245c0a380e11d1a3a0c0d08e86802f0cb47d34003801e005c00e80a3000503960a9815505de039489382dc81eb0bbc0078153029e007407a80e485ab05440a79492852f0a5419341af827224420c1c297054227c20b7c9ef0c5627aa066c79f20a1009e0b281bc8023004444c82d506224ec40e882ed05a626b433a832f04c6097c0b19243073a06bc0a78351195e1d1c27984f90242009a01bc4f309f212a2013cac315ca4f7c2548aee80230b5418881d105da40cc80f80cd002200dc066831103a20bb49b0832f03f209942ca816f01de009c18882ed065e03340fc82650ede07449b0859505aa407c01b853103064ec433a80a107de1be432d8563155a4824262921c87df165418882ed065e1dbc88087530cb648242b18aac830707e4132876f0d2e1d543cc416f844e046c1104037819a0c44176832f006e05bc0fc93fc82df0c4401b80cd05aa408c80f81d12006233c1f7803d205a04f40c14037819a0c4416a901f05da40cc0e880370023400c0b7803d0021060e8778903245100de066831103a20bb49b082d527620cbc0fc82650b2a060c04f80a10c8a19d438f811b0b72417c30c854d006d060e06681f904ca16543cb83110cb6060c07789090282011a484c141148d1e5e066831103a20bb49b082d520660cbc3cb91f10b6a011c87c80ef148d033616a90230622407c0e882ed205607ec0b6890911720334914490b8cb21e62484c2ed03a207ec18882d523fa16649b090330cfe43e402d85da835f017402f8220814f029c48481af288d2426741890783663d0216ac2ed05aa000412f40c9844e51d406441bf837e18644ca4905846e0d443af80010aa2181413049038026002405243a98a560dd41d4490185fe4e8460248fd83b22fda47cc44f235523d621c853a91e7147430e48c7886614ea428c5211809170e172937e8b17147c28187af226d0cc60e883d7044240c419881fa83ef0bd43bc41f38da20a8c463404b83e607dc16e402b8b1600ac428804a84df18442e181e2846b03ec13782350fc2045a476c527061a402480288170f0a02bc3338e1e80230044629477180221dc2464c01117fd22e600893c684db0044136467f802219fa45ac0111b89221e0089278905f0044907477b80224f0a3a8c01123151cbe008939481930044064471f80224dca35ac01123911a2e008938c8d13004490b467580221ad231ac0111c610e76008839c8237004408d4605802218122f4c011258516d600886748b3f004438f457980224cea2bac011268513c60089338890b004495843f9802243a2139c01121bd084e00890b283c700442ba40238022008a079c2ed284903c63cc800480e30b5416780f300e2380c3a7827301e2084c2f485cf000206fc2cf90d103c616d2139c28907f501c6078821300e2353c1ca8dea80e303cc10980f100e209cc6a5838d080e373a139ce0301e6084c078807105aa0b3c14583f904e635541c684071c0d0fe610980f11ad60e342038e3c84e700042e781bf0bd21ce41398c2d0eaa1212038c3f901e203cc10985cf1c06000416c82cf037e0884505807109e2371c2e7875f1b12) (ReplayFast.packedGroup 6 0x24c408f892b1ce625ac374902d28be24724c8c52306720cd438b94651c69263e21e8ecc91b30b8c85b475386720cdc08e88788573147419c833528321d4c44082b911b1262e17082e3125615fc48e47558a0e1d54821446ba0fa11ac14f479d8f3a00124bdc339066e148c41c475386720cd43a948df92f6237a4a9c95312a92626476923a8aff1bd481644e18afe049406184e0930f1abc36e81a092fb0ee422d850f0c9a1e3c3e895390eea21fe01f90168ea71d4c43f436386c60d840048b9a92f725ec266896a92f7254c25a895492a70c0419c83350a461c2ca329288927718a42e147f18d9e4df224dc339066a043c24d88850fe23b6248bc70f060a043c6a448df828224e224cc49911062f92464c1670be6071a45ac2372882060c90947378602072c1718736910f3eec76481a71ed920de0e882c1047a07f4818803d002d20be4178fd5070e3f92417c393071a3f223bdcd1d1a65095e12b8ac889b708dc26d477183a206849ed89cc8ea70cdc19c88368ea3112c80c449989aa134c38584988e5f190401146918d22237c97a46c180ba2382346ccd319ae34dc36b8d448d1315ec49d45e18bc21ef2343c3e129950466187902f199a061416887050232088a33fc651208d18d674d81a71ec9051e424887310824014180851f0a0e051c4b4460385ca04c22f4c62912f516d6294844b233d167e214813084db16ec3a686008007000c13645798006254a110c00304410496001812484df000c137435180060d422aac0030aa9025e00180968aeb000c3b84573800623222b4c0030d811586001867e89e3000c45a44858006221a1f7c003105d0b56001877a858f000c3a8429f80061cba145c0030d11084e001863483c7000c2f441a1800616d20c1c0030b3d0556001857882a7000c2ba4151800613c20a7c003090903d600182128047000c0f140178046000e00180f502a2053c17a801682a30b5448b414f81ea0afc001831d02a2245c0a786190d1a055415382a1030606844f640f5829e055412f8003122e03d44be82d481eb03d43468789002e000a07ac68d0006054448b814f0c32067c2b4856102aa180c16a874d0ea60a8414d8261051e278a001c0f5027a000c0a88917029e186434689e50d0e1d4c48b8151029e0b542ca825107dd000e7938151122e053c30c819f0ad215840a98573057e0b14163800305160bd44c4860714020b5414f89f1098a464c4c385949313054448b814f0c321d6434649378bf20d9a145c2bf058e000c0a88917029e1864346815513ca1a1c3a6828b03060b52343c91714020a9416a40f58d1a1a1c0a88917029e18640cf85690ac224dc07a87590c05261e5008a050d9e27f24c2c5171aa11a36346891693070b840984917aa12245a4c0c30b202125fe0e5922a8f8f4c843e38fed07263b0a4bec2a1054e27b2346c151029e1a324bdc50d0b85050e0a192e91e7e06ac7ac49778a3e25ce21e908c92df141c82c913692db40dc5f249698a0e170a4b2d005254a428a4afc16723d909b63c682f104d9256e28b877c92af1ac430886b28f171e2c8de4007809e01d4003494b80be24b2482c57f1ff91c7638e888b847e0a32234c46920f9146e2c7858d0ee907d60fa81f1050d0cc6445914d2261095e56e913715a508860918485113104ee09a831526820744110818f0662095c09d889905ba0bbc6b78ae7062a4d040e883d70cce254c6b7851b120a0bfc4a5813f18b5252ea9283d4920b0c549a081d10442063c19892451295146e0e88d6f158504ee18a83d70cf60c549a081d10442063c1988257090a048c16e82df013e254c6b78905158604ec099851b15ee2bac57990eb15e1241657b8af315d6486c8fa88d084af15443b0831507ae0744110875f04e616345f583150ebe15441eb81d1044218149a089051ade095c5714331862a0b0411e823f090a0cc24a9c31503a208840c7875d05ee254c2428123273d254e17b875d062a074444c9091066124161798904929f52ec29b494b90824e9a4a3c2a3119523364e28503119a2bb24a0c6671231233618e88cc927706cc918404b8002012a380c51f0e0124ce09093788db706cc36d4547871e151a497c315293124b600091f8823f0bd408f46f18a2e1bc216cc2cb05b1154616385509253191495e4925800236ea107c30b041d221e295888686b3532c1ac4771905e1dc2491c2d3286904a61648aac801f003c094491f855e4fc248dc2f7144d2456047932a8d171634a7842d985b21a2a466d525119a21048049005123e131c48a48cd85fe246c57a88cd205a1bd45ec8ae2923f0bfc269812d2a4a1d7448b88fb082a02bc092491b8dd240b44664125889e15fc8e6812502460dec04b802306ba430a48cc3b9089e481248acaf517ca2bba488c23f0d8d243621c843d187d23ee47d8aef0962140c57649098a56521247dc50515d6140c47d8aec91ff47d442048fb898e549447d864d1aa6549463d8ae715ea2fec57148fb898e2bcc57a88f7887a23be29d88dd911e233e8028be4919b2b7c3768ae6837f12b40df48cb938e14da457c2f70cb2499a454c09f282121563ae927689e713cc9a440e5845e2332001c0e500051fde80992f68f5b0bdc45747978a3e46d20dbc517036d1d1e05a94cc8e5b0b842af456f806a011a0c1c18313ca0a6c4f141a38ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291406a855716a619e42668b8515aa1d1c47688410e251d1e58e943115a9174636987448aaf2e0c5b68871148a03545a987a906022e144a88435040e04e456a811d0e2621044239009200a1ed440b8d812146174405780b301621c144d587070e1a47fc4db8b3125ea1c2433386691146155c41d8aef0fca4a0c08b862d0e8d1c4e3768327160e0a741538713168521c626680d48f532e0c52280d5163a50c409c8ad48ee300541bf47478f5208c44194679827203522cfc78905ee193c4d089750dba1dc206ac0d5170113c61dc87ff09e116762f18678863321c41e940d5828a0c6406a859f16a6147c180850d0c9a145c22687cd0a5e46fc01f910b264a199c33b86730f0a15cc47589b724dd0c6606a850d0b3e2d4c522859d063205122cec51f06ee16742818b1d15aa2ddc4808055136d167658e893315a90c6681687ad0b3a0bdc3269031007a074409080c90632480442a8de10d7e068449480228e273b3c577459f96a629142cf89ad16da10cc2458b068b3f03545a9850d148a263c4d6859f0e8e1c4c28f85390262223c4db9005133a1c148f289aa926702d4a5b47478e8e1c4e2198b6c8b3f193c3c493a512ea26844db86dd07de15d42f1859f0d51195611b893323660c5c52f8d5a81ab2e045c1850d148a2d4c06a8713160d035621e82f70caa035428b87f50cb21e7c8538a97136e04c42818b76936f0b8459840d5887a26b428f8131010a14e41708667111e226c59890050f7226741938705136e2b5406a91b3138626aa4dbc8bf23fe2d0a32ac6550fea40b43cf86eb16620b844db49c383a20bdc37593af04c60b2411c8227858e089a4e0c62702ba07aa4ddc15b02ba26f23a3c9ad163a1d1c56a48058baa4a0c402873e936f189458e41ed811e18b40f649ad8a0a2db232acb6d0a0a187a321c6550c86008a312c51f12a917462e886250d25263e7bc81449313061c8f0489f8bf65142286c50d170d20de2628ffc8e270c044c7457190a2402444785210a0a1c4a286c837028220dc2b88b530a1a0b9409c830113122b52286c2070272254456a850d16d915c65a98837148a04e42b88b1c906f2e042b688368df3195c37c4837935a2d4c5c089b7106e04dc28f85070d06081c56a8b0712a2227c29b4837936e29140088837085210cc0e882ef16da194433f81fd014219ec8d7911f0bb520de1779101002204dc2838ad52a0220da4dbcb81148a26dc4dd49bf904a155a4ddc51f137526f63d5855693772e0c4b98b06936f141c09b89b19706258c56a49ad96a604dc5c08b1d0a0e29144328ad4935755045c248b585e6048411b8317279622d24d3c5d5054a1d124d1c1b31d15187e30f8b8293330bac4a947bb96da023c583462f8a421eec428461f97021a3c58e450d8a4e0bfc2f4850d05ca170c9be83250c5e187c420900525824bd42d686b7116719c4459883a85671d7c84840078566001a3d3c2b30f4d20ee159883a8aaf0acc2ab49978566458a435c2b310d51e8e15987a28f570acc3d547a585661e922b8c57115a9265642b92a920dd264e17789128edb142c36b876c81930c64090865105e607448f891fd26c2154405081a1276203224c8c65122c9262e333871892f714142454837906e2e124b8c2e921d5227e15982eb111e2244802900d113e4bd24b5c2b305d60c3428385392142223c4489005201a227e85181710ed61adc2d685810c42227a4b1c43d0fcd20de8218b308d23175434846bd83c620da243c517205a0ee432c84ff0d7a4f748d584870b364204006847292bb199c21b943692ab0c048009026840b1fd4102902c8f5f1ebc8214953a4b6412c30e494d85fa42b21bbc64f0a5e1d74090902d0a2e1f441dc844d2a721ffc2cd848701420fbc2ba836706ee46824a2c9a10c9e26bc37183ef0aea1794354493f8bf2238249cc2e10e0509ee186811d2012401413d883292630b949278329210924ae3c887da828f051c9d3491d85964912489c795226923c617b87f506c2532c2cd877691bf1bac26d48a78bc60552442c0870c3623e23a9c30128c2409a387c0870fa111261ba83b90892510a19cc44926650cde36488a6866b460c25442b9881e12a2159c2b912aa237c4ae82b30a0612c44a64125818e0492159c2b31272237c4ae851f06720cdc43c811d0e1d0ace46f895d0a3e0ce419b830110f20acc85b42b9857224e419a870f826e244a19ac33511be257428e811d12f6477a15cc8df12ba147415c83350ea50ae619a88df12ba0ae4424849b90e637d215cc913066a237c4ae8301057226443828931062e484ca37892a866b254c47888df12ba0ce419a870f283222143dc89451326126c49c470f932624e446f895d0a06253448e870f098e25aa387c9931272254c47888df12ba141c4b88503129a1c3c498811f12560a8c49f8945826a244a49fc8df12ba264c49c85050a06258c4a689450a0e25c44c59349109221cc29d8437098a24fa4c9c953027a23c24a9c8df12ba141c4b88953127214144a28d5312c610f419c83351326506444088930a75264e46f895d0a06253428389711b0e1c2c4b5495391be257448e896304ba226c3dc8503129a14144a2850712e2262c9af491d91be257428389710a0625342828945092637444a9896a8937237c4ae8503129a14144a2850712e2262c28e849b05fe) (ReplayFast.packedGroup 6 0x1a265c8908b16411a160108b248abf015c298855f0d0a1a24a878bed205a1fd422486f30dc61e7c33b85748d131a2485d86c68f8f145c2b946c795a6148429b46898d121a1429d843d21762df45bd83771ae62dfa344c53b086642ec5b54685896e157a2e6c3292115157e2af850311ea2d7a2afc53b0a6e10cc21c85210b9a2b3c2af853b087a10e4344837716d1157e2af805705ca14ec21e84390d122d7c5b380c924b642e458b455f8a6205142af8685118e1732342c057139e2da45bf84390a3e42a22afc55f0d0a17322afc2e50a5a015c28f83010a72157c21c868927a22c5c8458c7d1082555c3649005275e1e1414f92d88d1323d45b245cd91ea2d722e0c50716b5168e2818b5087eb0d7405083f488df1e243fa44198b2618021fbc3b9089a10720f9cf9b1e26037c74d40578962015a098c5f30d59015e84a84b900ae04c41bb950f097607cc25d805702620ddc332844d0a621e6c20c89eb07ee2d3220cc5310f3619941f2841905463ef436986d116fd1066a8784190b163494230c439130510662b68d3a87ef10e47f843e5967235cc59b41318a6204c40a243e1807a43ba098c4bb026228f45f68df511361ee451c8281149504c625c80571ef22fb425d852b026226c429d888f1122401443e8b2916a22d6458a8b4d169e4b6c3698bcb068a2cec23d8705062e1184254828d051e0de4869823f13c504c602b8f7917da12eca5f853b111e206c3df89830e0a0c045888b370e1a04c459382b123664fd414741f383e622446fa436d8c9e33ba1afc4330c5d080e8049005102e4dd497a40578962015a099d1d70c85015e25c8531028a084425d8133082a37e402b87f5147e07cc42188910a7610dc5468abf15022a8c17e8bd883e740344ef89d71499015e6fc8127026612ec10884150a6227a422f80570a760de4448900d1e3e07cc10189dd11e23f443e3847926a63fc21a6ca390da6292a108c4bb0a621e7a101cab7091e29fa0f9ca7b091e2aaa099c531026605120a1c0a107720bdc32c902d0a2e4124a07835f04061bfc16b87fe826712ec1b68531097201c40a182110fea1994a8781331bf204841dc852b07c21c1425081f309fe0d341f383e507be28141f485bb22fe18021a6c6fd23423fc47dc8f1f1d863f7c14f85c10d1203f47f6823d069a32ec1c38fd087c31fd4a87852b095211bc14f82d528aa1bf417c83738cce10a48504211877214ac3d08fcb0a2e27e416a4143897212ec0a18705024201c4295836d0772128427f85010a2e07cc29887a1014204cc6fc8f9b07be010c0b2860907d228120f9c439087a348c6908ccb03e633f20a1c53109760db42958133095211b44fe9335205a1e8427280a11bf212e40a18373015e10341f0804302ca18242e6840907d205f4690821119450f86911868703fd0dce050852b28aa46cc4fd8f150b720f841f48cba828715641dc83f707e6468408d92230b7210640a181c3121904ce6fc812106da0ee425c8071097614ac298837b093e129484385170f3e19941b989ff0cca14c43cf80fd059208f40999057080e1064212c439140110667f88fb91ed63fcc78f84251d850dce25c84a5077204840389087093e0de46fc84bb014210642ae86c7228a180416082d1047e280c82b8407081207ec91181650f8e3d7c620436d897214c44f48a0680af12e422f84bb09263ce47ef80571e3e3b0c07c8113223621841b9836d0b4616a41c38fed069a3f42503c4b908be12ec3cf8f9a940b543c64989a8940702844fd83e51021106605083790c8a10644fd49fd89ca191405089fb27ba492c4fe4a01887a2d924ffc29f138527ee4fd80ac88331914050840708320fd44fec92906be008a4fdc2bf23e527e6091946293eb10cc21e8b709367147c64989b29387270c04c801693e70b844a649f183aa08024ebc9d7151631724eec7a10cca3fc454589dc93df1a9c7af47df8a421f7a019c43d006527b60b1900293d727ac6628d170dae342a4f5d115198e1b3c66049e7887a10cc68349e5848615940cd49e3919215d2425c301111e212c44d49df95422a9c89b8a8693bb275c56049dba66e2a4c6b98a9c93af2a3c89b8ab893a7199c1ea465795822a3c2c58ab88c8b195c32280229387270c00b49d18a0e140c55d49a39346221a4e7c6eb2059272ea5886bb08da12a24e4cca5190e4cdc64e49c79d7a151c4ef8fc0938b0c0420bc30b082d20be29d932d01d90fa641783e893870fe41de49b1887233ea4c7c46d0d8d251e0b193189267193c81848eda26e10f482c48a385c2251a438c23d10a91f96281850517c51eee25c845e8f272acc2188abe8e8f1b4c30fd2db0e1a0a6492b42118cd6084401044778cf2143406a82f1226a1f6c3a3861f148a2b5458e89ab08ed187e33c850d0c3e268406a864f05e24e944ba86dd065e0b2c4e685fb07de328230fc6790a1a1fd44d680d5148a1d1c29889b10c3d1d1e09b80d48cf3143406a87931702143406a8a450f1a1e445c18747170610f409b867915aa47d48334747887a2e145a1899b25b51c4e8dc901d0aa919e63a38b82819f0cfc06745578b72071206ac50d01aa14442ab928b0f1e19e432687130ee91ea60c290d88e27116c9b585290f9a13c492e91be8cf3143406a8557251602a43c78a4508aa132c3dd8b6d16c210bc77c45579706)) (q (ReplayFast.packedGroup 6 0x86c3cc87f91063016c4ee930f08311fe603880d7217a512c04082b30d0a1dcc8439443023627aa10dc52b004a1fe402d89dd13d6086c20c47f9804a27f488985c513d51b1e15981e28b431a842f3853d04010cfe19f902a8aef16ec20c44a389462c8a00dc4b1003513ae4288be71795127e0048165038e552c0de401b893e0ea42bb849f0036010c19584bb05de14c403e86510d4e1a7c464927f038a24a4154818d09d501f6038852b07721e6481685170cb201f44fc927f266a270c0c584188aef127c1d4849f0036113424f804309760bbc012852b28aa451c254846d0aee40b403e91030dfd15de25d85310f31128e59290431621127e00d8043097614c424f84b9094514f616881d5051a13ae39180228947153c3c886a7119215bc33281c5031a15d42368910893f010c5f68137003610a4128c4bb04d5006e021832b09760bbc298801b0972037403880a104a2127c464865106ce0aa4391872500460754494853d03fa27ac27581f485530a3c154828c893f1e6481685170cb2405c8df42a9847a062c4e14251808612ec00d84b9026e09443c8950f04d610e445d852b13a645d2135c53b111e402443086c684a312ec25c8025140101f60b180ce804b415c4fd401b80860cac17785310972037400d80250f2209449d6807c83770a3c14681bb24bd01f6021879101ba48cc03884bb0a62514490480a50cca01f42d04251897201c4251849f094a221c146945102ca0b4435081fc804b010c06e801b04d62fb425c832b033e12ec177831d03ba14c44f4853b1122224c3d88a03140e173c3cc8a090e0a1c8c392826d0c8615dc0b390f11e8e009486087f91062268c39e874304a20aa2504c28f051a16fc84c82d1047e190c0fe4a0781ba48cc038832b05de51440e39209138e43b40b381f903e20acc8c989e716d223543be49e7a01a279a501c04301ba006c25c832b09760bbc25289fb06f20a341688a030c0242649574a038086037400d832b094a0a3411f82d305a212e425d89e900e22fb40e3816723263e5c4d1401b897201c402184bb0a62006c3c88a05275a280a430d33710c1280e48181c5140615948304a058946127c82b8027110d006e4818071065627f42b28379140616ec2df8037004e06f49568799014a07c442a801b0485280e19582ef28a2071c90490ed014a07c400d9496940314ac2109097228e12a22d0d20514021a5c34d81670b4128062959205110e11b41f749ff86ea235216ad02d0f3103f60ff820102c6059c16883f905aa03f24fed061083127ee20c85bd0389244639189108833071420c81bc93d707140de859322f1279e93d8b6693c72f2c64f49a39646123c5c748878a320294876918887c3411c1f081fc8c8b117c4f48f9a8aa31d7c322855089f313e416a41ab910e268c75281ab1ed1277e8698f5e93bb016c0e249db83a20bbc943904693af04bc01149c9826e010a4d9c6c513630c343ef499f8d8a18bc57048f183fe07ec32282d1131d216ea87848f15b11f0e27b84fe803b0c2c00e4797a0ae4bec94b9306803b0074850474f8e9e18bc5d18b99226e2eaa3a7cc09182644dc60146f98c2a1a02362cb97091e2e9a342c2010b3207ea2afc2b30c8913de27b86c505b913ee27d944500e1105e3a784a885ab11b436293cb0045084621e8433195101a61748b5a80af06cc0754043896214c40a2804300d212ec552841500ae0b5499b8a9281971b3c5ac40698a624e8c29881450422157c3fa950f0976010c02b82d500d210e425c8c8880d301a4108805705aa1fd4a8784bb0086105c850866701964d922afc531028a01a4108805705aa2fb429584bb008612e408989b10d0a26842af86e30e0a1ca42dd89b306f20fa2342c9b1022601c4aab812117da14c428c8b4d13920c2c5e590a10e0a199c342922107d24c9c3519563053d1a1679c8fd11f7209d43424069808628f425d821100ae14c40a280690a62010c4f38a068db710c424746898a624e8a108c057006a0842342ccdf19ba0d1466d435993f20b1a0b6c2fb05fa29da021c0570a62010c25d84b1028a01a402b8035008614c402b84b1028a12ec3cf80698fea555c29682f3019602b416489cb04be0dec0b689fe808712c403484bb0a6205142968043082a015c16a8035060226a438283590abf26bc4d0899f0dc61394a51857486b310544ed8a4a82270d842cd835880d314c43dd84bb0a620514093804300ae124c25c89e92aa61e7c7618fb91e3e3ce47e88049005a03e4089911b0f861b6c0348fed033e1822021c4b100850b561798237062e4c04a1582d4819310f43cb40438a62051402184bb0abe226c3dc8891201a223c80280570d0a03241bb950f10b51a1602184bb0abe226c3dc888f200a37e434240cb819603441799557002e05b405093af04be485411d86590df11a16298879f0fea1a1434440438a62010c0a248619596214458946c79646214456d4043897237e45f684bb0abe223c802805700862c8c99b899d16261c148f240438d8e015c2af888f200a2244806889b0f7212ec5f68df910b6193ca5f82f305fa147c3c2899d0cce1c14aab8043068202b416482cb26f60544131485b933a1c144308b231636216c5924861a1162e4c99b87ffa3ca2d2a363d4bf0a62281a021c0af053e05b499780872aa6010a342c1470d09) (q (ReplayFast.packedGroup 6 0x1bc25d84a3038a27748dd880320c2444c2b2842904a212e432790772a361bec1f487df08122f82251c043026e006c87b82cb05de02946798201082612e435194bf1f35104e00d82518972104a052c043003643dc177913520e6240c05291bb094502960218531003607cc83987bb119214ac21490f7059e04140e280270bce02942ba83c108da13fc2808043026e006c177913504a1104e298864487ff1ac435784210b1a0dd4114c3790c0d020e2208ec880df12e402184bb0036020c28c813700de16e43038cf3045101be00d8083020a104c206852b00de19dc359864f03c61d7c23684ff0a620ffa037c0430976006c041851905de44d48f38137081a27a4037451985de44d48f3813700160cbc16590ef0402071430885b90d2a1a02275d0bd21fe07ea041c083003615dc34e81f28107010c177801b226a13ac3cb8043026e006c177851908520cbc7af82f90106177633390a08aef006c29887bb03e513ae00d80430aee19dc0e29061120613ac34c80dc8aef010c00d9103228a07142e2811b20c2240c2754519803607ca275c2ef0ec90d6618782b2835302cc05887aa80df3dac7f68fb903521f0c03784b90aed07d682887770a2a4cd200dc04305de006c0e8801103ea0d6433f8651014207f427585db223e11348d744eb803619ec1acc531008612ec00d81f5050e004418882ef06b2176c49481d109d638243cc44eb83a2182c879818913ae0b1a1acc531008612ec00d81f5050e00440e882ef0f321d7428b8e0921e60cd6295841306b10ae60c784eb060e0b72143d0f90bba17142a8801103a214ac33d83b909621e640a185171c1227e40c389c283eb010c00d831103a212ec1778531020a0ae4159803703ea0f8432181e30f3107d600d8043057207446b785dd21f200dc08282ef06220acc00884bb0a6219ec3cc875d0c860a1c9cd89cd0972153c4f481f51ee63e4c3628af48573010c00d8105097614c415c83e1066a1e4434b84f78d4a0c440e882ef09f60b7409783ff8962146219ac04300360ae41f081050622074425d85310f321d7442a8773025f0bbc00881d1062213dc295918309fe104c2ed812f21de00349738334825f034c29580110622074417781fb0d7a0b1c4ed812f0312552215cc043003643e433d804300360c440e881050a6212ec3cc885521f217742e282ef002213dc15c87bb07fd0ae6295875d0ee6190c27f86c305710ffe00d80430622074408282ef002213dc29884bb0f3214ac1ff8903245243e433e88550bba1714333813703fa257c01e892d00461afc361877d0a0227fc4f48f731f2614ec44786c50432177a362c7390e763fba2efc5df17a90ffe3ae90f9208e1dcc27f83ff01b900de0c880368d7b00340b289e487c3074417783e08d3f19444854105806204142b7c61b269513ae11f81910d79119e3ae851508cd10063218200845316348bf40838a0a23ec5d0407989ca12a200dc4b90086006c04180af00e212ec298852b045210a420084eb0f22182422f8d850a2e01e405089f9053e005c02d8f5f0d3d13ae04182290852010c00d84bb05de14c43cc856f0d4a04dca2580d700b627ba114c043003613ac3c8822913d219646c2902d0a2e46fc05084b1202d08a600d80830a562724114804309d61e44057954d0d3f1f0c4d944eb89d610e429880430036020c25d87990ade14ac177813700162ba434f80a71ebe4a14a89469f8d421a6c93981ff26de43c2275c5310086006c04184bb0f3215bc295813701ae5534114d0d3204a016c88941f59ee655342d08f930b7e181c2c98f47035a3a4a06bc51f2a4a08a2041c52b003612ec021853101061e442b781f508521a7c22684eb13de434c3cb8e9f236614ec447889120124034a8d84a90e0a035a275d525026e147c114c4eb0a7222448068229260a304c3178baa8453300c3178b9883eb14c4041856f00861e44038801b09760374114843308721b140fa869b275a16f499f936521a6181c3bd8cc91a36163c368859483eb14ac6578f5f014e434c3cb909703ea12a2362ca672a4a301c62193650616279c28f866723a908a6041801b1ee608a4aa685a121a64eb47c942298086020c3c8801b2a4a14c42b789c90a3e14e4448900d09621d3a041c043065614ac038801b097614c43cc86c50852153c1dc8d85205a145c05084b113f21c944e187970452199c8a291030dfe484c382851f010614ea362c01b0976182429586c70976006c3048f931ee627242d086c50f8723ec56146c58d8a13ac39c8f948e4b0284a3889c28d8f27a448689df0df916860d98e928aef301c3178b9e89d730443178ba880df01bc3178c110ba6303a251d0fb20c2171499340818a0e2c9201bc725051d006e258801b00860cac25d82ef0a62020409b852b006e1944a25805d13ba1a6c1fb4037897200dc418890b289500de012821b094600dc4dc88030aee2772251c0710946016c20c92ad266a0b52251d49d13fa43fc85e85652056525a040c4b90036010c19584bb05de14c409b8cf3020a1fe446480810b4227740e290bd289606343634081808614c417784bb0656006c09b8cf3020a1fe43c8856f0cca14644648bed00e202044ee86a10bce08042ba82d1131e1c1425184330872278a251cbed04d5035e27584a2810314ac06b90bd01021f0a3fcccf308be) (ReplayFast.packedGroup 6 0x451401b41318c9604c216ac3150f510b3e3af8468859b0bdc49942b9a74a167a159c01b08ed0aa6886894a820b0364082428785fe4efa139c2f306a109b61c587f284d70154596424385ee193c3be422985c61c0a10dc32925b507ee1728b7483eb0c341ba852b2012401409680af27ca425c33394270951078e17a81510ef106ee2828b1883570d2c1a489bc800f03e400341678c5225a20b2c45327c9050e31e8b5a825f0a7496d832901fb0b8c46940f3829e40aa069c51f0cc501a62838602808714ac2339260806f440c1374025a9f601a462f401da6f6054200dc04305de0074188832f00860074298801b006e009202dc1d1057100de17781d10ca207f433f80a10f2a19ec2268287058e176c35680d3024624b2012c043003a006c18881d105de009402d82b3006e035e0f183e10cf643e202dc0430036007429880250f221e5433d90f909ee0f8200dc043003a035c01b801b0aa200440e885310a5612c425d8799050e145c7048143066a1e0200dc0d7003a010c00d81370a3e105425c805b111e47d451840d781ae010c00e801103a20bbc298852b077212ec3cc869f050e1d7428b8e0901a627e42aa40d78086007409b853109761e64079801b082a035a079c75d062207441f0861b0ee600c4097885481af007400d804321f2199c36f8a52804b00c42b78898803b12c402182ef01fa006c89a801d14661e5c06b401d808603f400e816301e5007600d804305de03f4012816709760cbc1658da705de44d432781f50fea105487b8d7712360b2c54a8165040243bc4819061003a28da0b3c01b01fa12ec332865715163eb207ec025006a010c09b801b004a1e444e887950a621994518830d02ce0dec1bc837500e2195c1ea89a9269a2a2c3338705015e4d940d586a706fa13f407e8a3321a6181c2c9859481fb1a84195879105de06ec24f8a0501f906ae00d8043026e28c40b381ab13be28ca0d5c02528a223240e28043004a04dc00d8a3106560bbc0b390570b96443429e82b30ae9059e1868043003600943c889d107aa26a4446934c804b12c401240d78c6a3dfa012c02501ae12ec869801b146612e451f8609014e488c0a440d7897212ec012801b0c12556a052c5050db501f633585aa80df19ac36f405b93d214d2012c4bb0086016c09b90f705f2006c20a8025015e0bbc89a806f097201f49a6843714a901be3ef806e80fb2a6499b8abe804b12e402182ef00b644d403e84bb004a010c02d82ef065e0be4052407d8976010c177805b226a14c419782cd004a117c29581fb11aa425c88191450df21854139855680f32abc6c38ab480df29642478a4e80b712e4021805b015e006c20a8137147e292451884371361016e02d83a900b6010c298806f00f20bbc187818d01ae1c84258807c81af0aa40508165038e487447840a58036105429586fd06e6517203cc06f00b614c403c87590b7e487416a407980de415c02d8531038e48240b3807928ba1e648168bbb0962489a03cc04306560bbc82b852b28aa171427c841680df016c29581c500de0de42dc945480df07143ac841880b7010c1778531139201bc18780a500f2035c0c6805b2126512c27583070566190c25b879881af06f40e2939302ce17b43cc8cf301ad01e64e480a500860bbc037830f0a6201e40c6805b2126512c27583070566190c25d879880f301bc0de81c502ce01e2052c4b90a62117c03780a5031a010c17781ab243a086c3ac8600843717d42c691030f3220443be41ab93d214c422f806f014a062c0c6804305de0c3c4e4801b038e059c183853d06b21214333851f082a14e4447900525ea28c2052c06f037a07140b380a500f1035e06b87230046190c4f840d7a1b2435c20040a5838a17b41d683750a5627fc9f29097239a1be203cc26d051d01be4e4804305de01bca4e807900b6424ca2590ff09d64184183902b0aca090c195804a80f3071425c89c900de14c422f8759043501be25c853108be14ac0379057239a235484b84210c2a2eea037c1c50eb227ac0fd401b803601bc625804280df035c037801b0976010c17789c9014a19441359467289611349b38677226a017403c84b90c0d01e6295855d0b2240e403c91be832f065c94b85bf0d55029625c89c904d601bc25884bb01ae182402182ef003644d497d87f5014a06ac48640a5815e08a474d806717720292135c0d7003601bc02182ef20e607cc70183db07ce44d4295879713f21c92114d50f133d035e25c806f0036010c114936707720bbc19782cd0a560b3c84182f9026e035c05791350fea12ec21280a5aa1e1f7c42d80a4845301bc021801b0fea0ee4177832f059a14ac167908305f2199ca8783d481af01bc1d483b90a56010c177801b226a12ec06b9367004a109a06bc06f0086006c17787f509620cbc17c81f30852543c2ee40a58a761f7c4478bbf0dee2eda037c043026e104c25c801b00de33cc06b94bf0149035e177864f0ec902960378043026e006c052852b082633cc7cd840705de44d43cb84bb01ae0cbc0d582cb0d46080206bc13701ae0cbc25882c9139501be0378043026e104c25c801b014a12ec1ff842904d622f44d08ca12722163c114426b85de44d4a8d826a83f7117c0128420814b010c1778137003643dc16580a519e61a14100902b03f602bc17c852b226a)))) (q (q (ReplayFast.packedGroup 6 0x45541309405245e3dbc7bb83c91ee5041e00e80070c9e041c0e6c78912ea2684085c6dd0849041e0838245197a4d8c1708b45163e2e2c08a9124820f001c00e823517160bdc32780890a4e0a8c17082810e32210433389650e9e115c98e820103fa3774356809b125902265fd8b80803b001c00e82b101121e242718b3281132c2411a82b1011200740038107052a2d12083c2450602081c06c8b4512b20ea41e38371095e2de4117811d05c20c7c4208843201220cc4138d81102e073412c810b020e155a1b8cb4517021c5c0878371105a23942a88584878f262496885fb23c2436c0c484cf179e0f1a158c089003a12046358c81276e0ac414e852713160312240c089046a2d1417193ab107a2e2a1a1cce7021e347a044c007003a022426388df055e2c245bc8b3307522bc41508f4121ca492478c8f6f08f23dea157c5fb2689022600e8135276e0c0456b8b8b01122ccc14dc23723fe40bc3828af10536428a0e4c8ff0645022609a8ad7161243d49db83010546149c4ac831505020a1c27988411086061480490050432204c5788817214607240ac804f0e121c1c40781e903ce08c431986230112024604889bc803b007458f429b86521b0a00ec007003a0abc5848b4516660bd407e87890686133c5bc8b632aa60d147b7829b15e217ec8f09057029103f65c593ab0e1a03f44209005214608d2157cb09003a0aba1d4c15702b24b4457842af826a43d415742bb823a0aba00ec01d046b04d456b401d800e0aec58482fd05c6072c599801d11be2e2c1d48f7f1d363cb4024923b023a401441990a30e0e08d200ec11f16f2149c17182fd0f122e2c22b83a91702007457894050d86210480287852146199c382931d09720a3c5b19553247e198a00ec23703961f8c4208965041e49140c6866700390ea617e9001285d0aee58482bb075239bc29382fd054603f4420884508ae40143d887850cce12c45bc85d10b9e1ac21d4c2bb17022fec5c584c707520a8431a8af087530aec5c08bfb17162de4284846307510f1e42c8b628753149c0e582e1023a0bf418f88411086115c41c88130c0a2bc40ac81e9078e079a15dc52703960b8408e82fd0f122e2c151845701fa22744208843108a2e048028833102621f43d887850cce12e42588b6316f214241a285d10da612042e782492a5e07a2158c13517650abe33e8b44800f2dbc5aa800717120c042f48b8c84cf0c047d1400796aa0abc1588b89026a2b5c0038267090a1dba133c79f280a3dfa003caf1026a2b5c2938959040e0c0406c93b704ce2c2419288411086211c80490051026209c3da8d81025a4bd485186670e0a0ea43b991ff16660a8415d800706790ea6a028b8b113a3c345c084f716c50ac609a872317120bdc09a8ad70562149c5788b1f12aa1fdc170829b16660ea45a242b1a80a1fdc58f42af85621d941578611026a2b5c3b7cb4527be385a37cd5570df10abe308813515ae2e2c5a28527018a1c3414e866725821c6447282af05c220b4a638b3302fa4ab23b2c1350eca1dbc3b9c4bb0ded1d9609a876515ad1dbe779892e8ecb0c045848b8b28be2104804900521461c7c386818516891d3e168891c856304d43918b89026a2b5c1588b1e8e4b0bdc95c42b18a4e0c04335895525ee0ac417088e71666207c9ff92ac8e472c7c5c493b725be2552390c68d26211beea4d82a318b11be60e886f883bf1e940ef46f9928e03ca19fc163067d074e0e992ca803b0bd416482cb04c61dbc00e46f795ae2e045848b451dd61bb20a6c2a71839052e0a5814d106514965aa8ad717022c2417f852526b11b1e36882e912d91b161a28ef68d870a9c19046298bc61aaa112c6291db1031629382ff0e1a0a746ab92c1015e23944758225105a1ee40be80c504fd1afe0ac8eda8d7b149c0fa469f8dc6055234ed4cb21361aca273c2ef1255138e64684e309ce4b4a342d0d30cff02bca1d467d852a08bc39b411182220a02331c3450bb23eca330c2f70efa31ec4e6465783a20c54438464b84f62102322c21114f918fe28394688c6b115c302c5fb0d621acc4ab864703061d6c36e860503890ea637592aa81eb0bc428a92fd0ef2191c31d86e1075203d2314c7ef11d2161230ac78910f518460e8892e8c0f403417294e50ed61b2430d888915c9180e5938b110f022b8a15dc2e102b2202415d82588bbf247c9f545dd84020b4414645c58e2e26a22dfce35176e50bc5ea459f8d621ab4327879a8b3738d45654595a85e2c52145c70b179509ce14582db04e5086e10d908485530b8c581402f818e19ec21091af05520892003c02f000d15de3c68c8c8adf412c92d45658b2e166c77e455782021e943e54555886642ba2a8c6670953031c254405b8002016a29ac6ed15f5146614b8aca89fb0b8c5624469862a11a227cc7b5250513de063816489d723141b944a988ae4be2251c0c70cf64be224fc00f002d1216063857888ef15e407782cc88d3074498a42ab88620aaa233c7d525b5114e28f89b50efd109e21884331501109622b83ef0d5d1066215843314e10ea61f783a8882f546c6c38bec88270dd41b944018cc21ab21edc1c720ee0fa2105c20b1e110e5e1b58396875317943584373a00a14ac31f90a309ea50f21a8ca37011e2be21a4cb71086e2d72019c0330f250cd62288944806f) (q (ReplayFast.packedGroup 6 0x49c298879f1e3a3cb47bf8e9b01f20a7402480290206478a292c531095f1e7c43d425da332087c424887304ba102e17a803527dd097612e8b8e85bf140c5be421182da08445268d73149508460b68211056617a42c282fd08ea2e4c944870b11d223ac4d488730f72546c29d825d043e0ee421484390a4a2e42108c16d0ada0bf4a7d832510824014108850d0e022e4a108c2fd0a3e12c42ab41a58e2e38d44418e2282db069416f82b30422102c53a93a5139e22d420a8a7d02da29dc21384b68817084416f81a514724e944e7841514921b6c520421185be0acc0d2840b16224e944e788b5042206ec18084b71625102e205861305ee1a3c06485030c36429c597440b8566102c59a82f70c9e0db43c4846f0eee2cbc5f68975165a1b2436e88f308c60fbc2ba88910bc621f4354847b08a20d14595440b85fa0acc9d289cf116a2dc44fa8b470a0a12da16fc4af05be28dc51a840b0fc50b7e25781a505be10f457c848b0a06131c58d42df85be184e18e8550895f069418e84af0c2629d446f84bb082a05b453b85c501a9184e257831d082a28d425d82e3134a035225bc7171f0912be0d284af096e2c422b9c433091512de5908af909ee133c0dd94c1091512be0d28573063a12bc25b80d48bcb21cc47944b795f61f8c424887311e6131c59744af895e0bf457d8b2f05c6147c28190ad087212dc5954573863a12ec06a85e50a02140c64687890ae5179628e82fd0bca236458545e58a3a0bf446f84f7099e52fc29c90ad111e0b8c8028e3515f906960d285e50c260aca312c4c72a1d184e28e8301098e543c30982e52959184e526843d0a72223ca098b248c0b184c19245e58bca051c59245e5a9f61892205c841200a00820d2c1a5146e2c94180851f0a0e4df44b493a700d216044208439200a1e144ce860d0b5a1adc33884cf116227644cb41a5834a0acc2f2840a8bd30bf417285072959102e28e82fd08162ce22f2c1a50566147417e840b098e1616a878bcb0e0a1c5c3ff41a5834a15b452641a5834a2ce40348439099e2caa2b9c4c716f5155ea7d950f216d069625d850d0a3e53ec10f8841200a38d44ce870523ca06942838b4a8aa31a0c298868f0192140430d80cc85bf10f428f868f236a2554281861b05be0b8c8538c628a7b08340578efa8a4b53ec8328b7f0ca24cca27bc7890a2e3232279d3b92489078611782e7108607844138a1e89c74a4404b41e19082210c419900d03c10fe622e94a686634b9479186aa84433a247af418b85d2350a060cf7b1ede3c9478c8f7106623df2017c09b25c100763ae8579204603041104007803a001c327818b027a00ba1e6c3f904c3115c3e441d588ae193caab814f01860dec98e88d50ce619dc2b941938596555ca11853d03260fe20e6c64f13da0754444402f803a001c32781cd003a001c32782610f5a0b3401e8457005d09865aa826116dd0ef62ba83ef18ad001e00e8235000d0ea628a8660800f04f4003418b813e062a14dc09f11f108d604f86590317145c47c401d961204d400e40fda0121d3c4b28817031602bc04b83bd002d007611a84f71aa62d5400e823505ea13dca1686e30de6145c3268a9705362d1407e8ad717162c7c0d080c485370c041718235003a13dc28b864d152e2b5c5c583a905362c7c3f184f310810ea61808235003a0bd427b942d0d92145c3268a9717162e04385928911ca23ac3d887b90e821f8ca02921f163d041e08787171a9902463198090817319ec1e6401d961208d405c8107003a0aee32687890a2e1dd436e8dd104f211743e891bf07de027449b86a8803b04f4661801d19a1041e09a82e7046a02e43c4813d09ee145c326845d09c643d43ba86c9020e271479889f70576338464d8c33045e072c0ac882285772b5c15d8b1e820f02e427b82350f12193422e813d0c0a2d5422e810707522bc41508f5689ef04f45aa813d003a2dba05cc0b91611041e86d94a4817304f4599813516aa02e45a28ad702222e2a07ec0fd168902e6599813501722d545c5830115ae2c7c15182e7039102e609a830b020e02e45aa44f38a56080a05cd0f515ae145c0e582e7064a21044219009200a20cc40983cb102e4bd41198231017202dc337866d13761092083c20716de041c5aa44e38f12145c326845d04f2261c3ba43f18772145c22783f0893b4d6ca3e865e8507043c1418ed8846b04f411a8b548903192c3f14235971208d458440cd85ea2a5c0664425901222140f343718772109211ec70523fd08d611a8527047a0bfc18e800728be21048049005025a1e14146c0af128108f6093831d047a02bc292423d86e20bfc093831d000e145c5c085270dee517c18a8841089e401494487850f062e2c333870511fa40d4146901d0e3a064411e80971be2008a212c9f9006d0dc69db8424806f14ac22789190dfa00dc1bd8370884b149c4aa8b1e878f2084887414d863a1bec0a68cd686e3025c8d543698ca61f1a158c1cb0fc643744044261800e0074083826083ab48240ea86e3100d0986599823500aa2de45c58261168a4eac38690a311ca22043d8849d1702193c22b82b10d921bcc371873f07de52aa158c64f09722d8c3a185d911122bc2130c64f046e558c02a8b7905ee193c22b82610de61b8c1b4857507de1ab42f385e5280a2d8c1a28f6e84c3) (ReplayFast.packedGroup 6 0x2ee0648acc811b2c4400cc019019202ec09e8ac7020e141c067808d0565041e0678ac707a6041c09e82b2820f140c046c30d27be0232067c10702ca2b1c290813d0d0628dc57c892112d610e40674165820e155409e8164884f109c3224555820e2eb45de851f12e604f45274107958e2c9425d88df07a62c74589830d020d0f4e5928d871635033e2678b168177033c05d83d28a83141c2908555061a047423184e913524d3443c86310c421c4438a80b1137d0f4e0648ac6819f006406480cf16490dd617f90aa819f2b1c25d8b1d11be033a0dbcb1d019f4f7c58940199646033c09e80c900322b1c28381b705660cee46e94f4836f032400c80cf15f22b1c29085070a6e0bb4283888f1122401480681710d924aac9518b1282cb148457c8b2112e628da067c0c900322b1c05dc50714d62c5200cc0c900322b1c59280cf115602ec59140cf827a2c8c0678b1d164223dc51b40cf896209743ae85210a6214dc4479009019e32e436f830d1352205c6c086670e0a02bc1b9809306ea415c6488ca3117e09f421b8f671b9248841fe813d036d033e25880bb84ba0c3499b808d93521c140498b128033006406480cf158e2c942988165067632c404685050a0632ac1088cac811b278417f8521023a1a0c29b94b703de22440278109021e21bc43e8c91023e32b44d483d508c61c54388887900ee183c33888b1116e20d43d289970f9e06ac05d847b086602342c083d2867714c419d81bb0422097219dc16505fe161458e41658a62327464c88cf111e53d44798505192e084464a40cf803203245638b25164612c42908b1504ba14dc4478165266e0cec32782f516261d3c067433b85fe12c412e85210a6e226c3dc945f15f1059612e801b02c909762818b1a82cb14843458536819f07541004019819205945638b25063a148458a825d037600640678b1d021e2c8c0dd853711361ee40b48b130a822b8212ec0cf163a2c8c32c809f282a15fc58d8ae1067623ca067cb1d0cfa2c7408f80cf04ba2c6a33ec0cf1082402476c8b12863b032484a425189ae1bb20b2c0c9158e2c9459185310f3e0c741288521096229b429b889b0f7219f44d786a5296e05a40578ae1266e1b7c95692091626199c0b2818d0c011a962908537111e0c3499b89a9190e1c141b9828f0e4a434a33ec52114da14dc44d87b9019e2c5218ec5310962032424381450cfa2c8c290831d0d17226c3dc80ce8cfb168c186828c8cef1a2c95a4673813e03da331c2e3213d0a3636f828d2699198617289528cab0b8c2818702819f1bb457c40c98192033c09b8b148ca72c8457c8977164918ce28b8576819304dc06480cf1651184e59c8afb12e62cd22f4c62b09d115462628b4c89872d5c5ad8aff16a22d4c039904b11e50d760b5951c82bf2bf44bb8b46819304d406781370aa228f45ac851f01922d3c282843302be006c3198b5282bf10cc282851f15fe072c32a80d3167503262a88b590a62032400d84c316b22d4c385815f16b5032651e853115fe0d745ad851708160324066435d877214bc18581210a0e17a41758b57089a18d45a8928f037e0b3c5a9861325120d744719281200d154651e86530cc2198c2a88b568cc72d3c51e8789274a131c6338c8d099e2bfc0548b5120fe2d3404786c48cc31bac17a84f712b603260648b568ca72d6c329801b16a622d459d8e3511d221cc26388f316a1194e185851f15fe072c32a8b3b0ca6197e25d8b528cab0c2c11b91b323ca356c057870502fa1e0c807820c8ca7141c2e2464b8e162d2231ac51f12a5032630d80c88c6726d4a174613853e3bea2f4c62b019117965248a4d00e628d2229c30b00424a245c740cf826a033a1f2c70b08a50d6e04f8651228222a218ec733063a14c41f2861d1636084617a8210859f19dc1dc82cf07de054c1ad900688cf0a7423344878a2e1964066425d8bca21220b6c2e32519033e067816d1621084637a887b285a1e7a0b6c0cf02da084424382b316460c7429884c303760972261c5170cb20ddc066448796460c7457c82e306020c944208849200a21cc94490bb01aa12c458d4211819e08441f2cd73164908460b68b23019f08441f2816d019e2cdc261801b0566121c596850504bb0974a7a44878a5e1d74090853106ee1fd42438b351f96021c21e93c5265d130e18e8afb0fc62104424900510e642ec59784b10e02035225bc50716710f96067816d07c9033e067821182da0844525831d0036035428e84150a6e097644790050e01084617e851f0207105485b82e31469033e081821102da006c3ae853104ba033c2f48bed05660bf42c282b3096e08dc26186548bd3047c37a85e913ea01fc153829d04ca058c57245e98566147401981270a72226c5a487b91b6a4fec57a40cf8a5e0bd43ae81210a2e19643fa83b9090e31ec7e5892305ba07c4067425d85661d7417e864f00aa0ddc5f6825d096e1616a7a888f200a4a2225bcbed05fa2dcc21984b7169109765158654820708440b6810304ba16145f682fd0bd226a499b870523ca2bf22f4c2fd05c6147c85b457397da2dac2b98b048b0b097408f84b10dea21ec63d858513ea14ec03f889b053a1ee43f18afc8b0b1a84352872b1f2e10cc581812f167d09768cc821f109221cc4638b72824f14145b9410382da084412e840b063a))) (q (ReplayFast.packedGroup 6 0x401457a92db15c9003e17a812927063c1c00744db806a37e4298907b0d120c4493a43078d4a08dc96382f50eba136c371944123b60c548ff91070b920c1c35a46a59bf214c411b907b23fe441c95586bb0b9212c48be40359bf214c483d8689006a1f6a345c48d283519f62838b928cef38d451d46718a0623cc231919c8b4316847c943b787aa26a4645934c80ef047429b888f2012224418683d51352205c6c083cb0c1a16b43888495107621e403b83b68c8b354c10846418cf612a231fc6cf169118f606783708c43487c56f460fa7be2d0227cc4f91129181e4668ae68adf2e1c76c8b4a8acf4cdc5c7455b97a64cdc5f943698ab2156c1b4433987720ce22abcf711d2206cc7c644e19e523c9473c83ad03663caa264c09d01ed0d767fb8fe5092e3cea0afc15f16950b66168835d05b1127e79c84971fbd120671a8a60881740341dd8171077d0ffe7af80a7118a43941d743cd8c422d4a1b2c1d105e60d921e0c51d087a26d49e0437b85162fd201bc09f132100be1bd8037005e023406483c1027a354c52289ad15aa0d7c5b6437b811a00dc1bd43c1827a14321bdcb83004201f4474850310e62ddc29d84c5086e2d8201bc02f006e04f41bd43bf95fa4cdc58643bb87622e4a1bdc0c9011a0dec25d850506be024e5258bcb266e1c140498a3a86f712ec2828adb17964cdc3828093159500de017813d06f6023401b802f07760f04a8d83bf148218bc25694be877f0eec1df43c191560efe5f6886514810eee25884bb1aa6543c00d852106fb219419aca4d066a290a1bdc02f027a00dc04684b106f6140c20a943116f50dee03e886514910cd651a899914950b6e526806f1721080e1848521025a4d343f7850311d24bdc5bd41538772113429583f70f8a0de40a987cc83ab0bac2ab4037805e0234064803683270eec011416594622b14569851f08720bac2b790a8806f12ec5688165032612c4226803715b5064e6a98adc82cb12c404b80f282072b644bb8a3081e701f456c40378a3e354c2aa85ab0cce11242bf8ac505d6254c569402f819200dc017810316a603cc56a8165274a133c583850505b62d82081c02f006e023406480f302062b540b28505032607342908b8515de0a9c4a74193960e148417e850511b1040e0178b5281e700bc1018b6c805f12ec01740bb96062cfc0e58480805f02ec0ea808d006e0324298802f02060cd415984570f3603cc2828309172642e431f861b0d5e199c850842b09722d9a079c50508ae0c249a680af032603cc1ff86670b55064e290853711361ee40b483b10a6e226c3dc889105ca421430340f3846e0bccaab81631192500498b819301e50cd619a90948207555c17a8103079a0aca081c50506be040c19ac4b90a42141429b889b0f721f8c22b8b01085600d47cd410386121484081402f817607540468203006e00bca8d81fb0e0500beaab8335005e12c45f682a90e050cd6290801b0552240452041d58962080c04680bb006e07546528b4f06f60acc3b1853108ae12e419a8b4c86f7148429b8891201a18f20eacb59194a07545a743358f3610ac7cd4261806a0cd20eacb5b06be28f418485212aae4d3429b80af111e115c1b984b9266e0f541bd83791676199c1be8237077e0f0424f40bb8192023401b82030176075417e856683ab102c56e402f8c9e00bc0ea81d304c2005a205c4b108160bd4aab84c9079b193c0ea802f079a0802264c51f09621f9417e839688171f9426442038406138401b860f08160592310cb871ae62e12307c20316a5155e0e583090a42047429b81ef266e26a41ea84e9111e1c24383866d0c6220cc43580fb0f6513f621c862e8407138401b808d0406102c25884fd061214842ab420389c200dc258840b0a56148468685370406223a270c03701921384046457f86b60aca270cad5096213822aac50715b9138627084fd889a0acc25c835a89c3102c566851f05fa155a264c2fd0036147c1cbc4fd216d0c7622691be812f140c5694037812e2e0c04b808d006e26b436d8b6c806f025c01b808d01922b545a9831d02c90dc62838b86863b14844e78753160d0b6e215848a83c7141c2818be8812f12ec01b406f887a18ba01bc06f170600dc0378b53012e05965548b86812f02340378531012e12bc5bb40978a0601f2037c08d006e0c74037809702ca2e446b98b8e82cb2aa45c981652a3601f20b2c165019e543a0b2caa90a4252dc29b80af112a12e448c87b512ba2da204bc09716ad033e0df82db09c1025e0468b5b0a0e01f2037c037011a0c7403780970a42033c2588bed0a6e226c25c87b90fc62e3c585816915e6058c9568677038d033e29880cf015e0844a5b80bf8a062dea04bc08d012e12c45f6807c812f145c17a875d0a4214c429580cf089e0ee405780c3017e08444fc94b704ee025c00b850305be0a748a8804123b62d02037c06f16ad033e295875d0a2e0dc2037c08d006e01bc067808c820f0d141cb40cf8962168c36d8b4e80df14c410885a300dd00de0648ad50192023418e8037159a2b6417e80cf15a2059c56e40cf85fa2b6c56e850717ba25a43f88ac50c3603368478ad2806f0324046831d15b212c401b87e500f900deaab85310a2e113c1dc879f019a00dc30d8641018602fc0f18097002e0de48a8944306ae199c2648437159d) (q (ReplayFast.packedGroup 6 0x29c59f4073819601cc0af8b0d018235cc58740c190f631ec08f8697018a2bf2039c0cb00e6057c17f80c1023e53ec8ff84c50e0a0604283867d2a4a41945c882a70345060606580c102be01cc11c811f045206b45868b0715be05a426b94f48183057c17f823903020304a2f884110864024806856f03b2141c5ee8ed9170503060af823901810606065800f027a1492060cb0d15fa2c1c14e80c082bf08e4065800f027a057c08f85c1030253d45a9418182be08dc18a816ba48a223a0afc239001e04f4095cb591676029c5a940738196003c09e85210a6208e40b580bd00e604ac128856305fe517c42090090add04ae0af8b0c817b08dc0c2940d258e4f2400b80bd03ae35ba039c5c10a42060429b888f112204ac804900d031201cc6718ed91a1d0626688810f19c906066398c69014e31ba0b5c13d095d04ae290888f20123ffc09583051675003e06584c71bf214c43ee816b0472143400781810a0e487c9ef8b4a830305ac11c850d29ea003c0b5888f201208e42868ed9243e2cec00780cb06220bb4802900904321c7c0c48180847312c40654227a01a07665a58073168d060616c86e5271105ae06584c702a3032c37a800f04d2416c1329389059208ec11c816b0ac2089a065cdf902a2032c562415f960e029c57e40cb8a4205440658b050c3a223c802815f11be2bf471a84bb160d057e0a88b050a060c344d4823d077d05460658df902a2025c0af8df903b205c4566415f9bf2054404b815f159a37e40b8415f82a237e404b80cb1bf22b6409e8a31087a14ec44a87b503020c4409e8df915b6003c99b947715950546065815102be0cd427b826317da1c143df433582a2057c17f82e3066a2df410d8b41046e0c5490f924515da2104361433582a219540afc0cb03b2057c25d88df16a64f7c59d415f83b2168c0af426385ea1e24375877909ca1ddc3ad9387114d076617a892a82a3148406582f502a20b8c17f81d90dd6237c32a8b7b1682517c42593df108243545bb837316d61c6c1bc83690e5e256a0ecc2ff0caa2df4a2f8841200a4b6c851823d1681054606581d916f62d4409e815104c614042bb4151827a290c18885210196003c0a8888f05a1076606582f503b20d0419a8b568683140c131813d0a060c344d4870523fe2cec9ef865e84c714846fc8531068210f429c88950f6a05140c0c6eb05ea0e143c686330c36060434982630b9e08dc11d875b09761cc21a0c2f5147a0cd63c687da83b3140c29080cb02be04f4188800f0c3a223c0a8d0052012086438f81d9031205449c4415f96b20c344d4933702531c148ff8b3a819737e40948ac50252032ca878a35027a2bfca7d8df5111e212c8fa8afc8253032c6fc815f15ba28c409e812882e3147c180839682bf032ca8785210a6e224480682ad05d605c43b592d70b02057c09e87030a4214dc4479009169e0c341ea881700ee199c057891916a5057ea8785210196057c15682eb066a0d4c3818a3c855b293409e822916b5057ea8785210a6e226c3dc8891201a032c0af85e5027a1bb45ad415faa1e148429b8891201a032c17580730bca04f43818b568197057c15685212a1e14dc447900901b2032c18689a91b021c148ff8afd021e0b4e25d850c82bf0ab4290950f0a6e226c3dc8891201a223c80480d901961bb40af835316b6050c5a8893505d62d3c40b85410cf611341dc80af240a14320afc2ad0a42543c29b889b0f721bb4447900901b20b4c28684c31db20c440af823724890b4e06c84bb01950ab606c80cb1bf22b74562810306a604a62b68acc8197543c00780cb06220b4c2908537111e0ab40948b93243e0bac183d03f169104a600780cb05a61484a878537111e4014448831128ee0ec420592a302510ab6a8782d30a4214dc448900d001e2c3c5828b0d0d9e496c156934d015e42fc20542d39bf22b1456e8ad315b60bac31a40cbaa1e0b4c29085371122226c80687b9060e1bb40658b5a860f148457f94fb161e2c144a98b0c85a737e428f8ad315b62b743308acc85a314ec29b843d017d088e4798b04835b141c58741a98a420cd20cdc4b10a1905de0d481ce825318fc5a040cb95fe05c40658b508183147476c810f0fd60a1c44084dd2331029e182810f122e13540f74083821e0a1a02bc7c3082900d601a80831d4900d601a8e0b1ead00d60d684411eb1003e26d80351bf214c40a2831100ae31ec37a8515098a416c34582652712124430482d30476166427684f50ac2003c838841d085214ec447814904322b3a02bc5311bf2051401a812900ae173c3049481075a0e941d584b9078a432401a84db0a3e0c4417a832f2a9a088c33c82d1271248f436491e917da00cc29b88930f621c2c39e40578a620ffc26883071bf204a47af88c500ae147c20a8537111e0dcc5294057806a14c46fc814502520ffc1838f5f118a134402b80bf09c214842ad4057806a0c4426d82f5065e029c87283071ebe2314657853109a210f40a4853b112a1f5c3da80570a9e16847b940578a564394462875d0a2e0da41dc817709fe002401e84a108da4f740cd85610c3644ec1a08693018202bc02b44e1817e14dc44783730ab50ffe18384db0a6237e40a2812906220bd425c872b0a62051419783ff0cf210a41d184e10aae125ca144129860e147c576861d111e) (ReplayFast.packedGroup 6 0x14ec447900525ea199c1868b57051a108497b8b53162a23bc0d18b5925e60eda11cc2370a76226c3dc80e905c2548404b848b158908de0078b290a76226c3dc80e9001e14d4564421b8e922b0a101d01d062a45b400b41b1a112292a074c13701d206c409a84b101a906c609b81b1040603a411c84c5297d080e10181b11606141409b800f15f6260c57f4203826e080c0d8800f043608dc5a78b590a0a1c2c5e58df9162908de5fd81270915086e596897b165106c611b823b043603a40d88439047b131458041b1801e2bec07481b117f62c346e88069161d08de09b823b043608f411b843901d215445fd8203098a2d9a11ec203043608f429d888f200a4f440f1426397f606245a4423d86023b3211dc137047304d4074800f098e088a11bd3d1019108a65248a3514820aac51b421b826e04d4074800f098e088c10d843d045237e429d909d03c508a6007821106021474171945f12aa210480292891bf22c8a111cc311471086e59a8b8f17f62d5a108cafb17f62c32101c4c701d1078e2ca8b58825f2c1c0978b8483b3349c5fd8d2a836304dc57f41a58e962c3a074c1a5026a003c5978b0514860b9c28f81b10a5a04dc5a885730602517c4208847200a1f5c20d86671bf22c6c4aa8b7b089a45d422480af16be10e424580e90e1e543a0d8c1a5036204dc5a841b1834a2ddc28f813514862c140078b2f0ae60c040c4945f16822104802881b133a106c3828667051e05f46fc8b1b204e072c29e8b7a834b37e40d281b1026e46cc58a8aff015e072c28f830b0a0614dc5e5888f0e0a206ca1041b1834a06c409b8b3b0a064cdc0ebc4bb16b106c60d28df9026a04dc2818b3b01aa27142e241a58a3e37e406483010a06154a0d1ce351675062671a8329052d06065c8843d1499050e21c842b14ad04ae38b864a825310f40698aca821f060485440cba54604a485140a79692024e08781a480ff18b421884f90a65003e05385030a0201fc0498245001e00bc28e80c90032032c26381e2819715dc6468789019603ce566875315b1032e2638bb0814f0914007802f0a3a14dc448900d111e401406580a700fe032400c8bcb1c6a1c1456e81b115961b241aa40cb80fe0914049800f019200640c480f2814f01fc122812a80ff029c049862500fe029c122800f003200bc065851d0a6e224444d900d0f721f8c5ad814305d605ae274863100ed032e00780cb061e08dc122802f0a3a05ac29b40cb848a003c00c8309005e21940f7810f027a28ea03fc07f0196029c122800f00320c24017851d15fe53ec85b40cb846e0914049800f005e0bb43778223061e08dc0b5407f814e09140078019005e01fc184851d03de14dc087889b18da4294634407f848a003c00c8309005e04f403f40a781260914007802f0a3a006405380cb0a02140c64687890346075c08f85a30ea602fa0ebc093048a003c01784c70c1d068e582811f27be2bf2065c0a7012609140078019061200bc065861504c6237c382860f1a9a1efc0878b3a8197032c0538245001e00bc0d1801883ab409c69441a38a3a14dc44d87b90fc601f45ab40cb848a003c00c80930196062613187051795032e122800f003201f458540a7827a024c31984170dd60bd4122800f003200bc95580bc8127024c122800f01922b6c122800f005e006406480a70126155414540a7814e14140658c7b0c36024c122800f019214c456d8ad1098a19145678ad9086e174c29d8181914a1a4a095c00f01922b12053c245001e032404980cb023e00bc28e8537111e40142df40938256024c0538245001e006401785c10cfa06240d6412b848a003c017851d0a6e226c3dc80190126029c09587e316b624d40ea8b5882572c3c8458afe81270914053800f005e0064049867d027a105493e87ef11d250ba049c13d0125029e12280cb030231ec30d811f0dea0bd400780190612047401784930256029c0e587e305c60ac4420883302ae4f32053cafd014e2c320c0c13d048a032c455811f001e00640178181082a49f43f788e908a50606184849310ca07bc03e8abc8197091400780c9005e1474065818115a62b6c562899915b90606065950f0302091400780190612032c017858517262aa45ac4181827a032ca878245001e0064065802f0a3a0df20afc89b0f721f8c56640cb848a003c01780c9019600645698adb11e6060444740cb848a003c01780190196057c28185a305be2c140c4c7e310820606802942e82bf0914007802f01960064184851d0a6e226c3dc815f0fc605b62c28b5882bf0914007802f00320c242c28b0c82a31f8c86e816c819704f406540c1818207bc08785851691032e122800f0032024c5f684151aa602d41014093848a003c00c88650125030626a850305be245c5a040bd861207bc432810f147501fe43281ef021e29ba007c0cb098e003c0658df900fe2b1456d82e3017a35cc56e40bd95b6047c10d8aca80ff003c6fc807f027a2b3203fc00f1bf208e40a8850d159a003c6fc855515ba2b6c3859357066e1522039cadd15b225cc518400f8196131c065800f02be01cc0608aa9017a08dc963811f01b214845c98af7054e0ab403f82772a3610a405784e301ed0306060823903022aa40af418197262d2c0538b868183057c039800f019604f429884b1042208a428289ad024e))))) (q (q (q (ReplayFast.packedGroup 6 0xadc1c9802b03dd05c6369846501fe11fa0b5c53109a1057e29087ae82bb10c418c90d482af14844b9862f12d5024628f809082a30a94402412f854a096a092c159021b0a940dc40ef911e1872021c3b9008502ee3a588f281230c044654025804a03a484a4025812202ec5a7850501d22b3401280af263502ee05d845d01d20244566800f16522bfc1738025015e205c3f487ef1026403447492f50cce031c58a810d15ce03bc2e08b5b20861dac89b8b590c362d4411b91fa81df03bc3e8410d83960b9c0ac928d03d2021c30d87d123f62d6c89b8b50817703a40488acd15fe00945ab80af102e1fb440f80c712fe2c52048c0bb012103ee3dc8518812303a40b880e9212a02ec04840f3969644dc5a040bb8a42009405782ff025a4024420800f28de14d2048c0250122031c0ab82388123147c0748025158a03cc0638ac6804b03a429880250289018611782bd1db1009605d8061004a02445a78505061a131c5ac858509622d4a05dc0e9004a2b32030c0e901220494012819d159a117428f800f16522bfc58a82e7061212c45a993df167602ec5ac81e30b0a239c2e08499103e1f441b584e308420184333817d295102ee1e18dd116b617040b540b7898e2c32022c4c716e5009604884c5024a01140128091016e02ec28289390a0a003c5958afb0856198a05dc45705522c0c58c80bb0fc6210480292f50cce12c42108ffd12c902de02280e9004a02dc1188acf158a2b1c215815f2ae102de0748ad0808b02442628044813b2dd46b98b72808b04940488457017219ec21084b11ff9009604884c5024a02440ce81df0962148408e83010a26003c012807b016e0f344db8b85160e2cc44a8812f0fa20a0415181cb1686021c2718841050e1c6439b8151008a0274337866d046605744cb87e0816f003c1088521023a0b8c0e587e31082210c8049005029620cc4098fff025a4bd44ce942f01f61ae4212810d016e19bc33689bb166d01ee155808c804b0494048819d03be12c4180845d0a260f0c0078dd1004a07d403d811d001e2e1c1b88b07166242e40e587e30ed2210442188331026092c212407ba7be1c0c28381ad1696072c3f18841041e2594333807a83eb148457c8b1d164a141c0b541df833a049404881578a2603a40078ac9158a2b1c17081cb0fc621044219005102612c44ce842515aa1c2c0ab815915b64b44561419d824a024422e80b90cf6242441b8420824b04940ef809116ae2c5401088e910e6067429d412583be2d5c0fa8521024a2d3c0488aff047a131c5ac423d8a0a01fc99b8ae7217e2cea092c00f03be2ca457f82e716ae04942f48b5a824b02440ef8b570eba04940cec4370aa104960ef8091001e14ec4479005089e04940ce8b53217e068a0fac1df03e9086e2828b7083bf077c048800f047a086c2828b2d051a14ec26283488437086c11ec0e902e305c4118c50515a1077e04880d9001e144c11e8277023a148417f827b164225845858b3503960b8ca2f88411086402441988131ffe04b4118804f016e10940ad824902b2091c0ef8e7484f70bfc13d82e1051a0c9429d8841086e401497b8b17095a131c155cb1d17f62c8a13bc0e9047a05c42698ac501e62b1a11ec09104ee086c11e850717221d740078b35024a2e0c5fd8251898e2e3a11ec27b04a20a3429d843704790a36170837484a309ec128853b05fe517c4208437085240144ce92f50e0a199c8ba8919084213145b08c1b283a40d459e427b85fe003c29a884110924014439853b086e2cac25684c716624a2459b421b8a4214dc44d87b91272086a13bc09101d209dc2628ace84ef03a413b843715b109de074853b11361ee487e8ac4847708dc07b41f581d22b320cecaff033a2ca2041c2950105027608e827b106608c408b409183ea02745f680e9001e2d3c5948aff126a2b34173811d0a4214dc448881304762c540e5830903de4d3402780b70b564fac337866d046608c44dd81e90122079a11dc1f5013a2fb40748acd0a4214dc4479005201208ec13b830d07aa199c8fa84a8847702745f680e903ea2b345ab823b051701f458a423b83ea02745f68521169e2bfc11d8ae70a6e223c802900904ef1c7c0c282699676068c96d824f83ae2d4a11dc4310c5a14dc44a87b500fe2d6434984cf0bae2d3210dc2ff001e517c57d41f583ea02745f68939043507d604e8bed02e106766818ae6813b03a40fa809d0b46147c29b888f200a067456692f5061a199c2d18b510b1624645ad8b53057605b20cec00f1651027604e81f5043608e417f85311272140ca878b05033a210414b8bd90e921f8c5a082df0c0e0abc12e419d8c9a10a480292f50cce0aec48c8421033a0fc211bd2d10bf610020b8c0e902e107d604e80e9046e07d4566830d0b462d5c146843716a62d342c284cf16b107d611c8521085224e428180bf160a10dc3768b5f108207d42678b7717f60b7a11cc0e9012e05c211bc00f1652086e074800f165e2bec32a8ac8813b03a411c853b111e401411b821b0a3e2b3497a8667001e14ec44987b108ba2d444b78b5b0c9a08ec07b86ad0d5e02742e787590be62d640bd86d30e8a3d1c1278f1a84772bfc22e83f918c22b9a10dc53b11361ee417095210a76226c3dc829701d2086c5628acb0fc642fc563423981d2113c11c85a3159a) (q (ReplayFast.packedGroup 6 0x543c5be8b2f02be2dfa027cd5317da1e441788b7d16d60c342198f850e1a44d45a0402b81d2009401a800315a600ec01580bf05be10f44778b77097210f44778b7728622c6c2908b5f05a2223c44a900506e621a496d836b168207b408c8aec80572dec21e806f0a763e545be8b1b111e2254386870b10d22d045bb91d308260dcc576821116bd000e01a81e301d2000c5218ad32a1e2dfc4a481570872133c5af4003806a0094074876305e200ec0018d5322022b4c5f68b6b06be0f4a001c4bb004a00d401d80e915a6003c59785210ec60b444478b7b16ee183ca18802b12ca0f4c5b58191000500ee01a81e3148500d601a84b90076078c286800f00c603a4027807f01761474081407f8a1a140c59c8add11e62194097888e809f1474007804f01762932027ca9113322a3a01dc03b006a078c03f80a7004a354c05487910a06219405e8b1906a2013a05ec2f11255029e0f1803b014e1ccc0fa40a783c600d42678a4a80ff078c01a803b00fe00946a980a90f220e0428180e9017a53dc6bf80a70da612e4568890f15aa147423186711da23bd476a8e7110f20d2c07f82a500920ed43d340a781d2022e2678ada80ff00946a9879105e2140c074800f00fe28e4432892b011901fe054800f14a253dc5e0804f88a210cc77c403b80c600d4074803b15b214845c7861d111e40145f28413170500ee00780e9004a018c01d807f0a0610f409485210a72223c448881310fa029c0b890052012047421e82e7061a3e5436f80d31b02205c5f2814b0e0e1c24334804f0162045c3f087a5132e022c4e040a78076140c094806f087a148429c80631646223c01a841323ea029a094c03b001e03a4012806300fe140c56d81290d1e2b1a094c503087a1b4c28f90a90252223c44990050f62269c08c8ac280ff2cd42818ac9166e01fc037808c80ff01fc571933723a62c9a03fc43d0a4214e444987b1112a1ed444782f100fe4a0c596861b12b61b248fa8de5164d00ee0f18063017a00d452585210c3a223c802803b17ca291205ec1e301d228c2031c4cf006900ee209888e806b00d4074803b00c62d9c9788acf0a42254c5b4406380c600d401d850303c610e405e852109fa14cc447810312de04be59291f503bd040e0078b3913322cda05ec0e915ba059456d406582062b72031c03b006a078c07481a9146100ee01a850303c60094074803b147e018c6a982f1159e24ac0ae4063801e03a45958a3f004a140c5b38acf16ca1b4c290843d0a66224443e8171087a14842998891104e223c8029009017a0c4449e82e7102e428c97a80d3016202cc2d687070cd22cf44dd924523a608b40978ae880770094178803503c603a403187911aa602a410781f5045208cc21c85030a4214cc448887d111e402444a811d006a0094007822705ce05ac249830d102e36041e580b1016605c406981170fc21e940ad8101068e019401d4233815206c43628b72845353dc3628ad0844f2cdc99b9135164d083e6a987910aca0d820fac00f004a28e43c882f114960d3430f91351475043e0ac82a51ead018e0fa8503087200d401280e9001e083c08e852109fa14cc4478891112a402443e822705ce05ac249830d102e36041e580b10166043c5c78b2102e2034c08b8b470fc2474c3d28af302b6040403183470077022c01d410f8872140c2908533111e401497a90a30b5a402440b80b305ce224408e830d07963604249889510d213f40128669021e08a4591410f8a0614cc448887d02e2034c38385d3022e043c3f08627132d08a6188843906e60dac0f68af523a60c1a113c4390a4214cc44a8869111e401427e8b35166e02340698be5164e2cc48e9837315c608461b581ec841f2b2421c850315b62b6428f807d0252174c2998ac7111e224c80287b1023217441528ac283eb00d40f180e9001e140c28f8a310a6e224c3d88a391496292499b807d0ba628ec51b85d123a60a94519415d962e52fc31740bd80de2c5a01ac03503c602f40ae82d283df162c56e41b7967228e45958927159210e40ab415d83c600d405e88f31122403444790090a06078c074800f04ae3b640ae80bb01e6293443291f51649057659c8a39124e0bac2a040bd89760094178892b0f2a140c07491350a3e14dc447900500e602f443281b6817b291405e8a3680e7166c56a4035804a140c0f180e902ba00d428f853700e6224480691370bca0b6c329831105ce140c29b8073111e22442c58a4d05b6194c8fa903f044d07b603385d7073500d6012878d05e2057428181e301d212ec94d832f0a3e0c440fa803503de07b40e341ef804a14c4178878d065e0c4400790db03d617d42f5817b000600f422f8241045107ae0f581c4806b147c29b888f200a003ca4881ef0eae00d457784811586219457041f5947e2d945679431162d07be298877903de145c4f441ef8ef23c0c28b845e83db1e3429885eb0eae000c22f89e91e0507ae8dd83e882bb078c0ae84bb001e143428e81e98c2628e20aec0250f1a0bc428181e301d2003c25d929b065e0c44046815d14a22f1c1e08bc283c704f401241df96fe2d2c3a38b9283732bcc57b816f15d106765c38b4b01262dfa053cb7d014e2e120aecb2f1662024c593402b8a0a148429b88950f6a224440982e70866023c31681ed067a05740f58693105e) (ReplayFast.packedGroup 6 0xb8405384310a3e253409a8ac6814f000c11a813515a102760018135016e07444578ad10a3e435444d848501f501be05382ff00de02745548b90813b2cd4001823516e2141404e802f018216145c740c196e2027401793df11be2d1a04ec505000600745a393df170612ec2b3406f814e01bc04e850508620304247808c8183148486a8891201a30a4447850500064024778856f09760eea04ec06f014e02745548b38813b01bc05380c1011a000c17f810d098e027404f908f067e186c4b48af717260a9c3fb410daa1e01f2060c0c100060274081c09f018e034e22780f68183000c13980c10206034ca87863d2a35040e001842901ea051c5ba40f5818e19ca069c0030a4214e4042866701a607ec4258b3e81a7031c0e8809f089e40ac97c40c185fe148424984c72a1e309c0ce406f814e034c03780a5011901be053852101a6435444790050a0a10c4a6680af000615e40378b2701824b6c59b40c1a012000c2bc8b271db212ec598406f8006141421894cd015e15e429090d5111e0bdc17f853100de03d43cf887b0182013c081894702c622e412f41038a4243544479005201210c42828f950e3e13ac4d540f58006074410c82c9112d034e0018235165a034c046802f00424f7c4748b3f10e6047c4798b6a81a7000c00e8b3f27be2db42588bed09765372053c13515b22b24053802f0032147417e80d30aaa309c56e40d3814e00640018235014a2b42053c0a7016f051c56e40a780060744457801d15a208c456584311ff61c3438b8adb09762b5204dc88f1122401480681a328d612145ad4095889a0b3a012c52f004901fe22e835a80df026c1b240638246195a02bc08d190900d60ee8034805f09140174019848a0062027c09503a500ce17b8da6804b04842354003806a03a4001804f03c600cc562852100ae0094587800f15f628d421985391122403482180b6806700d40278b02804b00d40128003009e03a46c381e3158a018c21480330f2203d420c8a73087231d2019c30d00ae27a401984ad0b0a2c1a031c035004a000c0748ac51b0e12c458388ef1619015e2828b02809f00d4074800f158a2bec290804f035a2c3c03187af1619013e01a8025000603a45628d871aa62c3458581e3146a10f425888ef160d00ee59181db163900d600184c503c6000c00780350ec600ec595806316ce1d540cd403b806a141c3b181e300761484074800f00c614dc448900d009e10e40db904312ce055a027ca392086292a01ac04f03c6009401a8a3f16d21e446a980a916ba023c7774035809e078c01d8063006a015c5268b93087214ec4479009200a214459292db23a62d2a02bc02500060bc43c88d530a2a1de497e86e102aa179c0e285cb07b500d6031800f03c600d459c8a4d17262bdc21c853b02b22254406810c806b013c0f18025001e354c02b8439006a2b8c5968067011e20ba01ac0570872000c28a802505e21e443bc86c91aa6003ca48803b00de14ec05e888f112640243d88851006a2b82037c0a915ea06c435f4057804a1e4400782f1292228e4525810f1465013e0f1803b0a42013c037804f0a0e1d8c0f1803b0a42000c007816f03d2292421c8539112240348218250809f009402781e30076000c007805716562d9451f8b6905ce361c5b39431162e0c448e982151679015e012804f03c600ec001806300fe015c52681810a76223c8048851164a009418885310f321f6c161821880af015c52484390a76223c804900510a22c8496d91d3168d015e21b853b111e4014178852111de409c05380570fb5029e2588b1c80ff2e3c5c982f1149650c459187db23a62d249ef8057896219e2027c1e30076148402b804f00df2d944b98a3e80af0094001800f009e2cac5748b6516d2361c17885150c122d9c96e92fe809f078c01d8521004a000c074800f014e018c30480d3009e040c02b8a3303722bcc0378537087a0bc428a85d315c2223c44a87b50d26186c3be86c923ea01fa081c1590bb20a947aa404f971e013c57a40d38a62436c9728173223205d492480090ab25224258837f13d2117c4e340a783c600ec29080250006003c59a81e9086e361c59b853b111e40142588be5166101fe30f8ae480cb199c33a404f8bae410201dc003098a03a4567800f01d22b24032807f009e009401d81e3000603a417887911aa6145419780a929f2050c3bc92fd1df2123435181ea80ff019400780e9159201fc027c55515ba410c02788da80ff078c01d802501d2003c17887911aa6524405494f91db60564561406581d22b6c031c4c70005013e0748555093500ee00184c503c603a4032802501d2000c5678ad9007610dc6c38adb0a76223c802851f25b6409c5658119158d00ee07481e300ca009400180e9001e361c17885150c124b745648adb25fe2b0a015d009023a0c3440b81771065000e0158003160900ae001802b009e00ec2908503034a14da027c04f004a078c0158003017a140c51a886515f1013e027802b0a42140c00181e300c62c2c29b88930f622c3436989a7146a2b7c0378af923a60efa031c0030075013e0158003009e00ec0f185210a0628d458588ed161d013e012813d0006140c015878d05e228d4585806f0fb62be201dc00f15f500d615294d8805703a45628003800600d401280e9001e2b4c01d802b009e))) (q (ReplayFast.packedGroup 6 0x640898019061200bc00782f300764f7c20a858500d728ec8d28a4a807700bc00c8521204e23a443988f3148500ae03b8b21019a01ac03b802b00760f0c0408035087a4f7c186808d0a42047429c8f850fbe1cb4850888f016219a48048d81092a20e441281cf164a2c4c58a82e9061e13ca01dc03b00d601dc015843d11de000c9168b22807701ac03b802b007601f60468b2501762c6a01dc25d000610f4186808d0a421cb42498b15003e00ea03bc02b00d621443f788e9286201dc28380bf00f3000c1598453245a2e4203bc86500d728dc524841500f900ae290811d020e01ac03c808d084e00ac3b1850705d2143429c8891201a1da43b586d50d960c347c290a1079616b43068077132e25c4255402b9632041c58e88c7111e40246c08427061a14143ef90a11f0a16b43888495016202cc046810901de00ac59241098a0a24e2015c505061a16140158d87164500ae01a811d0a0a1484463888f10f20ecc8048d810212224443e808d1636248401540ef806a14141868585193a131c08e85050a42231c4478879076640246c08109112221f404689d5192e00ae0d5847d0ce204041268255005501e608388510fde23a4804888f016a15c429094311aae34bc38588f31a6a131c0ea406b946e047c091806b023201e403e80ee80d714840948a8900d62ac2094c505014a24e45464123957e0294559411f820e291408f842711dd047e20a8309020e1614522411995462a7c0528a788207040c5524117843653d2089c851087a41a2087cacd147a15c45a7410d898e2d42085c10701aa23cc29c8aa108663402083c01b0005040e684857117b503ee0e882ef208e22642af40ef96e22924590857115b1033615980028197141c43240c583060a3a05cc5fb27c102de448887d08f60d142ba83ef0b3a2d32053c5170a5e02768d684f08067268436e89750c9e43dc165803307de4f6a04dc12b1355022e104808a80c30474030408b845e0c141414085959a2fec56d407b80f62c52035c2e112a901a6804900512ca205c34292f480bf0c34804900512ca04b497a8ffd0cfd00de06381d108ae4c5433d806a803b04f401b805f16b2133c09e805f026a2b34186803716b2000c00e808508ae2d3403f8b4f08561f7c85080af0cce108403480b904162c52034c4bb1ff9017e001801d006e021409e853100be01a422b867b018e0f5c07b8315094649442fe82370b3d021628080c5010501a602f801d08ae000c09e803700d2133c2988b23010a2e4c3cd90b928d2186c35786670b9a4bd2042c26112722cda034c05f006e04d4045405f8006007401b807f0106115c03481d10cf602e4063931508420b2402f8ffd01ee4c040a74083aa362fb41b6812680d301a4001801d00fe00dc09a808501060274001801d00fe115c49c870305ca408459c842b014e131ca0f8b7e810b01fc22b8b6716e62c8c21594cd010a427c057866705c20b94210820b166e2e4c0e690d280d3000c00e807f006e04d456d808300d22b72035c31509464b440b1823a80d304d45678ad1085601a201bc13d026a00740018457006e147c566830d013616140358b530d7a477a04dc50501361702035c0370e6604f45a68135159a0c3400e8457000614c42c2934d07aa2d4c05786670962167c8f78b5121362d3c1a2842b1f0500de00e8457000600dc0358501016e03d4062c651053502de17f852100060b841518bfb229202bc33980b680d700dc17f806b018a007400185850196494401784690c81032e290801d08ae2cc425886bd01de2cba062c0cd006f01ac09a801d000600dc065406b803a000c03580c501ea01fe328908f00fd03d6282951b04d62fb2062c45700062fec05b8651211e15fa05bc0b717d901ae001801d026a01ac22b80cd01ea081c0e8867b0172031c98a8421062a3ff4251819f0df2031430140f58006007409a806b019a0bfc00185851ae600bc5958b31167237d44d48235111e2254a5d8b2d09620dcc43487390856041c59740cd85fe1484451406b959e0c046b98add046a08c45688585266e10ac565806b08ee00bc5644037806e08c2065c3010b0a12e456a4037806e025a060c2e1257d029e2638112813b546c0fd870315a1020e00e800305ee193c3c4897502161dda00ec13d003901be36486d30efa14545a8401d803a01bc09a8acd0a422d5c00180830b822d6c4b88b4f089e027c04e828a8107000c0418b15014a026e11a8b4e8107000c29081d1115e2d3c282843121aa3e544478ef101362cec5a9870d03ad0076001806f165204d4566852116ae00742e080c1014e2d3c86a888f200a3bc40658082814f01bc5ab8b29003a170405380c180fa0232053c44f01ea000a04ec0c701ed00760378135159a14845ab80030a62121c5a780a521aa2c54447801d200a09a2041c1a3049d01be041813515b201bc04e8b910a0e24e204ec083026a2b6403780031272141411a8b70810701bc170809d0a4224e42838083014e255459240a7800601bc04e89390106040ca8d408380de027449c82e10006020c2828521046a029a041c00303a222bc5f685050a420b842428b3f010602de25889ac814f255458c409d813a029c09a8554814f02740018135046a08c204ec06f013a000c0538135158e2b7417e816712d24df4568861b0dae0332053c06f013a) (q (ReplayFast.packedGroup 6 0x2d448fa813715a5018e00c858b16b647d409b81ee80ab015403e803300f6062400c8a3b1682140c03c8063168d01ee28f808300f6223a041c8f316a2290c6a982d080f7006400181d1092640140d18311043201ea03ec03300320154249803505e2000c0e8801f205a196499a89cd12be45f416a86fe80ab00640838bed00aa143428e8537111e2244802900d1c6a000c03e82e1060202441ea82a10cce02043c080f281032bb405d8af680fb01545f681070a1a147429b8891111e401471a900d010201f40794081820e14345a880bb16b501f6806801923ea04dc12b405597da147c29b889b0f720154032c2e126bd018e00182b904c501565f6851f0a6e223c80280331c6a01f45f6851f0a6e00cc02a888f200a000c00c831503a2018c27382cd05721eb45ac803d00ca21d202acbed0a3e14dc44790051c6a015403ecb3b0032000c0e88bed0a3e14dc447831104324014083807b826e01ca02ac03517da147c29b88930f62223c8028019000604dc94d91f515a6006456c8adb10ea1b4c33389a70f022b0a01ac689003100ae3338020804b1c2c0a840218c9e090c0e887811399006601980210032009424984c700f500660198019026e000c012807d0926009412e802b004a00640648b15010201ea015c0210056015401a8019004a03a402280c901062c94590850700f1020e0128b14806b00940dd803480ab0154012825d0032032458a80798a3e0c043964055804a2c8201ac51f004a00640648b1506021cb45904033803a0332015c025003a28da012c021004a0364185851f0032032401a8003056600ac28380bb0d1e00cc01d89f318fa170c82a8841085210e421986cb0daa186c38a90050f0a19b431c88ad0f46250c49e9237129100ce01280190192036400182b300561d545ac80bb021900ae06c800300360acc00c852f0616147c064802b00660b844aa803b17f62104424900510e61e14479866700aa11341bb8efb07ee2e4c068893f23d5015603c8b7a806700ac001801900660ddc5ad4033800600cc02285c10d1e3452022c531040900ce2d1868f16ad00ae06c800300360acc28f8019019200ac170895500762fec4248873118e23cc0198083008a07640408d2c8067000c08b82b28057036400182b3061600ac5ab8033169e2d6c282836d02d900ce00c802b16ae036400182b30616147c2d1810b0b0a223c5ac90050f0638d43828b3b062e46cc38e80d122da0a3c14f889f033215642d18b4f16b62d44327878908c6268436480b6805702945a74025803214bc09080030066021402a809300561134328809506720fd477d8071004900ae00e80190192147c174802a810b0c2c00e8003056610542c280190a3e032402a82e112aa02145244033803a105400182b300320324019808d012601540c480971bea226c3dc8a3b018246cc9488a33113e0a7a04bc01d000630c41594093803a000c1598019019202ec521408d80320324174801d0a3e00ac08c40338616007400182b3082a161400c80c90066021600e84150006292c02a8a4d01031e24327897513421b741f785750bc61aa4214898280ab007451e4033803a147c00c80c902320b84015c9551491008609b8019803a008400c8ac680430064010802b0616141c00182b30b0a2b6c01989930b8a2b2a019c30b0a3a141c6138acc8057000c1598019004200ac5188033098e02042aa88c100aa0214564408186161614328853106f61914460833917922f6c2308be080670c2c04b858515b611bc56e402b80060acc00c8021006600ac1b68adc80570c2c015403380420064001830b056628c40408093111e401471a8033274a2b72019c003011a264c3ca803317ad02360468ac88127231c4798be2811b226c3dc946f1599020600c800306160acc015c2310b0a2b6a00cc0810a420084341800305660064046830d164a141c0498536803300ac00182b30102006401088510ae240243f7888f11d223d45f280cb00062dd432884c706723492035c651067100ae00182b301020084298802b011a2a143aa93df150602c453b402b80060064010802b0ca20ce400182b327be105400d85211476113429b805f111d00ae0108019010202cc015800305664f7c20a806b05d228ec4c980be80d7105400182b3061216149ef8a3905e601aa05fc703021d00ae20a800300560aca059c41500060acc184858527be14c45608a9d0163264c0a2409385d2148408e888f112240140a5900d0f0a1e0c27487690e2a1c4430686d51165020600c80210102033405880931182000a058c36d0005024e249807a8103000c00c852100420acc32788c106da01540408851016a40246ab888f0e1623d4049890105c22cda049c103067233fa040c2b311820db402a822280330064040807d0199020604080192a1e2192040ca371486006401080032a1e0acc01588f30126226c3dc8a4d211628ec4c98a3c80ef0ee429584fb289e054a00cc0210a620064017cd53028900665f680210a62000c1598077010200641868585005e2c8a040cbed10c901de0108a3700060acc5f6853100564e94017c78900660512015c3090b0a292a010c02b15b200bc0158ac7087a266c010403b85c2087a017ca31005700ac00c802f061200ec03b88510fde23a4944825110a2402444788f316f501de524803b8056) (ReplayFast.packedGroup 6 0x456755838b1f85043e09f8a4881a714440fb407580ea26f2060c0d3158a04e406040d38182034c2668b0c81a7034c57f810f15f604545fd8b06822b12d4060410f818212d40608b07021e04fc51a410f81a62bfc17f870b25124f7c6ab88eb15fa02d43dc8af902d21882069c1410181031e059808511ae018a061c50f237d027e18480b5078e49f2041c2d7058a00c430d81fd24c901fe386811480fb020c9f49431011101a617793ec80c302fc01b8063054602ca027c5910b2e1aca01bc01b0161005e09e80bf006e013c09a80170602001c09480b3021a2284293893102a2047a01bc04f026a005c003814f060204a4039810d114224ec0428457006e308c03d80a521162104034935102b5013e09e80bf027a001c027807d096200ca027c4bb0065000e001810e804b0ff427f4017809e005c09e8061097601fc00387a1019e0092027c0170972012e09e8060802f027c22783b9009e034c0618153009e027c069804b098a030c179800706ae22e400b84cf08e2534a025c09f05e6057402580412a29012e09e804f013e034c06180c705e6226445c801704be04d4911908f25220c6c025415d809e027c069844f01860ee40a9c3f309ca4fdc0a9415ba71e047a0abc2e52541054ea69801682a30bcca6d92aa829f04f405f414da26e02da09dc3910275000e0018342800f000c003414b80061e72078c00301e1051e001868c8287000c429413b8006111a002c003000904ce00189f6825f000c87a412d800631fa095c003145104a60018b8c824f000c22241238006323a08fc003168904760018cea8233000c67a4117800633b208ac0031a6d044e0018b80821f000c5ef410d80062b5a085c00317a104260018bc4820f000c5f741038006341207ac00318c903ce0018cd081df000c66a40e98006330a072c00318f103460018c0c819b000c60040cb800630aa064c003186503060018b08817f000c5aa40bb8006256205bc00316f102ce0018b8a8163000c52340a580062bc204bc003188d02560018c588127000c2214091800610fa046c003194d022e0018c9a8113000c65a408580062e22041c0031a8102063af8761004501f63cd802480f7000c58f406ba0ee241491140658822421a030c00300662d5202fc7170612018404582248067000c02f813f000e019466c8d3f05c20c04291813517e225540198cb7039247d4150884118b6517c3088c8280cb000c09f8b33027e017c09a806500060c041728b8115ae148c4aa8b1f018e07248fa82a1108204eca2f8b0880cb000c5c08ad718362d1202fc003027e001c5c68003027e2ccc001813f1712000c22b813f026a01ac0328b8115ae2de42918c1b226e133c5a2805f11a101e60018b6280e7000c5b740338006336401980e519ed01be034884080d7131c032c003027e018c5c580030111018e0018b3280ab0f8c919402b800600aa023c00318e249c46614045800651ea01ac003029a344c66182a5186500ce001941680571a34967402580061c8200ec2fb0039008629484fe803b0ba4190884f09b2078200dc003008d006614c81148023000c4c6400f9026177a001c0191bf2000c00e800f0032004484a4003803a009400c80030066006c01084e705de04dc25b910115920cec59b40218036009459480210ada2ce2010c01b16520c04019800300320ae459b85850a02140c07a8243165e00843648467164d009600d80350006006409b80250a0e28e459a89631591009600d8b390036009401a8d87166e28e459a843d0a76223c802801b00662f94015403580362ca41808a39166a10f4012853b0c0a223c171900515f62674159870b098e2cda015c1371591009600d8b2f0032006c2818a39166a10f400185311bf22b243f381448037007402a801b005600cc28e80190006074401a8311004a141c29b888f200a086471a8137159500960018019062204dc01240358066147401a850700ca14da01acb5b03122d2a015c0350036015400c8003026e00cc28e82ef03a24a4418a80250a0e0ba427487550a6e186c447904703fa40148fa803d15b619d44c9866715b21dfc875870515a202641014025803207445268add0432223c463853b11ea2dd40c0806b16d1006e02a80250056361c001801b003223040e88033062204dc0318045111e14ec47a89f5087a2d9432c8338808b0064802821900e500ae02a802500060bdc019801900560ae4327826316b201bc30f8b3a805700ac0198003008a27d429d8065911e226c80287b900ca068a015c0330a3e105429b888f200a19da010c2f70a2a0082012c0190006074417b801b00aa4a4401985150056361c4608c4b026e018c012902d0cb238243c08713217d009600182f7006600644fa853b111e225444991f50f6a1ec456c8adb046200941f293bd1585018e20a8a4b067628c2015c00305ee015428a80190056008681680450de21b840d080208057018c001803300aa145403d8bfb098e0c0417b8019024e01e41ea802b171d01ee00182f7006600645a785050866231c44790051bf22b341868be51f2a0edc5ac870503221ba409990a680c7147c20a8a3d05c2456202ac0552a1e147c29b8891201a223c802806301e638d4019406380aa543c00c80030066018c170830101220f5415086670f020202031d50f0a3e14dc447801900c6)))) (q (q (ReplayFast.packedGroup 6 0x5a414e8ae9243e2cf2034c05f16ca01e409c8acf027e28fca188b170a4e05045a6807725821c1438691ff1679017e03c8139159e05045a682ff00be2da494580c128be21048028be500d101de03c8141169a2cac5fd8069896a2d8202fc05f169a050403c405f80be12d403c405f96c241543858b67099a01e202bc6ad0109010e00f80370069009e1789134803f015c0218027026e04f402f8311007a023408681d1003e067c704811f017a1a0c3cc93df097619e202dc2ef2736471c2c680ba8087009c0e88137027a0c3c05882ef021a4fa40c8804300b604141ac80d680b706440e8830f05de01a407d809900b5010e02b8137027a009c0e8830f00be007c086821911a24fa40c78191010a010c3c68063025244dc174921b016e01cc94880fb01420b1c4e14043816202140e8830f27d206440cf82ef01e2382408283590c860f8487c866700e602cc21a8690804f04dc086804300ae1e443ca8137003e017c09e80b1061a009c03d80b518ee498c3f487ef0cce40344748063016604a41529289208611346ee86790a0201da021c13d01620214017d43100f5007e052801f00f600bc02b813d01620cac09b810d286202d40428d5724c61e54328844d0e0a021c333813111160ef2017c01f00ae04f4058813700be009c3c8808500f650c40864027821a01eca188c77010a1fa43ca900d00c602cc03f8128803f074400f8d6f281a061401382c6803f015c09e80b1065604dc02f82ef005e0234086860b017a1a0c056801f205a145c32c811900fa47b482393df030e19e41ce8042817b02143ca80b2815b04dc02b813d00be0cac08681d100c604a408f93df043219e446880a789620532046c1d101661e543c68085021a018c094807304322344a35407f9142410a02fc13d006d015e029800500a61a0c1779135000604dc06c801b005e043408f806301660ba4880807b00be12ec0894053827a02c201ec11f005e1ccc058801b007a050c341800300a61b4407489310a46006407740538e6600f405881430d06000c03080bf1262134c0d7403d826e00be39980b10036043408f8063010e0c34088822f0532428c6ab80bf11ca02d4416807b04fe0c4410a817d05ce4fa40604011966e2df436b8b92800704a4068808500060044017864f007a1e442738197023e02949a3807a808b018c17080be807b000c0528003010a03440948011003604cc06c802f0c9e00f40ff82cd1dbe34f45ca8f771ede0f3c046403d8266240c01e87ad032a524a01ec1330c9e0bdc69e803d03e248040bc94a1075215742ac87890e523c647be8f6f1ef611e403f402f80360364052802f004602a404480c10b4a3c8c52d9486805f030400d808901b202a43c882f1292202942d28062804703cc02980f4802302140688129000600446a993ba802319346a9801b026600bc008878908de17c413c8985057e0b0c18086dd00ae068447e80230bc61aa42148459014a0364022831f108e20343eb88411056047c03c806701d603b405780ad045603540be85c90e2e06d47d2827f03ca08bc07a40578266029403d811f02fe065c7ad4011803600646a9813300221cac7be402f9aa602fa001c12901a20214001802f27a2015a043c11f0e1a02ca03fc07f022d011602280be80af0484326851701b20ddc2978019089a0ee43e8831d014e46b4a2493251bd200fc53190e320ae51e41d0402f81a203640428129005e000e043812901a2036404293bb017a015c2fd802b098e02a404484bb099e083c8f090570292000c769405781a2021409480872776015c3c8931301130364064405781a20214094808727760bc43c8832f059602f406c864f0402240c87f8f7f0036015c78980b50216042414c810680af048c044829900ad021e06880d9010a04a409b801901aa006c0718073023e018c14a8bfb016600ac05480871dbd038e09b80be81a304a400380b08193021c0a980e481770f142ed408f8aba15f2045c74d0d361e62010c50f07720082029c063024a032400780bf014a056417388151032204c068880b1052219c41f87b7108602dc02980e304b1014e36686d90a1202940ac80bb011e040407f8479011601e4033842f27c60e640da83d101ce188c2db8053076a26f2092c00f017e02940ac82e70192205440988291086096c071c2b51c35034640a880b01a2131c05940d1814a049426280788193003c05f80a502b20b9c04781e7056e51bc4218847104e1f5c324891500f2022c26280b681171b4c26780b2801f4f5c1e181dd01b2006c0548133011e022c6b880c901d20bf40a2931f001d032606c81dd078602a404780d101921694791822081a30a84052408b81a2015c150808a801f018c0e5808f001e1f4c40e80e3041a069c05241538162023c039411d8b62465a043c08f018100ae3c48152803304d425a8037026e12ec09a84b500c212e42588df9005601e40588143023a02fc030802b00f602cc05b807300c60a041a28509085e0b84369884110860c4c00c84df0e0a047c043808f062e030417b864f0bb904763ae81350a5a04841dc844d06ee145c84391ad083d040e09a80b080571e6c01540a786ee029a046c103011a4e3c08e41538c9e25d44d086dd0aea0fbc3144115822a271c2a384bc82a312941cf9172829f421ca764115938e04541c883831d69) (q (ReplayFast.packedGroup 6 0x1d603a80b3006e018c368810d23a6030401b8063014a05640324061818201ec0e5806102260434186812f00ea02cc18780d7010201cc02b80b724b62344802881b1066428c106822d0525020603d930300a5015e067844d00ae06fa030c08100ea02cc385810d061a04f401b802700c604a417486d10d8e4a2445088e311ca40343d88060810304f4060807b039604341868527025e01d40598037004e018c09486c7251222844c0849911c61134333836b0316186c0714075861e264c48980c1058204f40588137099e42c4097810d00aa044c186808100f649f405a80748103264c060813d00aa04dc1878795179a018c33d80b900920cc40264075889a044c058800f0252035c060807b0396027c698866704263ed4071405582a602a402a406d9f123e440498e9a80d33b0c0498fde80cb0094791924926163a5c0d98f9e80c311343b3861b25c646ba02bd12726d501563ca8eee809b0564012403d807a02ca013c791004d012605291d30219011e757808d1d71010e7e78fdd01263b0201aceb7011a3afa016c69f010100a63858717185900960168f49004a00a41d183a71d063d147a1804d006a218c2d485e08053010c01440359d0600b44838f488053009401684b9099e13147418f471e923d040e381b3012a1ce439d8f531ea23d3c8dc884d23ba015a012c02d1e9200947a380891d0500962a5802d1e9200947a2809d1d0500966dc80291e8600941ec83df124a421c7fe802d0382186479e8f491e2e3c847a0912104e23d3c065914f02a20a3a014c02d1e92017c74140259d063c840168f49013a017c04480491e8a3d0c7a381611e2e3d3c01480f90af600941b180550d0e12d425d84a51dae3d2c7a88405080e169c39a86b71e9a3c04095860d00e900964928db90912120c2018024805b3a0c01a80651e8a00b47a383ad01263d0c78b8f4100d201847a78265008d01861d68757091a018403b803729be11749a940618eae4cd43329353000e083c030406980ca3d140168f47075a024c7a18f171e8200d484d81610912120c5d78f4f008f094c031403581b600b67a9854d00ca3d1404c80350bfe17b403483ab1e8600b402680851ea601b406f843500363c0402380c510ba413c06480cd0b06161c23a8f4b22be3d3a023cf53124a36e42d985af0b6e3d447a68f3d043a479c3cf8681050a185c023406d9ea601947a28099006a067c1d58f43005a0134036826d01621ef47a68007218a022c7a885b3018900d603480351dae038402180b11ea6001c3ac8086806b00d4021c54d1ea500d603480651e8a02647a9875900ca3d1425c84c51e423d040488035027a0cb433c8043092e3d442dd91c1238a3d3c4ad8146812301dc01b8087827a1e82034c0651e8a02641d58f430d0617f40348f01010e464442f886d01220f247a586a11ea5010e05480431e81021e2d785b71e9a409479e40698d06026402680df010e03447a588770d2a43147a685af018901961d280651d06039c0748f47015a01a47a1859122c212cc25f893f00120d9a074c54b00c9039e1d2806901ce1822034c065074a01a206dc54b1e8d01a60de84b51ff901960328f0101b63d1c0738f21074a3a0c07480ad01be0f0c7a1915d22c23c5c341819f00d1019606d8f4701ce3c841d289251b7201740328e83015a3d0c8ae859122c212241f68f170d06067c84d8ed70786038403440e9815e3d1c74180ad01be3d0c058920b007e03da06dc0e701b61a9c7a940db8b7a03a47a584071e020e9430480eb089e02c41dc89251b723a0c06d8ed707ce421c7fe81bc81d7117c0038017025903a64bc80e78eb23d4a072cec51fd202647f040e3a3420fdc210925909dd01be03787e281af0bac06040d3898e02da036c38100d903461c08126819b0e0419940c987020d3a062c38106dd02461c0809080bf0e4c02f406780ce017a05ec42f00bd02ee21d805e815b0e4402f40a1871e017a04ec38d00bd02661c5805e812f0e2402f4093870e017a046c38300bd02261ca805e80d70eac0354087805a04ea028c05102390206069807680ff02042b4407d8a1602da035c4c121350106087808480030004020910d073e01aa032c5bd00ca0dfa03cc42d00bd01de003803680d3024c3e0917a809f013c1b3405980c602fc5fd80b280470ebc011404786560cb416e402ba516116c326936b0f1e261428885290139003e3b18683001e1334001400f899a4a6c0074023822a017a007c007028a237c011864f000e193431d8647062e031438e8155031a4b9400740238f12237c02c929b0d5617ec0158f230046011c003800e808f178c2f780590f1226149f786dd0586064a011c0590f121154357400f815202c40448ed70046011c76f82a1019a003c04b40598f121d8c3418069099a001c00188df00b217e42fd86950f0e4a6c03c802b00ed01e602c87890eae261203bc0b11e46426c054808900463b847728ee91dae0f240238edf0542025a02cc78900d21acc3b18683099a000c323863b0306193c326800700d21e243ad86dd016202a4044826f02363b8c7768ee71dba3b9476f80590712230a034c0690dba1b9c1f740698d321e243b186831dfa1e2c0038003081a46cc0a2405f80f2017c2668b6680bf01e409f8a3f02822d3402f8b6500ee04e45679431162e01a447587b9064e) (ReplayFast.packedGroup 6 0x171c02640178072016c01984230079004e03080690151003e39980590066014401c805b006e004c0158ffd00c616f44708009005a00d448186c100aa005c147800e805b018428d802d02f64602007c5cf0e6603740074017807200d4009805900b600dc019802b00c616f4360803f1ffa015c06a80510e660fec7da8727047e0a243bc92ab05f2005c0f98a8a802f173c00b40638026016401c805b006e00cc0158ffd00a2012439980630b8e023c1fd872720d615ac03f840f0d6100fe00980590072016c01b80330056011c02b8035007e00e439980ab00c7016402380391ffa1ccc026c28f0136011201fc0d522e21c2c7f98fd7015a3b2a015c0192136018a009c051009200cc02a8057006e00e401a805900b6004c03280670032002c10b8062802700ac06a8733007e537c1bf80130012453c03680a30ca2000a01fc03f22a2000c3288de906fe23842e38408807f01c47fe8733001a41ac395870b1cd100b60168074801b013401f83eb255201dc0068009029d0216012801e80fb02b40508ec8808301047f58ec701323f8a03bc3dd2995017e0198062803701dc00d805f01123cca005c67b0015018e042807d00c6026476440859fda3f7c04e8ec281030d74020849f00c7025c03e402f805e018c04680ad1d21018e74780991f01014e0268053237d00fe0318021007e0d9c2ae85590ee211ca023c05b00720d8a020c0411d7202247ee40438086011c05680991f8d01f67f280891d7501ee01c804b0e4d01e62dc800480ef39fc73d80a11d01003e5268a43147628c452586cf0e1a003c9514001838a00040e340038186000a03ad053000501ce8de800280d701ac001402b8056000a037d29d00050086010800280db2654001406992fa000a033c5b5000501963a8800280c7215c0014061a516000a02dc4c100050166265800280af050400140558272000a029c44b000501462a28002809b143c001404b899a000a024c53f0005011602280491d820284763404980be02b47f540459fa63abc0448fce8083025c04e8ec0807b238400c40378a96000a012c025006e290201dd06f0005001630480050c0100e625a8002806f01e40128a48806b04fc00140318c12001481d4019803200c2013c4550005009605d80bd16e1001601385f3006600d42fb858f0b22164c002859100d900160cf8407080a00dc7fe8f8907fa01c40128e0100763a6c01c87fb0522150c796800526a900de0cf8f891eca00f401b8faa807b200483a803b804a16247d640378b6201449018efe806b00cc7bf40278066009c7cd40338a9a000a017c02f1f0500c60348fd0805f3a4c0498f8a804f009c2f985f7005e2dc405e8040805f16342c884290be6009c0618084804f000c2fb8079017610a409f8a410b221634061401f9fa23b0c02f8fec803b007c00e80ad01423a8a00fcfb11d42017c7db401d9d3a02247d9401b9e6e02b479a40198032023404c8eb080333aec0568fc8800f001c7ed8ebf01263f3200bc70b2512003e92a873c800f001c7e280991d59001e05680348007000c00380170181000e058801b00c6000c0078129008a02fc00380c1029600740868f7900f6087c421900d226e02dc00c8113098e0162007c0030162006c02280bf003a043400c811300b2148c007808512aa37e403d401d8006466a003c00700c600dc001800700c601dc09480bf274e007400f8842803b001c031801d023e04d4086800300ee04a405f93a71082402480291f5102e4bd403d80af0cce19ac042845700de473c26494d301f9007ea678072800f007c1228003017e00cc00382a3097602ca003c003017e091400f8033000e04a418082e30646210c80680a6803f009c00f8085001e04a400180bf274e210c806913701a5009e00180bf01662fec0898019004d007e0018683003e00bc0a180b0805f007c0598003017e001c09a81291a720432013c0030289007e013801f0161009e25d82450095007e00f8003017e00646fc811300f600ec42090052781007e00193ba803b00740018129000e05146fc801d000604a405f807700c60a5c420829505c601ec0e58ddb0605007600180bf004e02cc14e801d021a007c04282fb05c6077484294d11082210c05b9009201a3b6496b811300ae01ca013c4bb003a04349ef8112803b040c00d8063000602fc14a82fb0fb202dc2638003017e02cc368801c803f000c05f801f053a02cc17d84c700fa2f7200fc003017e0b8c31582fb02ae01f445086830ec6052c058826700c9000e029801f01b2009c01e80c10092006c03182e7026e0434001831101b2009c08f8085000a00bc094862b207e4f7c01888d102264b5c3b68073037e02da024c795099e012405280671d35012606c80c100aa000c3ca80b8805f009c3c6803c8007000c09b810c8007009c08f807b0036018c117802f00060ba400f80c1039618da013c137021a01840038027016202140269431009101360308137004e001c05880050f1a02cc04285d500ee018c152819f021a50c403d8f7500b60304791804c80cb033c0894061827a01940cf813702520184024c04900f5018609b803700c60184042801f018218ac086812f0612072c0c588e325ed0196094813700c2007c06080a5027a00dc03180c702b2019436b80d280c304f400f80b1021a01d403d80b500c1))) (q (ReplayFast.packedGroup 4 0x348be806f058a0bdc7da8021093900362e3905100e63ed43fe400780b200dc000804b000a00c402f4005806e0164000804b00e2016c01c8007001a01e4002800f0085003601b8049008a01041b1800d1cae392c0448d68800f015c01c803501aa016402d80110026001c000803900b6016402b80710066012401a803701aa0044009801f1ffa0a3c0258025000e006c00e8017002a1ce403e8fd4800f3ff40259223000d005e7fe827504fa00746e4800c802b2a6c05d8cf88027004402b8039006a035401b803300b20202008c03700660164000804b00f2001400c800f80ce01aa005c4a7002a4baa002c5bd0009000602c8027006a000400780128003004402d800101b2015401980dd005e013c34e800b00cd004e0258a4a80230004008803500ba003c02580dd14950046019803911c2438c3584007838618641478028800300e4025805b001e00d400b8009120637a432880071ffa004402982170002186457a40118ca2488c0294007806a005c4818de90ca2002402d800f0066004c0258023000e004413292230031008e025914f0cca537c0118a2b2251001e00382170059005e01c805b001e00d401980130096005c015916b244621fc354826521c60044016c0e5005a027404b8ebe805b3adc0448fda8057012c0118ffd06fe) (q (ReplayFast.packedGroup 2 0x171c1bf8009001a002c9ad836700060212005c001009600e402c807100660014003803700b6002c7fe8031006a41ac010804701090036000804b00720164038803300a20014003803700b6002c00685c706fe00247fe80352552003c8358021248e01ea007d35b28fa196c32e803b004207e4041400d8b8e) (ReplayFast.packedGroup 0 0x2c80010096016c01c8033006a00dc0028031000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39905 : (runProg 6 (evenMask 217) (s39905,get4 s39905 0) p39905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h63 h64 h76 h78 h80 h88 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s39905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),Z4542,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2007 103),Z5322,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2675,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z4822,Z1383,Z1383⟩,⟨(R Z2162 u44 44),Z5500,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2835 u127 127),(R (R Z6773 u68 68) u75 75),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z479,Z4012,Z479,Z479⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5092 u14 14) u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2329,Z5718,Z2329,Z2329⟩,⟨Z2997,(R (R Z7083 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z959,Z4208,Z959,Z959⟩,⟨Z1818,(R (R Z5178 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z6098 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7643 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),Z4680,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2026 103),Z5350,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2743,Z6540,Z2743,Z2743⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨Z1424,Z4852,Z1424,Z1424⟩,⟨(R u108 Z2218 108),Z5546,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2877,(R (R Z6831 u68 68) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4133 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5111 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2386 45),Z5783,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3035,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3035,Z3035⟩⟩,⟨⟨Z991,Z4277,Z991,Z991⟩,⟨Z1847,Z5199,Z1847,Z1847⟩,⟨Z2574,(R Z6244 u75 75),Z2574,Z2574⟩,⟨Z3316,(R (R Z7676 u24 24) u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1299 93),(R (R Z4759 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2053 u39 39),Z5379,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2768,(R Z6600 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z332,Z3847,Z332,Z332⟩,⟨(R u93 Z1485 93),Z4901,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5601,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u113 Z2933 113),(R Z6861 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4152 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5131 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2471 80),Z5863,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4324,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5238,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2612 113),Z6392,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3353,Z7733,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3647,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1355 u92 92),Z4787,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2083,Z5434,Z2083,Z2083⟩,⟨Z2784,Z6696,Z2784,Z2784⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨(R u29 Z1501 29),(R (R Z5074 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5658,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2978,(R (R Z6972 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z907,(R (R Z4173 u14 14) u78 78),Z907,Z907⟩,⟨Z1759,(R (R Z5151 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u113 Z2510 113),(R Z6006 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7575 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1102,Z4409,Z1102,Z1102⟩,⟨Z1962,Z5274,Z1962,Z1962⟩,⟨Z2654,(R (R Z6454 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3424,Z7784,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1161,Z4564,Z1161,Z1161⟩,⟨(R u103 Z2011 103),Z5333,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2679,(R Z6501 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z257,Z3735,Z257,Z257⟩,⟨(R (R Z1407 u75 75) u92 92),Z4829,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2173 108),Z5522,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2846,(R Z6809 u68 68),Z2846,Z2846⟩⟩,⟨⟨Z525,Z4036,Z525,Z525⟩,⟨(R u29 Z1567 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z5722,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 Z3004 63),(R (R Z7110 u24 24) u88 88),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z969,Z4228,Z969,Z969⟩,⟨Z1824,(R (R Z5183 u14 14) u78 78),Z1824,Z1824⟩,⟨(R u49 Z2531 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3301,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),Z4697,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2030,Z5357,Z2030,Z2030⟩,⟨Z2748,Z6560,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u78 78),Z3794,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1434 u12 12),Z4859,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2241 u75 75),Z5555,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2887,(R Z6840 u68 68),Z2887,Z2887⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4138 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5116 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5798,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3047 u127 127),(R (R (R Z7335 u24 24) u75 75) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z998,Z4290,Z998,Z998⟩,⟨Z1856,Z5205,Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3321,(R (R Z7683 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1315,(R (R Z4764 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u103 Z2057 103),Z5386,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2772,Z6620,Z2772,Z2772⟩⟩,⟨⟨Z340,Z3861,Z340,Z340⟩,⟨(R u93 Z1489 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2285 108),Z5608,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2946,(R (R Z6873 u64 64) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4161 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R (R Z5135 u14 14) u78 78),Z1729,Z1729⟩,⟨(R u108 Z2478 108),(R Z5978 u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3080,(R (R Z7506 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z1042,Z4344,Z1042,Z1042⟩,⟨Z1936,Z5244,Z1936,Z1936⟩,⟨(R u113 Z2616 113),(R Z6406 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3375,(R Z7740 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3656,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4793,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2115 109),Z5443,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z2789 63),(R Z6710 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3885,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),(R (R Z5078 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z5669,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2984,(R (R Z6977 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z923,(R (R Z4178 u14 14) u78 78),Z923,Z923⟩,⟨Z1763,(R (R Z5155 u14 14) u78 78),Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R Z6022 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7587 u64 64) u92 92),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),Z4444,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1966,Z5296,Z1966,Z1966⟩,⟨Z2662,(R (R Z6462 u24 24) u88 88),Z2662,Z2662⟩,⟨Z3462,Z7805,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1171 u24 24),Z4596,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2016 103),Z5337,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2708 113),(R Z6520 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z266,Z3759,Z266,Z266⟩,⟨(R (R Z1411 u75 75) u92 92),Z4836,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R Z2187 u74 74),Z5529,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z6820 u24 24) u68 68) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4122 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1581 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z5741,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u63 Z3011 63),(R (R Z7116 u24 24) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z980,Z4244,Z980,Z980⟩,⟨Z1831,(R (R Z5188 u14 14) u78 78),Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3305,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1260 29),(R (R Z4751 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2044,Z5367,Z2044,Z2044⟩,⟨Z2752,Z6570,Z2752,Z2752⟩⟩,⟨⟨Z302,Z3820,Z302,Z302⟩,⟨(R u29 Z1470 29),Z4872,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5574,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z2891 u88 88),(R (R Z6847 u64 64) u68 68),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4143 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1659,(R (R Z5121 u14 14) u78 78),Z1659,Z1659⟩,⟨Z2435,Z5807,Z2435,Z2435⟩,⟨(R Z3051 u127 127),(R (R (R Z7352 u64 64) u75 75) u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1005,Z4298,Z1005,Z1005⟩,⟨Z1871,Z5215,Z1871,Z1871⟩,⟨(R u49 Z2588 49),(R Z6280 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3333,(R Z7689 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z4771,Z1322,Z1322⟩,⟨(R u103 Z2062 103),Z5401,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2776,Z6656,Z2776,Z2776⟩⟩,⟨⟨(R u103 Z344 103),Z3873,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1493 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2289 108),Z5620,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2959,(R (R Z6916 u64 64) u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4165 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5141 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R (R Z5985 u68 68) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3086 108),(R (R Z7510 u24 24) u88 88),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u93 Z1070 93),Z4364,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z5253,Z1946,Z1946⟩,⟨Z2639,Z6426,Z2639,Z2639⟩,⟨Z3392,(R Z7747 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3672,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1368,Z4803,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5459,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2810 u39 39),(R (R Z6730 u64 64) u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z383,(R (R Z3979 u14 14) u78 78),Z383,Z383⟩,⟨(R u93 Z1530 93),(R (R Z5083 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),Z5694,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,(R Z6982 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z929,(R (R Z4183 u14 14) u78 78),Z929,Z929⟩,⟨Z1789,(R (R Z5161 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R (R Z6053 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3196,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z1127,Z4470,Z1127,Z1127⟩,⟨Z1971,Z5305,Z1971,Z1971⟩,⟨Z2666,(R (R Z6474 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3467,(R Z7816 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1190,Z4652,Z1190,Z1190⟩,⟨(R u103 Z2022 103),Z5343,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2731,(R (R Z6532 u64 64) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1417,Z4845,Z1417,Z1417⟩,⟨(R Z2210 u44 44),Z5536,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2869,(R (R (R Z6827 u24 24) u68 68) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4128 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1593 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2381 u78 78),Z5757,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3023,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z3023,Z3023⟩⟩,⟨⟨Z985,Z4266,Z985,Z985⟩,⟨(R Z1840 u44 44),Z5195,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2555 113),(R Z6212 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3311 u127 127),(R (R Z7665 u24 24) u88 88),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R (R Z4755 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z5375,Z2048,Z2048⟩,⟨Z2757,Z6584,Z2757,Z2757⟩⟩,⟨⟨Z317,Z3826,Z317,Z317⟩,⟨(R u29 Z1475 29),Z4886,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5581,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u49 Z2908 49),(R Z6854 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4147 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5125 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5845,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3061,(R (R Z7376 u64 64) u75 75),Z3061,Z3061⟩⟩,⟨⟨(R Z1015 u24 24),Z4314,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5225,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2602 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,(R (R Z7711 u64 64) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1328,Z4780,Z1328,Z1328⟩,⟨Z2068,Z5409,Z2068,Z2068⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨(R u93 Z1497 93),(R (R Z5069 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z5645,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2966,(R Z6948 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z894,(R (R Z4169 u14 14) u78 78),Z894,Z894⟩,⟨Z1754,(R (R Z5145 u14 14) u78 78),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z5992 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u108 Z3095 108),(R Z7556 u64 64),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u93 Z1083 93),Z4381,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z5262,Z1951,Z1951⟩,⟨Z2648,(R Z6448 u64 64),Z2648,Z2648⟩,⟨Z3397,Z7770,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,Z4815,Z1375,Z1375⟩,⟨Z2156,Z5476,Z2156,Z2156⟩,⟨Z2820,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,(R (R Z5088 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z5702,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2993,(R Z7015 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z933,Z4194,Z933,Z933⟩,⟨(R u103 Z1808 103),(R (R Z5173 u14 14) u78 78),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2523 49),(R Z6058 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3207,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3207,Z3207⟩⟩,⟨⟨Z1140,Z4504,Z1140,Z1140⟩,⟨Z1975,Z5314,Z1975,Z1975⟩,⟨Z2671,(R (R Z6482 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3493,(R Z7852 u64 64),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,Z4544,Z1146,Z1146⟩,⟨(R u103 Z2008 103),Z5327,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2676,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1386,Z4823,Z1386,Z1386⟩,⟨(R u108 Z2164 108),Z5501,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2840,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4016,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1564 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z5719,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2998,(R (R Z7095 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨Z960,Z4212,Z960,Z960⟩,⟨Z1819,(R (R Z5179 u14 14) u78 78),Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R Z6100 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7644 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),Z4684,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2027 103),Z5352,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2744,Z6546,Z2744,Z2744⟩⟩,⟨⟨(R Z294 u78 78),Z3771,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1426,Z4855,Z1426,Z1426⟩,⟨(R u108 Z2220 108),Z5548,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2878,(R (R Z6833 u68 68) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4134 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5112 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5784,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3041,(R Z7323 u75 75),Z3041,Z3041⟩⟩,⟨⟨Z992,Z4280,Z992,Z992⟩,⟨(R u108 Z1849 108),Z5201,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2575,(R (R (R Z6246 u24 24) u75 75) u88 88),Z2575,Z2575⟩,⟨Z3318,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3615,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1304,(R (R Z4761 u14 14) u78 78),Z1304,Z1304⟩,⟨(R Z2054 u39 39),Z5380,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2769,Z6606,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z333 103),Z3854,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1486 93),(R (R Z5057 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2282 108),Z5603,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u113 Z2934 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4153 u14 14) u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1712,(R (R Z5132 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u108 Z2472 108),Z5864,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7502 u24 24) u88 88),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4332,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1924,Z5241,Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R Z6400 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3355,Z7735,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z153,Z3649,Z153,Z153⟩,⟨(R (R Z1356 u74 74) u92 92),Z4788,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2084 45),Z5436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,Z6704,Z2785,Z2785⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3882,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),(R (R Z5075 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z5659,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,(R (R Z6973 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z920,(R (R Z4175 u14 14) u78 78),Z920,Z920⟩,⟨Z1760,(R (R Z5152 u14 14) u78 78),Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R Z6008 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,(R (R Z7576 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z1112,Z4422,Z1112,Z1112⟩,⟨Z1963,Z5278,Z1963,Z1963⟩,⟨Z2659,(R (R Z6456 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3427,Z7785,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z4568,Z1167,Z1167⟩,⟨(R u103 Z2012 103),Z5334,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2680,(R Z6510 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z259,Z3741,Z259,Z259⟩,⟨(R Z1408 u92 92),Z4831,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2174 108),Z5523,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2852,(R (R Z6817 u64 64) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5098 u14 14) u78 78),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2335 45),Z5735,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 Z3005 63),(R (R Z7112 u24 24) u88 88),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z970,Z4232,Z970,Z970⟩,⟨Z1825,(R (R Z5184 u14 14) u78 78),Z1825,Z1825⟩,⟨(R u49 Z2532 49),(R Z6125 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3302,(R (R Z7652 u24 24) u88 88),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,Z4700,Z1200,Z1200⟩,⟨Z2041,Z5358,Z2041,Z2041⟩,⟨Z2749,Z6564,Z2749,Z2749⟩⟩,⟨⟨(R Z298 u78 78),Z3799,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1437 u12 12),Z4864,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 Z2269 108),Z5556,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2888 u88 88),(R Z6842 u68 68),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4139 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z5117 u14 14) u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5799,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3048 u127 127),(R (R (R Z7337 u24 24) u75 75) u88 88),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z999,Z4292,Z999,Z999⟩,⟨(R u108 Z1858 108),Z5206,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2579 49),(R Z6256 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,(R (R Z4765 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u103 Z2058 103),Z5387,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2773,Z6622,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z341 103),Z3864,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1490 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5613,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2953,(R (R Z6883 u64 64) u68 68),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4162 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R (R Z5136 u14 14) u78 78),Z1730,Z1730⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5980 u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3081 108),(R (R Z7507 u24 24) u88 88),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u29 Z1044 29),Z4348,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z5247,Z1937,Z1937⟩,⟨(R u113 Z2617 113),(R Z6408 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3384,Z7742,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3663,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1360,Z4794,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z5449,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z2796 63),(R Z6712 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3886,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),(R (R Z5079 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z5675,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2985,(R (R Z6979 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨Z924,(R (R Z4179 u14 14) u78 78),Z924,Z924⟩,⟨Z1765,(R (R Z5158 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R Z6024 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7611 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),Z4454,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1967,Z5298,Z1967,Z1967⟩,⟨Z2663,(R (R Z6464 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3463,Z7806,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1172 u24 24),Z4608,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2019 103),Z5338,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2714 113),(R Z6524 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z3760,Z270,Z270⟩,⟨(R Z1412 u75 75),Z4838,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2189,Z5532,Z2189,Z2189⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6821 u24 24) u68 68) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4123 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1582 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z5744,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u63 Z3012 63),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z982,Z4248,Z982,Z982⟩,⟨Z1834,(R (R Z5190 u14 14) u78 78),Z1834,Z1834⟩,⟨(R u113 Z2552 113),(R (R (R Z6188 u24 24) u74 74) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3306,(R (R Z7661 u24 24) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1261 29),(R (R Z4752 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,Z5368,Z2045,Z2045⟩,⟨Z2753,Z6572,Z2753,Z2753⟩⟩,⟨⟨Z305,Z3821,Z305,Z305⟩,⟨(R u29 Z1471 29),Z4873,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2274 108),Z5577,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z2892 u88 88),(R Z6848 u68 68),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4144 u14 14) u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5122 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5809,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3052,(R Z7354 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z1009,Z4302,Z1009,Z1009⟩,⟨(R u45 Z1879 45),Z5217,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),(R Z6288 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3334,(R Z7691 u92 92),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1323,Z4772,Z1323,Z1323⟩,⟨(R u103 Z2063 103),Z5403,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2777,Z6660,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z345 103),Z3874,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1494 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),Z5633,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2962,(R (R (R Z6920 u24 24) u75 75) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4166 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z5142 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u49 Z2495 49),(R (R Z5986 u68 68) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3089,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u93 Z1076 93),Z4376,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z5254,Z1947,Z1947⟩,⟨Z2645,Z6428,Z2645,Z2645⟩,⟨Z3393,Z7757,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3675,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1369,Z4804,Z1369,Z1369⟩,⟨Z2133,Z5461,Z2133,Z2133⟩,⟨(R u103 Z2816 103),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z3980 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1531 93),(R (R Z5084 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z5698,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2990,(R Z6989 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z930,(R (R Z4184 u14 14) u78 78),Z930,Z930⟩,⟨(R Z1791 u39 39),(R (R Z5162 u14 14) u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3198,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z1128,Z4476,Z1128,Z1128⟩,⟨Z1972,Z5307,Z1972,Z1972⟩,⟨Z2667,(R (R Z6476 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3488,(R Z7817 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,Z4664,Z1191,Z1191⟩,⟨(R u103 Z2023 103),Z5345,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2734,Z6534,Z2734,Z2734⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨Z1418,Z4846,Z1418,Z1418⟩,⟨(R Z2211 u44 44),Z5537,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2871,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z618,(R (R Z4130 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1604 u127 127),(R (R Z5108 u14 14) u78 78),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2382,Z5758,Z2382,Z2382⟩,⟨Z3028,(R (R (R Z7230 u24 24) u74 74) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z986,Z4270,Z986,Z986⟩,⟨(R Z1843 u44 44),Z5196,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2556 113),(R Z6224 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3313 u127 127),(R (R (R Z7666 u24 24) u64 64) u88 88),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨Z61,Z3595,Z61,Z61⟩,⟨(R u93 Z1287 93),(R (R Z4756 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,Z5376,Z2049,Z2049⟩,⟨Z2762,Z6592,Z2762,Z2762⟩⟩,⟨⟨(R Z323 u39 39),Z3829,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1477 29),Z4887,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5588,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u113 Z2921 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4148 u14 14) u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5127 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5850,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3067,(R (R Z7387 u64 64) u75 75),Z3067,Z3067⟩⟩,⟨⟨Z1019,Z4316,Z1019,Z1019⟩,⟨(R u109 Z1905 109),Z5230,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3341,(R (R Z7722 u64 64) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1329,Z4781,Z1329,Z1329⟩,⟨Z2070,Z5410,Z2070,Z2070⟩,⟨Z2781,(R Z6672 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨(R u93 Z1498 93),(R (R Z5070 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z5653,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2970,(R Z6958 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z900,(R (R Z4170 u14 14) u78 78),Z900,Z900⟩,⟨Z1755,(R (R Z5146 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z5994 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3100 u92 92),(R (R (R Z7567 u24 24) u88 88) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1091,Z4384,Z1091,Z1091⟩,⟨Z1954,Z5265,Z1954,Z1954⟩,⟨Z2651,(R (R (R Z6449 u24 24) u88 88) u92 92),Z2651,Z2651⟩,⟨Z3399,Z7773,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3691,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1376,Z4816,Z1376,Z1376⟩,⟨(R Z2157 u44 44),Z5489,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u103 Z2823 103),(R (R Z6769 u68 68) u75 75),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u1 Z420 1),Z3990,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1554 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z5708,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2994,(R (R (R Z7041 u24 24) u74 74) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z934,Z4196,Z934,Z934⟩,⟨(R u103 Z1809 103),(R (R Z5174 u14 14) u78 78),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R Z1142 u88 88),Z4516,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1976,Z5315,Z1976,Z1976⟩,⟨Z2672,(R (R Z6484 u24 24) u88 88),Z2672,Z2672⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1147 u88 88),Z4546,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2009 103),Z5328,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2677,(R Z6496 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z244,Z3724,Z244,Z244⟩,⟨Z1401,Z4824,Z1401,Z1401⟩,⟨(R u108 Z2165 108),Z5516,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2841,(R (R Z6805 u64 64) u68 68),Z2841,Z2841⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4024,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1565 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z5720,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2999,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z967,Z4216,Z967,Z967⟩,⟨Z1821,(R (R Z5180 u14 14) u78 78),Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6118,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7646 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨(R Z1197 u88 88),Z4688,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2028 103),Z5353,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2746,Z6548,Z2746,Z2746⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1428,Z4856,Z1428,Z1428⟩,⟨(R u108 Z2223 108),Z5552,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2880,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4136 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5113 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),Z5786,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3045,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z993,Z4286,Z993,Z993⟩,⟨(R u108 Z1852 108),Z5203,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2576 49),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3319,(R (R Z7680 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨Z1307,(R (R Z4762 u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z2055 u39 39),Z5383,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2770,Z6608,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z335 103),Z3857,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1487 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5605,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u113 Z2939 113),(R Z6871 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4155 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1723,(R (R Z5133 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5866,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7503 u24 24) u88 88),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4334,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1930,Z5242,Z1930,Z1930⟩,⟨(R u113 Z2614 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3357,Z7738,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z154,Z3651,Z154,Z154⟩,⟨(R (R Z1357 u74 74) u92 92),Z4789,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2090 45),Z5438,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2786,(R Z6706 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R Z375 u16 16),Z3883,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5076 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z5661,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2982,(R (R Z6974 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z921,(R (R Z4176 u14 14) u78 78),Z921,Z921⟩,⟨Z1761,(R (R Z5153 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z6016 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z1114,Z4426,Z1114,Z1114⟩,⟨Z1964,Z5279,Z1964,Z1964⟩,⟨Z2660,(R (R Z6458 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3428,(R Z7786 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1169 u24 24),Z4576,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2013 103),Z5335,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2682 49),(R Z6512 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z260,Z3756,Z260,Z260⟩,⟨(R (R Z1409 u75 75) u92 92),Z4834,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 Z2176 108),Z5526,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2863 u24 24),(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z530,Z4044,Z530,Z530⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5099 u14 14) u78 78),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2337 45),Z5736,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 Z3006 63),(R (R Z7113 u24 24) u88 88),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z971,Z4236,Z971,Z971⟩,⟨Z1828,(R (R Z5185 u14 14) u78 78),Z1828,Z1828⟩,⟨(R u113 Z2549 113),Z6148,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3303,(R (R Z7654 u24 24) u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z4712,Z1254,Z1254⟩,⟨Z2042,Z5360,Z2042,Z2042⟩,⟨Z2750,(R Z6566 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1468 29),Z4865,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2270 108),Z5569,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2889 u88 88),(R Z6845 u68 68),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4140 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1648 80),(R (R Z5118 u14 14) u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u109 Z2421 109),Z5800,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3049,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z3049,Z3049⟩⟩,⟨⟨Z1003,Z4294,Z1003,Z1003⟩,⟨(R u108 Z1861 108),Z5208,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2586 49),(R Z6272 u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3328,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1317,(R (R Z4766 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u103 Z2059 103),Z5388,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2774,(R Z6626 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u103 Z342 103),Z3866,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1491 93),(R (R Z5062 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5614,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2956,(R (R Z6889 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4163 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R (R Z5138 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3083,(R (R Z7508 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u29 Z1050 29),Z4352,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1940,Z5248,Z1940,Z1940⟩,⟨Z2626,Z6412,Z2626,Z2626⟩,⟨Z3385,Z7745,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z164,Z3665,Z164,Z164⟩,⟨Z1362,Z4796,Z1362,Z1362⟩,⟨(R u109 Z2121 109),Z5452,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z2802 63),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3962,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1527 93),(R (R Z5081 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z5688,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2987,(R (R Z6980 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z926,(R (R Z4180 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1787 u39 39),(R (R Z5159 u14 14) u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3183 u61 61),(R Z7622 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z1119 u24 24),Z4458,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,Z5303,Z1968,Z1968⟩,⟨Z2664,(R (R Z6470 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3464,(R Z7807 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1173 u24 24),Z4612,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2020 103),Z5340,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2719 113),(R Z6528 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨Z1414,Z4839,Z1414,Z1414⟩,⟨Z2205,Z5533,Z2205,Z2205⟩,⟨Z2867,(R (R (R Z6823 u24 24) u68 68) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4124 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z5748,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 Z3016 63),(R (R Z7127 u64 64) u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z983,Z4254,Z983,Z983⟩,⟨Z1837,Z5193,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3308,(R (R Z7662 u24 24) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1278,(R (R Z4753 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2046,Z5370,Z2046,Z2046⟩,⟨Z2754,Z6578,Z2754,Z2754⟩⟩,⟨⟨Z308,Z3823,Z308,Z308⟩,⟨(R u29 Z1473 29),Z4874,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5578,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2893,(R Z6850 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4145 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5123 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5811,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3054,(R Z7356 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R Z1010 u24 24),Z4304,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u45 Z1880 45),Z5219,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,(R Z7699 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1326,Z4774,Z1326,Z1326⟩,⟨(R u103 Z2064 103),Z5405,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2778,Z6664,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z346 103),Z3875,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1495 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z5638,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2964,(R (R Z6931 u64 64) u75 75),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4167 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R (R Z5143 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u49 Z2496 49),(R (R Z5988 u68 68) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u108 Z3090 108),(R Z7516 u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u93 Z1077 93),Z4377,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5255,Z1948,Z1948⟩,⟨Z2646,Z6436,Z2646,Z2646⟩,⟨Z3394,(R Z7758 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1370,Z4813,Z1370,Z1370⟩,⟨Z2136,Z5464,Z2136,Z2136⟩,⟨Z2817,(R (R (R Z6753 u68 68) u74 74) u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z394 80),Z3984,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1533 93),(R (R Z5085 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z5699,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2991,(R (R Z6991 u64 64) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z931,Z4190,Z931,Z931⟩,⟨(R u103 Z1796 103),(R (R Z5163 u14 14) u78 78),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3205,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3205,Z3205⟩⟩,⟨⟨Z1138,Z4492,Z1138,Z1138⟩,⟨Z1973,Z5310,Z1973,Z1973⟩,⟨Z2669,(R (R Z6478 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3489,(R Z7841 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z4668,Z1193,Z1193⟩,⟨(R u103 Z2024 103),Z5347,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2736,Z6536,Z2736,Z2736⟩⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨Z1420,Z4847,Z1420,Z1420⟩,⟨(R Z2212 u44 44),Z5539,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2872,(R (R Z6829 u68 68) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4131 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R (R Z5109 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z5759,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3029,(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),Z3029,Z3029⟩⟩,⟨⟨Z988,Z4272,Z988,Z988⟩,⟨Z1845,Z5197,Z1845,Z1845⟩,⟨(R u113 Z2557 113),(R (R Z6230 u64 64) u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3314 u127 127),(R (R Z7673 u24 24) u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R (R Z4757 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2050,Z5377,Z2050,Z2050⟩,⟨Z2763,Z6596,Z2763,Z2763⟩⟩,⟨⟨Z329,Z3830,Z329,Z329⟩,⟨(R (R u29 Z1483 29) u61 61),Z4890,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2279 108),Z5593,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u113 Z2927 113),(R Z6857 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4149 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5128 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5854,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7489 u24 24) u88 88),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4318,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5231,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),(R Z6360 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3351,(R (R Z7731 u64 64) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,Z4784,Z1342,Z1342⟩,⟨Z2072,Z5426,Z2072,Z2072⟩,⟨Z2782,Z6680,Z2782,Z2782⟩⟩,⟨⟨Z357,Z3879,Z357,Z357⟩,⟨(R u93 Z1499 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2305 45),Z5654,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2973,(R (R Z6959 u24 24) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z901,(R (R Z4171 u14 14) u78 78),Z901,Z901⟩,⟨Z1756,(R (R Z5148 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z5996 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7570 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1095,Z4400,Z1095,Z1095⟩,⟨Z1956,Z5268,Z1956,Z1956⟩,⟨Z2652,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2652,Z2652⟩,⟨Z3413,Z7774,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z4817,Z1380,Z1380⟩,⟨(R Z2158 u44 44),Z5496,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u103 Z2829 103),(R (R Z6770 u68 68) u75 75),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3996,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1555 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z5713,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2995,(R (R (R Z7056 u24 24) u75 75) u88 88),Z2995,Z2995⟩⟩,⟨⟨Z936,Z4200,Z936,Z936⟩,⟨(R u103 Z1810 103),(R (R Z5175 u14 14) u78 78),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2525 49),Z6092,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3209,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R Z1143 u88 88),Z4526,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2004 103),Z5317,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2673,(R (R Z6486 u24 24) u88 88),Z2673,Z2673⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R u103 Z2010 103),Z5330,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2678,(R Z6500 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z1404,Z4827,Z1404,Z1404⟩,⟨Z2170,Z5521,Z2170,Z2170⟩,⟨Z2843,(R (R (R Z6806 u24 24) u68 68) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z524,Z4028,Z524,Z524⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5096 u14 14) u78 78),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2332 45),Z5721,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 Z3000 63),(R (R Z7108 u24 24) u88 88),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z968,Z4220,Z968,Z968⟩,⟨Z1822,(R (R Z5181 u14 14) u78 78),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7647 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),Z4696,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),Z5356,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2747,Z6552,Z2747,Z2747⟩⟩,⟨⟨Z296,Z3793,Z296,Z296⟩,⟨Z1431,Z4857,Z1431,Z1431⟩,⟨Z2229,Z5554,Z2229,Z2229⟩,⟨Z2883,(R Z6839 u68 68),Z2883,Z2883⟩⟩,⟨⟨Z724,(R (R Z4137 u14 14) u78 78),Z724,Z724⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5115 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5796,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R Z3046 u127 127),(R (R (R Z7334 u24 24) u75 75) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z997,Z4288,Z997,Z997⟩,⟨(R u108 Z1855 108),Z5204,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2577 49),(R (R Z6249 u75 75) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3320,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1309,(R (R Z4763 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2056,Z5385,Z2056,Z2056⟩,⟨Z2771,Z6612,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z336 103),Z3860,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1488 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5606,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2942,(R Z6872 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4156 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1727,(R (R Z5134 u14 14) u78 78),Z1727,Z1727⟩,⟨(R u80 Z2477 80),(R (R Z5968 u68 68) u75 75),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3079,(R (R Z7504 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4336,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1934,Z5243,Z1934,Z1934⟩,⟨(R u113 Z2615 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3359,Z7739,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3654,Z160,Z160⟩,⟨(R Z1358 u74 74),Z4790,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2110 109),Z5441,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z376 u24 24),Z3884,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u29 Z1505 29),(R (R Z5077 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z5667,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2983,(R (R Z6976 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z922,(R (R Z4177 u14 14) u78 78),Z922,Z922⟩,⟨Z1762,(R (R Z5154 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R Z6020 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7580 u92 92),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),Z4432,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1965,Z5283,Z1965,Z1965⟩,⟨Z2661,(R (R Z6460 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3460,Z7803,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1170 u24 24),Z4584,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2015 103),Z5336,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2693 49),(R Z6516 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨(R (R Z1410 u75 75) u92 92),Z4835,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2179,Z5527,Z2179,Z2179⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z6819 u24 24) u68 68) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4121 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1580 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5739,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3009,(R (R Z7115 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z979,Z4240,Z979,Z979⟩,⟨Z1830,(R (R Z5187 u14 14) u78 78),Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R Z6180 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3304,(R (R Z7655 u24 24) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z4716,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,Z5361,Z2043,Z2043⟩,⟨Z2751,(R Z6568 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R u29 Z1469 29),Z4869,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2271 108),Z5572,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2890 u88 88),(R Z6846 u68 68),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z750,(R (R Z4142 u14 14) u78 78),Z750,Z750⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5120 u14 14) u78 78),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5803,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3050 u127 127),(R (R Z7351 u75 75) u92 92),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z1004,Z4296,Z1004,Z1004⟩,⟨(R Z1867 u68 68),Z5210,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2587 49),(R Z6276 u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3331,(R Z7688 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1321,Z4770,Z1321,Z1321⟩,⟨(R u103 Z2060 103),Z5399,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2775,(R Z6628 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨(R u93 Z1492 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5618,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2958,(R (R Z6906 u74 74) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4164 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5139 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u80 Z2481 80),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u108 Z3084 108),(R (R Z7509 u24 24) u88 88),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z1065,Z4356,Z1065,Z1065⟩,⟨Z1943,Z5252,Z1943,Z1943⟩,⟨Z2628,Z6416,Z2628,Z2628⟩,⟨Z3390,Z7746,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3668,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1363,Z4801,Z1363,Z1363⟩,⟨(R u109 Z2122 109),Z5458,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2805 63),(R (R Z6720 u68 68) u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z3978 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1528 93),(R (R Z5082 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z5693,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2988,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z927,(R (R Z4182 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1788 u39 39),(R (R Z5160 u14 14) u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),Z6046,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3195,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R Z1121 u24 24),Z4462,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,Z5304,Z1969,Z1969⟩,⟨Z2665,(R (R Z6472 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3465,Z7815,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,Z4616,Z1186,Z1186⟩,⟨(R u103 Z2021 103),Z5342,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2720 113),(R (R Z6529 u64 64) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨Z1415,Z4840,Z1415,Z1415⟩,⟨Z2209,Z5535,Z2209,Z2209⟩,⟨Z2868,(R (R (R Z6826 u24 24) u68 68) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4126 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1591 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),Z5750,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 Z3018 63),(R (R (R Z7203 u24 24) u74 74) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z984,Z4256,Z984,Z984⟩,⟨(R Z1839 u44 44),Z5194,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2554 113),(R Z6196 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3310,(R (R Z7664 u24 24) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R (R Z4754 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,Z5373,Z2047,Z2047⟩,⟨Z2755,Z6580,Z2755,Z2755⟩⟩,⟨⟨Z314,Z3825,Z314,Z314⟩,⟨(R u29 Z1474 29),Z4885,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2276 108),Z5579,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u49 Z2895 49),(R Z6853 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4146 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5124 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5844,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3056,(R Z7371 u75 75),Z3056,Z3056⟩⟩,⟨⟨(R Z1011 u24 24),Z4306,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1894 u39 39),Z5223,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2591 49),Z6352,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3337,(R Z7706 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z4775,Z1327,Z1327⟩,⟨(R u103 Z2066 103),Z5408,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2779,Z6666,Z2779,Z2779⟩⟩,⟨⟨Z347,Z3876,Z347,Z347⟩,⟨(R u93 Z1496 93),(R (R Z5068 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z5644,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2965,(R (R Z6947 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z883,(R (R Z4168 u14 14) u78 78),Z883,Z883⟩,⟨Z1751,(R (R Z5144 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u49 Z2505 49),(R Z5990 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u108 Z3092 108),(R (R Z7521 u64 64) u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u93 Z1082 93),Z4380,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z5256,Z1950,Z1950⟩,⟨Z2647,Z6444,Z2647,Z2647⟩,⟨Z3395,(R Z7768 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3689,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,Z4814,Z1374,Z1374⟩,⟨Z2145,Z5468,Z2145,Z2145⟩,⟨(R u103 Z2819 103),(R (R Z6766 u68 68) u75 75),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3986,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1535 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),Z5700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2992,(R Z7000 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z932,Z4192,Z932,Z932⟩,⟨(R u103 Z1797 103),(R (R Z5172 u14 14) u78 78),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,(R Z6057 u92 92),Z2522,Z2522⟩,⟨Z3206,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z1139,Z4496,Z1139,Z1139⟩,⟨Z1974,Z5313,Z1974,Z1974⟩,⟨Z2670,(R (R Z6480 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3491,(R Z7842 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,Z4676,Z1194,Z1194⟩,⟨(R u103 Z2025 103),Z5348,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2742,Z6538,Z2742,Z2742⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨Z1422,Z4850,Z1422,Z1422⟩,⟨(R u108 Z2217 108),Z5542,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2874,(R (R Z6830 u68 68) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4132 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5110 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5774,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3034,(R (R Z7271 u64 64) u74 74),Z3034,Z3034⟩⟩,⟨⟨Z989,Z4276,Z989,Z989⟩,⟨(R u108 Z1846 108),Z5198,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2558 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3315 u127 127),(R (R Z7675 u24 24) u88 88),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R (R Z4758 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2051 u39 39),Z5378,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2764,(R Z6598 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z330 103),Z3832,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1484 93),Z4898,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2280 108),Z5598,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u113 Z2928 113),(R Z6860 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4151 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5129 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5855,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R Z3074 u64 64),(R Z7500 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4320,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5232,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,(R (R Z7732 u64 64) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4785,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2082,Z5432,Z2082,Z2082⟩,⟨Z2783,(R Z6688 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1500,(R (R Z5073 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z5656,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2976,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z906,(R (R Z4172 u14 14) u78 78),Z906,Z906⟩,⟨Z1757,(R (R Z5150 u14 14) u78 78),Z1757,Z1757⟩,⟨(R u113 Z2509 113),(R Z6000 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7572 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1101,Z4408,Z1101,Z1101⟩,⟨Z1961,Z5272,Z1961,Z1961⟩,⟨Z2653,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2653,Z2653⟩,⟨Z3417,(R Z7775 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z4819,Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z5499,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u103 Z2832 103),(R (R Z6771 u68 68) u75 75),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z469,Z3998,Z469,Z469⟩,⟨(R u29 Z1556 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),Z5714,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2996,(R (R Z7067 u64 64) u75 75),Z2996,Z2996⟩⟩,⟨⟨Z941,Z4204,Z941,Z941⟩,⟨Z1815,(R (R Z5176 u14 14) u78 78),Z1815,Z1815⟩,⟨(R u49 Z2526 49),(R Z6097 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z1144 u88 88),Z4532,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2006 103),Z5321,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2674,(R (R Z6488 u24 24) u88 88),Z2674,Z2674⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39905 ok39905)
