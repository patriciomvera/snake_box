import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s40622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1107994367903711240) (lf 57349)) (node (lf 11142328850567594819598) (lf 1144021519011135528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096337) (lf 123158724870216) (lf 7584096337) (lf 7584096337)) (node (lf 62129722712141) (lf 8265105231896812109908) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3020005387) (lf 3178809) (lf 11006148628) (lf 3020005387)) (node (lf 66524279136297) (lf 918841539252813888) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101255893) (lf 7527172394363048755240) (lf 15101255893) (lf 15101255893)) (node (lf 13577312605488510992464) (lf 747682759824424974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777044238822162438) (lf 3342697) (lf 15570108472) (lf 10256777044238822162438)) (node (lf 1581121) (lf 138548129792016) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 9150404811357684154414) (lf 8523604055) (lf 8523604055)) (node (lf 9150688575524852891828) (lf 13959913552) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1384489) (lf 1116999919636250640) (lf 1153051260133146692) (lf 1384489)) (node (lf 128106595147973) (lf 117659019165736) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 8855355989767643299894) (lf 1892455) (lf 1892455)) (node (lf 2056435) (lf 1130537662458789992) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3375377) (lf 9395404812) (lf 1597579)) (node (lf 12282405043) (lf 1008913530458210348) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 138552693194836) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873069) (lf 9372081019704308629600) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835717) (lf 3178821) (lf 13959299094) (lf 112711552835717)) (node (lf 11585104751533025017898) (lf 1117002666804314179) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2040033) (lf 8855392010868080934952) (lf 2040033) (lf 2040033)) (node (lf 9445818464107210014928) (lf 17181925396) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 352291) (lf 3309943) (lf 129756331606096) (lf 352291)) (node (lf 1630403) (lf 9297942718657935556624) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 9150593962542034059310) (lf 1843421) (lf 1843421)) (node (lf 140204444672243) (lf 114359611818040) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11342758052) (lf 13087703092) (lf 1153049061915164752) (lf 11342758052)) (node (lf 15772246155) (lf 136350985551916) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 7822320312737077985344) (lf 16040911047) (lf 16040911047)) (node (lf 14093884496544902529118) (lf 140753998405750) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 936825693676175372) (lf 13221798021)) (node (lf 93089501971846011145191444) (lf 819754099167117364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 139654889193596) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 108862053597192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783705509597364358) (lf 3342675) (lf 11006312484) (lf 783705509597364358)) (node (lf 9224227824150015983770) (lf 1080980471888609364) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 7896026213243641315372) (lf 1827019) (lf 1827019)) (node (lf 16309182643) (lf 138005219033110) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229469349) (lf 3539325) (lf 936856480001851448) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 9298023783451228373008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 9150449850652492824628) (lf 1925351) (lf 1925351)) (node (lf 9372063017957968232630) (lf 1130531062973005892) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15772016811) (lf 14228676692) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301381) (lf 105565196386356) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751456828358694338600) (lf 9150666030031676768320) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002337) (lf 1062939679260966920) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 40134926016521) (lf 3391789) (lf 9529917454) (lf 40134926016521)) (node (lf 65424767508503) (lf 1135006073083625524) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416787) (lf 7822230227550390878248) (lf 16443416787) (lf 16443416787)) (node (lf 140203907735783) (lf 16845471756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940557) (lf 3408225) (lf 1153030367264423972) (lf 14026940557)) (node (lf 16980091061) (lf 1135043456478969976) (lf 16980091061) (lf 16980091061)) (node (lf 761941) (lf 9371909854331165917228) (lf 761941) (lf 761941)) (node (lf 136905641320629) (lf 1044926383417786406) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88859811120685952352403462) (lf 783705504496336912) (lf 140753863868472) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8855446040869469945872) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 9298167918430513791028) (lf 7852630117) (lf 7852630117)) (node (lf 16712130805) (lf 1107994370387132486) (lf 16712130805) (lf 16712130805))) (node (node (lf 103915460010125) (lf 16913031292) (lf 103915460010125) (lf 103915460010125)) (node (lf 5033746447) (lf 131953610063926) (lf 5033746447) (lf 5033746447)) (node (lf 136904835670185) (lf 7896161338824648720460) (lf 136904835670185) (lf 136904835670185)) (node (lf 141303956119745) (lf 114354578456584) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1098992666072973320) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 819749701120606252) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418185) (lf 139651399532616) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722662989) (lf 9298276022413756923988) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5167521805) (lf 3391803) (lf 891820483057057812) (lf 5167521805)) (node (lf 66524816023593) (lf 1080969474624847936) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950551) (lf 8855337967672552390696) (lf 16711950551) (lf 16711950551)) (node (lf 1657386792662138960) (lf 1130531059349127182) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 156136825323532) (lf 3244397) (lf 16509747256) (lf 156136825323532)) (node (lf 175926223028284) (lf 7379454313390888255504) (lf 175926223028284) (lf 175926223028284)) (node (lf 139653010940118) (lf 9150449847353957941294) (lf 139653010940118) (lf 139653010940118)) (node (lf 66528440377431) (lf 15838961772) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 31338833174537) (lf 1143993478645571600) (lf 9002947965552190685254) (lf 31338833174537)) (node (lf 14027399365) (lf 138549740404776) (lf 14027399365) (lf 14027399365)) (node (lf 7047274535) (lf 9298113876334496874550) (lf 7047274535) (lf 7047274535)) (node (lf 14020088513050675347516) (lf 140754334580840) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 872488965) (lf 3522833) (lf 1153011673955860492) (lf 872488965)) (node (lf 16308953267) (lf 1135001675037114412) (lf 16308953267) (lf 16308953267)) (node (lf 132505178546321) (lf 136353804124246) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104396091621) (lf 1269883) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 3162439) (lf 891820483057057814) (lf 918828891447050372)) (node (lf 1548443) (lf 1144024269602144328) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 8855446054063609479208) (lf 761931) (lf 761931)) (node (lf 1153054011731804368) (lf 2056214) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1400995) (lf 3424633) (lf 129757942218856) (lf 1400995)) (node (lf 46734412161093) (lf 7822230214356251344912) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 9372080992216517935150) (lf 17248821457) (lf 17248821457)) (node (lf 140204444672183) (lf 138004682096696) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15570641062) (lf 12885426211) (lf 1153052362060709992) (lf 15570641062)) (node (lf 59928551710733) (lf 100067235512366) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 9150503900445091135552) (lf 15503777959) (lf 15503777959)) (node (lf 115457101795695841518534718) (lf 9529573384) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 1153029266142167052) (lf 1543577607)) (node (lf 93091568025198314593222676) (lf 878307492533633076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 7527046293573482151976) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 127553751547912) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3490133) (lf 127554355527716) (lf 1187857)) (node (lf 532541) (lf 1144030866671910996) (lf 532541) (lf 532541)) (node (lf 2056403) (lf 9297978762848117375020) (lf 2056403) (lf 2056403)) (node (lf 66528306159701) (lf 11007123492) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6641602578041397330052) (lf 3441023) (lf 936857579513495608) (lf 6641602578041397330052)) (node (lf 5839069255) (lf 8265042144118633463824) (lf 5839069255) (lf 5839069255)) (node (lf 1990891) (lf 9298059832039456702516) (lf 1990891) (lf 1990891)) (node (lf 2039929) (lf 1098986071620747332) (lf 2039929) (lf 2039929))) (node (node (lf 24741897609229) (lf 15033720928) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 117659824472116) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 9372062987713613070400) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304358969537) (lf 140748628738056) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740205152082650513412) (lf 3408175) (lf 134149948997646) (lf 9740205152082650513412)) (node (lf 135802505322663) (lf 900827140072210486) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 9371756729744811786280) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773452463) (lf 891797947766325260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570207763) (lf 3514795) (lf 127554489745446) (lf 5570207763)) (node (lf 4362592303) (lf 94567664025616) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 9371954890327439704108) (lf 15101305045) (lf 15101305045)) (node (lf 139104933028069) (lf 1130534359494672422) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 100616656707719) (lf 864780748316999696) (lf 8707755023276515573828) (lf 100616656707719)) (node (lf 44535120453641) (lf 9372026932528314974224) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9372062981116543303732) (lf 7852564517) (lf 7852564517)) (node (lf 141303956283625) (lf 140754334302278) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1062952877763674276) (lf 17047249022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407054918) (lf 109964048269376) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9150634525732254580904) (lf 8855401037858544992332) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 9482770506747171569856) (lf 17180327944) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1108013059601661960) (lf 1335429)) (node (lf 1071961176664227982) (lf 900814494413422636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418129) (lf 131955086458956) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722466349) (lf 9150593984532266614870) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167751181) (lf 3350935) (lf 140750776483860) (lf 5167751181)) (node (lf 516157) (lf 1144019869408149568) (lf 516157) (lf 516157)) (node (lf 15101239497) (lf 7822338313941447966760) (lf 15101239497) (lf 15101239497)) (node (lf 132507192107217) (lf 2056212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1581201) (lf 3457393) (lf 127556503011396) (lf 1581201)) (node (lf 17248559293) (lf 9297915697060171284496) (lf 17248559293) (lf 17248559293)) (node (lf 193520556818524) (lf 8855355985369596788782) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440148023) (lf 16375832692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 57728185999397) (lf 11544059948) (lf 9076843028238220197958) (lf 57728185999397)) (node (lf 1044949476249747652) (lf 100067101294636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798663) (lf 9150593966940080570422) (lf 7986798663) (lf 7986798663)) (node (lf 141304224719085) (lf 1130537662861443182) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3326229) (lf 108861046964236) (lf 1409392645)) (node (lf 31339638579221) (lf 878301994572759086) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080978823225868432) (lf 136354475212896) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 139104396091565) (lf 91269867290632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154255887) (lf 3391821) (lf 936857579513495574) (lf 3154255887)) (node (lf 1564827) (lf 1008918479804039244) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 9150666016837537234984) (lf 680011) (lf 680011)) (node (lf 7852679251) (lf 114359611818006) (lf 7852679251) (lf 7852679251))) (node (node (lf 88253503491431971867082756) (lf 3187075) (lf 17181769832) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 7084369458605781860368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 9150404814656219037748) (lf 876611) (lf 876611)) (node (lf 140204310421687) (lf 17181139000) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3020251147) (lf 13423108168) (lf 1153056760912593012) (lf 3020251147)) (node (lf 59928551661581) (lf 116559910174766) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 9298113881832055013440) (lf 66528037642341) (lf 66528037642341)) (node (lf 140204310388959) (lf 108856348934152) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 9076842996352382992396) (lf 2617368583)) (node (lf 134153036538034) (lf 954870335466537012) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327135158293) (lf 9297933724652820332584) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523751535) (lf 138005219033096) (lf 8523751535) (lf 8523751535))) (node (node (lf 44531361882121) (lf 3490135) (lf 135250937036836) (lf 44531361882121)) (node (lf 8389107765) (lf 1080987068958376032) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 8265042159511796252716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727597867093) (lf 11141341222) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8412526040113556504708) (lf 94568939282476) (lf 140750776483896) (lf 8412526040113556504708)) (node (lf 6912794631) (lf 9371846788543219826704) (lf 6912794631) (lf 6912794631)) (node (lf 1990819) (lf 9371864822732938641460) (lf 1990819) (lf 1990819)) (node (lf 66528306077753) (lf 140750642962500) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 138550545711156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608430249) (lf 9150503904843137646664) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304224751857) (lf 13959299080) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 5033271307) (lf 3309875) (lf 1107963581578018830) (lf 5033271307)) (node (lf 135252212596902) (lf 1080963977066709046) (lf 135252212596902) (lf 135252212596902)) (node (lf 65426780905495) (lf 7896026211044618059816) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374702) (lf 1130531059214909452) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3556941829) (lf 3228003) (lf 1062940778772758566) (lf 3556941829)) (node (lf 8523341871) (lf 105562780467216) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 9372080991117006307372) (lf 16980353237) (lf 16980353237)) (node (lf 136905641074869) (lf 140748629696550) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 127005875364007) (lf 918841536031588368) (lf 1153030369411907652) (lf 127005875364007)) (node (lf 57729259970569) (lf 94569274638376) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 7896071254737473241142) (lf 15638241477) (lf 15638241477)) (node (lf 1153058410315284712) (lf 1071971070926241872) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1062952877763625100) (lf 918826688060915747) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 123158187999296) (lf 1712209) (lf 1712209)) (node (lf 7315742795) (lf 9150593979034708475980) (lf 7315742795) (lf 7315742795)) (node (lf 3162371) (lf 1062957271447273480) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 140753863868424) (lf 1335431)) (node (lf 7717953587) (lf 918841537910636588) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192721) (lf 117661971955796) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016382146554406048989228) (lf 9298240000213807661152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835723) (lf 3473729) (lf 11140382742) (lf 112711552835723)) (node (lf 516147) (lf 963880284506996808) (lf 516147) (lf 516147)) (node (lf 1745097) (lf 9150503887250951602216) (lf 1745097) (lf 1745097)) (node (lf 141303419347177) (lf 138004279394324) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15033958544) (lf 3506547) (lf 127556637229126) (lf 15033958544)) (node (lf 581699) (lf 9297933711458680799248) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 8265105211006091182126) (lf 1843423) (lf 1843423)) (node (lf 69826975031351) (lf 2097307) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10920940888539839889416) (lf 13087653934) (lf 1153055658313941062) (lf 10920940888539839889416)) (node (lf 876619) (lf 116559775957036) (lf 876619) (lf 876619)) (node (lf 16577798375) (lf 9372026953419035902006) (lf 16577798375) (lf 16577798375)) (node (lf 9445872513900345000124) (lf 1108019659154571380) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 130851279847436) (lf 4630683653)) (node (lf 31339638464533) (lf 954870335063883822) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 138554572243056) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 10402332680) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387275) (lf 3539277) (lf 140753058463766) (lf 96216999387275)) (node (lf 2056371) (lf 1144026466477916236) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 7379481350381815316524) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 130852286480406) (lf 16443662547) (lf 16443662547))) (node (node (lf 99517413531813) (lf 3416479) (lf 17181802604) (lf 99517413531813)) (node (lf 125908377247941) (lf 9371765723749927010320) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7527136372163099492404) (lf 1925349) (lf 1925349)) (node (lf 140204310192311) (lf 1130512371275055172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745468587) (lf 13690830915) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 136351119769646) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 9371909865326282195008) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099197104318) (lf 108856348950536) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 9529638926) (lf 11208351879)) (node (lf 1499191) (lf 1080962874132037667) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 6715425583125804515368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523735143) (lf 85221546573836) (lf 8523735143) (lf 8523735143))) (node (node (lf 1225023080250834952) (lf 3473755) (lf 1098968476816965668) (lf 1225023080250834952)) (node (lf 12953559221) (lf 1144037463741677664) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 9298077842039919706156) (lf 8389402717) (lf 8389402717)) (node (lf 68727329300565) (lf 1130511269750145062) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 56628540203047) (lf 756694357259911184) (lf 140751447654456) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 9371864802941729341456) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 9150548929844295155764) (lf 7315726437) (lf 7315726437)) (node (lf 1693419988264484920) (lf 1130517868967493702) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11068532865973856059404) (lf 16643981379) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449747527) (lf 112162400469046) (lf 7449747527) (lf 7449747527)) (node (lf 128108474212521) (lf 8855446071655795523656) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304224686273) (lf 16509747208) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13624270987) (lf 3506485) (lf 1153029266276384782) (lf 13624270987)) (node (lf 31339772813353) (lf 1135014320695902262) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134471) (lf 9297978760649094119464) (lf 14430134471) (lf 14430134471)) (node (lf 62129856946281) (lf 1107970729880502284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832446984211) (lf 3178857) (lf 1153049059096592422) (lf 47832446984211)) (node (lf 12819292335) (lf 117657408552976) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 9297969756748374245422) (lf 6510338135) (lf 6510338135)) (node (lf 134705544077493) (lf 13154607172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8486322024707362447522) (lf 1080943082922860560) (lf 1153035866970128452) (lf 8486322024707362447522)) (node (lf 12101532530700077023240) (lf 105564391079976) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906676901) (lf 9371810780636921724982) (lf 15906676901) (lf 15906676901)) (node (lf 1007731) (lf 140751448268880) (lf 1007731) (lf 1007731))) (node (node (lf 11142112669538808283150) (lf 1008913530189774888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436448785) (lf 139650862661696) (lf 5436448785) (lf 5436448785)) (node (lf 16040943819) (lf 9298239989218691383372) (lf 16040943819) (lf 16040943819)) (node (lf 3260675) (lf 140750642249736) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 140750776483848) (lf 90119)) (node (lf 96218744414351) (lf 878297596391964716) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 131954818023496) (lf 6510223377) (lf 6510223377)) (node (lf 62129722712109) (lf 9150593983432754987092) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5167489035) (lf 3277113) (lf 90163711868948) (lf 5167489035)) (node (lf 35737953542185) (lf 954868685058244672) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430150857) (lf 7822320299542938452008) (lf 14430150857) (lf 14430150857)) (node (lf 1657386792662171752) (lf 10403037198) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1269907) (lf 3359083) (lf 15838576696) (lf 1269907)) (node (lf 1441187619047702584) (lf 139647641436176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1040479) (lf 9371765740242601426990) (lf 1040479) (lf 1040479)) (node (lf 9298276040562678857908) (lf 16846028880) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 31338833174565) (lf 1134996725959720976) (lf 1153055658179723332) (lf 31338833174565)) (node (lf 14027399367) (lf 123156577386536) (lf 14027399367) (lf 14027399367)) (node (lf 7449944167) (lf 9371864823832450269238) (lf 7449944167) (lf 7449944167)) (node (lf 2056427) (lf 1108013062084804712) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3408145) (lf 1098955282677137420) (lf 1597587)) (node (lf 12148170899) (lf 1080971124496269356) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 139652204838996) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127639757) (lf 9372063014101892137072) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774698310208405636) (lf 3195205) (lf 15570108438) (lf 774698310208405636)) (node (lf 1564861) (lf 1135017065582231619) (lf 1564861) (lf 1564861)) (node (lf 2040009) (lf 9298113868637915480104) (lf 2040009) (lf 2040009)) (node (lf 1153054011731837160) (lf 91269867290646) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 417827) (lf 3342711) (lf 130855843250256) (lf 417827)) (node (lf 1663171) (lf 6715425569931664982032) (lf 1663171) (lf 1663171)) (node (lf 17248821457) (lf 9371954891426951331886) (lf 17248821457) (lf 17248821457)) (node (lf 136905775538359) (lf 127553751547960) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127554691580068) (lf 12215148598) (lf 1153051260938453072) (lf 127554691580068)) (node (lf 1053954476615417994) (lf 138550008840236) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 9298059838636526469184) (lf 16040911015) (lf 16040911015)) (node (lf 14093884496544902529086) (lf 140754334695542) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 107763146522757) (lf 3522845) (lf 1044912086343680012) (lf 107763146522757)) (node (lf 93091568025198314593337380) (lf 878301994975412276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 6641602578033813061672) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 138001997414408) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95667176464522) (lf 3375445) (lf 107763145932836) (lf 95667176464522)) (node (lf 1548349) (lf 1117009266760155220) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 8264961094718503436332) (lf 2056415) (lf 2056415)) (node (lf 9224480056519836713138) (lf 17181138966) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905424130181) (lf 3359103) (lf 1044942872669356088) (lf 125905424130181)) (node (lf 8412670170696942895236) (lf 9371810759746200797200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 9298023803242437673012) (lf 1990887) (lf 1990887)) (node (lf 9150697582724241866934) (lf 1130533261996294212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15771984011) (lf 14362001475) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323589) (lf 109963242962996) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487591464) (lf 9298239982621621616704) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304359002305) (lf 11140382728) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740061023700435124228) (lf 3457325) (lf 114358739402766) (lf 9740061023700435124228)) (node (lf 65424633159703) (lf 1135014320561684532) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 8264952085320225423400) (lf 14832804037) (lf 14832804037)) (node (lf 132507192058031) (lf 85221546852364) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358941237388) (lf 3440993) (lf 11140530214) (lf 114358941237388)) (node (lf 16980091053) (lf 1135043458626453624) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 8855446056262632734764) (lf 8389369933) (lf 8389369933)) (node (lf 139104664576213) (lf 1130531060959739942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100617059377319) (lf 878297594512916496) (lf 140753998102584) (lf 100617059377319)) (node (lf 57729259987013) (lf 9298167898639304491024) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 9371954894725486215220) (lf 7315693637) (lf 7315693637)) (node (lf 141303956300009) (lf 1130538759688732742) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 130304812884133) (lf 17046683683) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698319) (lf 136351656640566) (lf 7449698319) (lf 7449698319)) (node (lf 9150666052579048063176) (lf 8265096220299510841420) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141303419248833) (lf 127550328602632) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1107999865461932040) (lf 1106053)) (node (lf 1071961176664260774) (lf 878301994438541356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 116561923440716) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722662957) (lf 9372062998708729348180) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 42334217707533) (lf 3440955) (lf 936856480001851412) (lf 42334217707533)) (node (lf 11511056563710617616424) (lf 1116998271643877440) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843415) (lf 9150485872852442087464) (lf 1843415) (lf 1843415)) (node (lf 1657386792527921232) (lf 140747891392526) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 156136825651220) (lf 3285391) (lf 2097208) (lf 156136825651220)) (node (lf 175926223028280) (lf 7822176171160722800656) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 9298059828740921819182) (lf 1843297) (lf 1843297)) (node (lf 66528440377399) (lf 16846258284) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 57728185999399) (lf 11275624488) (lf 9076734941847163109446) (lf 57728185999399)) (node (lf 128107132035269) (lf 139649252048936) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 8855401025763917086774) (lf 7986864231) (lf 7986864231)) (node (lf 14020088513050675216444) (lf 1130537662727225452) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 91268860657676) (lf 1409359877)) (node (lf 16308920467) (lf 1135014320024813612) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353681) (lf 138552827412566) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057823949) (lf 135250333098102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891648401540) (lf 3211591) (lf 936856480001851414) (lf 918828891648401540)) (node (lf 2056381) (lf 954875284275494988) (lf 2056381) (lf 2056381)) (node (lf 1007709) (lf 9150593959243499175976) (lf 1007709) (lf 1007709)) (node (lf 1153054011597586640) (lf 16844783638) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1466531) (lf 3449251) (lf 130857453863016) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 8855247882485865283600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 7084369478396991160372) (lf 843877) (lf 843877)) (node (lf 136905775440055) (lf 138005084799032) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15570641060) (lf 12886237248) (lf 1153055660595642472) (lf 15570641060)) (node (lf 59928820162629) (lf 105564793733166) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 9371864829330008408128) (lf 1908841) (lf 1908841)) (node (lf 141304358953199) (lf 78069083783176) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 9076689873965052117004) (lf 2617319431)) (node (lf 134702322573477) (lf 900827139937992756) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 7822194198753371848744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856929839) (lf 138004279394312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9346855575561) (lf 3539285) (lf 129753378816036) (lf 9346855575561)) (node (lf 8389140541) (lf 1008923977362178134) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 9371765739143089799212) (lf 1728667) (lf 1728667)) (node (lf 66528306159669) (lf 16845668388) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8412526040113757855906) (lf 3473791) (lf 1044943972181000248) (lf 8412526040113757855906)) (node (lf 6912811079) (lf 8855337954478412857360) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 7896125296833490157620) (lf 1925315) (lf 1925315)) (node (lf 66528440393833) (lf 1130537660042870852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 59926403964965) (lf 15033172035) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 123157382692916) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404841) (lf 9372081002112122585152) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304358904033) (lf 458760) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9740205152083120300038) (lf 3457327) (lf 135249460641806) (lf 9740205152083120300038)) (node (lf 104465887019174) (lf 954870335600754742) (lf 104465887019174) (lf 104465887019174)) (node (lf 1761367) (lf 7379517376979811090472) (lf 1761367) (lf 1761367)) (node (lf 1144046262788374758) (lf 936833944040112140) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 115460667555987) (lf 3539297) (lf 134151559610406) (lf 115460667555987)) (node (lf 8523358271) (lf 95667175669776) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 9150666019036560490540) (lf 15101305037) (lf 15101305037)) (node (lf 139104933028053) (lf 1130537658029604902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 127005875314855) (lf 878307490117713936) (lf 8781541999571487998020) (lf 127005875314855)) (node (lf 57729259986953) (lf 9298275985030361579536) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 9372080995515052818484) (lf 6778560549) (lf 6778560549)) (node (lf 17249018101) (lf 1044949473161969744) (lf 17249018101) (lf 17249018101))) (node (node (lf 1062944631225090188) (lf 774711505823563816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423588385046542) (lf 112163071557696) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9150666052579047833768) (lf 9150548943038434689100) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 9482770506746634698944) (lf 891820483057057800) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 140753058463752) (lf 1597573)) (node (lf 8781505959233624260750) (lf 900814488306475052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 136353133035596) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792429613) (lf 9150666042126304673878) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81000834017446539126980612) (lf 3375425) (lf 140751447654420) (lf 81000834017446539126980612)) (node (lf 499763) (lf 918844288233209928) (lf 499763) (lf 499763)) (node (lf 16711950549) (lf 7896125290236420390952) (lf 16711950549) (lf 16711950549)) (node (lf 141303419363561) (lf 16844783636) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1843345) (lf 3482023) (lf 134153572876356) (lf 1843345)) (node (lf 140750441922748) (lf 9371702673355143708688) (lf 140750441922748) (lf 140750441922748)) (node (lf 1585320401457348688) (lf 9150503890549486485550) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975260759) (lf 16846323828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727112224777) (lf 13087637548) (lf 1153049061244076102) (lf 57727112224777)) (node (lf 1663051) (lf 105564659515436) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 9298167919530025418806) (lf 7986798631) (lf 7986798631)) (node (lf 141304224719069) (lf 1108016360619688046) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 114358605185036) (lf 2483134469)) (node (lf 64325255864371) (lf 900815587818102830) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069898653840) (lf 138553498501216) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057627309) (lf 137999849668616) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3154239499) (lf 3440973) (lf 1044949469739221014) (lf 3154239499)) (node (lf 2056383) (lf 1080976073842098252) (lf 2056383) (lf 2056383)) (node (lf 12765696389844770111562) (lf 9298239969427482083368) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 7852679219) (lf 127553751547926) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 3219847) (lf 130857722298476) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 8264961079325340647440) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 9297978767246163886132) (lf 942147) (lf 942147)) (node (lf 135805995245751) (lf 17181925432) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7181017131) (lf 13422362691) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114947140) (lf 117659421818926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 9371900858127027437632) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445881521099734106334) (lf 114354578161672) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 1153049057351761932) (lf 2617434119)) (node (lf 134152566751396) (lf 963877534721294388) (lf 134152566751396) (lf 134152566751396)) (node (lf 64327135043605) (lf 9371720700947792756776) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 17181138952) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1224988445433233416) (lf 3359067) (lf 17181212708) (lf 1224988445433233416)) (node (lf 499757) (lf 1117015860944044067) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 7822338316140471222316) (lf 1810525) (lf 1810525)) (node (lf 68727597867061) (lf 16845684774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368103) (lf 116561319460899) (lf 1044949469739221048) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8265060158517142978576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 8265096207105371308084) (lf 1597603) (lf 1597603)) (node (lf 1693419988264583272) (lf 140750642700356) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11068316684945203691532) (lf 16107724912) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132620) (lf 139650057355316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 9298077857433082495048) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224751841) (lf 15570108424) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9597722763) (lf 3375413) (lf 140747018272782) (lf 9597722763)) (node (lf 135252682399910) (lf 1116992774085738550) (lf 135252682399910) (lf 135252682399910)) (node (lf 12618104422856248672326) (lf 8264961092519480180776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1144046262788341934) (lf 1130533258238197772) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5704425477) (lf 3260771) (lf 140748628885542) (lf 5704425477)) (node (lf 12953575607) (lf 109960827043856) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 7379508373079091216430) (lf 16980353229) (lf 16980353229)) (node (lf 139104664461525) (lf 140754334040102) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005338427527) (lf 954842291477438480) (lf 8560226106682844512324) (lf 127005338427527)) (node (lf 57729796874249) (lf 95668786282536) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 8265006136212335362102) (lf 15638241445) (lf 15638241445)) (node (lf 2056315) (lf 1098992668690514000) (lf 2056315) (lf 2056315))) (node (node (lf 1433647) (lf 918826693899681832) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 131954281152576) (lf 5436448841) (lf 5436448841)) (node (lf 109412288176133265261412394) (lf 9298167931624653324364) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3187075) (lf 1071964470836232200) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 140753998102536) (lf 1597575)) (node (lf 7717969971) (lf 954870334929666092) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824868412175078228012) (lf 9372026976508780085344) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 95117487743109) (lf 3506497) (lf 936839987327189014) (lf 95117487743109)) (node (lf 516139) (lf 1080973869248479267) (lf 516139) (lf 516139)) (node (lf 2040021) (lf 9298077839840896450600) (lf 2040021) (lf 2040021)) (node (lf 132507057856721) (lf 138004547862548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1335331) (lf 3178869) (lf 134153707094086) (lf 1335331)) (node (lf 614467) (lf 7379481334988652527632) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 8855401021365870575662) (lf 15101321425) (lf 15101321425)) (node (lf 65427854778423) (lf 2097403) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10920940896786378440712) (lf 12080021539) (lf 1153056757825585222) (lf 10920940896786378440712)) (node (lf 614411) (lf 117659287601196) (lf 614411) (lf 614411)) (node (lf 15638257863) (lf 9298276005921082507318) (lf 15638257863) (lf 15638257863)) (node (lf 9445872513899808129212) (lf 1130538762775740532) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 134149814779916) (lf 4630814725)) (node (lf 64325255864357) (lf 1008913530592428078) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718215763) (lf 139654083887216) (lf 7718215763) (lf 7718215763)) (node (lf 139104127393965) (lf 16844783624) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96216999387271) (lf 3359055) (lf 140753863868438) (lf 96216999387271)) (node (lf 1400987) (lf 1144026468625399884) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 8264925065921484406828) (lf 2056413) (lf 2056413)) (node (lf 16443662515) (lf 138004682096662) (lf 16443662515) (lf 16443662515))) (node (node (lf 95119098552453) (lf 3441021) (lf 17181818990) (lf 95119098552453)) (node (lf 117111747289221) (lf 7822284257551779889168) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 7822284277342989189172) (lf 1990885) (lf 1990885)) (node (lf 135805189939383) (lf 936856485035114564) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11611234443) (lf 13691805772) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 138550143057966) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487820872) (lf 9150593972437638709312) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9408965512754617893054) (lf 114354578178056) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 90169483231246) (lf 13355835527)) (node (lf 31339772796951) (lf 1080962877555081268) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 7084360464600666636328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523735087) (lf 738675560435449868) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 3490139) (lf 140748494667812) (lf 9731956877)) (node (lf 12953559213) (lf 1117024657037197347) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 8265096202707324796972) (lf 794717) (lf 794717)) (node (lf 68727329169461) (lf 891803996086911014) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88858040197222780681601030) (lf 774708755769425936) (lf 140753058463800) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 8855391997673941401616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 9371909858729212428340) (lf 7852597349) (lf 7852597349)) (node (lf 1693419988130267192) (lf 1044943975603830854) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 11068532865973856010252) (lf 16644595832) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436399631) (lf 116560447045686) (lf 5436399631) (lf 5436399631)) (node (lf 136905372803273) (lf 9150593976835685220424) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304224555201) (lf 2097160) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7453250302387237781643) (lf 3522869) (lf 9076734911060837531662) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 1144021519950659638) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038151) (lf 9371765736944066543656) (lf 14967038151) (lf 14967038151)) (node (lf 62129856946257) (lf 140747891376140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832446984199) (lf 3211625) (lf 13153894456) (lf 47832446984199)) (node (lf 17114325175) (lf 123154966773776) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 7084369475098456277038) (lf 794719) (lf 794719)) (node (lf 9298276040563618513108) (lf 16845930564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8486285992611741450374) (lf 1080971122617221136) (lf 9076843027138708570180) (lf 8486285992611741450374)) (node (lf 12101532530700077006856) (lf 109962437656616) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443547845) (lf 8265042165009354391606) (lf 16443547845) (lf 16443547845)) (node (lf 1007723) (lf 140754334384208) (lf 1007723) (lf 1007723))) (node (node (lf 11142328850567594852390) (lf 1080956280485314600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223433) (lf 112163608428616) (lf 6510223433) (lf 6510223433)) (node (lf 9224444023324234301610) (lf 9372026965513663807564) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293443) (lf 936857579513495560) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 1044949469739221000) (lf 548871)) (node (lf 131403384971431) (lf 810742501865848876) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 136352864600136) (lf 7583965201) (lf 7583965201)) (node (lf 68726792478797) (lf 9298167936022699835476) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140957189) (lf 3326265) (lf 140748494503956) (lf 1140957189)) (node (lf 66524816023605) (lf 954870336271843392) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711868629) (lf 7896107275837910876200) (lf 16711868629) (lf 16711868629)) (node (lf 13577312605488510992464) (lf 16845488142) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269899) (lf 3178861) (lf 15972810808) (lf 1269899)) (node (lf 1441187619047702584) (lf 6346436645261274316816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 7527136368864564609070) (lf 17114603743) (lf 17114603743)) (node (lf 2023543) (lf 15570526312) (lf 2023543) (lf 2023543))) (node (node (lf 22542605918217) (lf 1134986279256612880) (lf 1153056757691367492) (lf 22542605918217)) (node (lf 128107132035271) (lf 131952670539816) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 8265096208204882935862) (lf 7986815079) (lf 7986815079)) (node (lf 2072701) (lf 1130538761970434152) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 9395421196) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 1116987276527599660) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579089) (lf 123159664394326) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104127639725) (lf 9372081032898448162936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918813498284261508) (lf 3293509) (lf 16509747222) (lf 918813498284261508)) (node (lf 1548467) (lf 1135017070347386952) (lf 1548467) (lf 1548467)) (node (lf 1117015867253227720) (lf 9371900844932887904296) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1085498367919587536) (lf 137999849668630) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351843) (lf 3375481) (lf 134154378182736) (lf 1351843)) (node (lf 1728707) (lf 7084360451406527102992) (lf 1728707) (lf 1728707)) (node (lf 1843409) (lf 9298239972726016966702) (lf 1843409) (lf 1843409)) (node (lf 140204444672231) (lf 138004279394360) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 127554691580068) (lf 12214362166) (lf 1153055658985029712) (lf 127554691580068)) (node (lf 1679437) (lf 139649520484396) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 8265060184905422045248) (lf 16577781959) (lf 16577781959)) (node (lf 14093884496544902398014) (lf 9395339272) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1107962482066391052) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 864790088797028387) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 6715389554328785485864) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 114357464334344) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95667176464518) (lf 3391829) (lf 108862657576996) (lf 95667176464518)) (node (lf 4362575925) (lf 1135023665269669972) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 8855256905078282829868) (lf 1826971) (lf 1826971)) (node (lf 2007157) (lf 747687708499165220) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 3383707) (lf 1062957271447273528) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 7527172381168909221904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 9371810779537410097204) (lf 1892547) (lf 1892547)) (node (lf 9372063017957162926262) (lf 1071964473856475204) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8633859947400709554314) (lf 14362894422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 112162266251316) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205353373736) (lf 9372026958916594040896) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304358969585) (lf 91263223513096) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740205138888510980100) (lf 3506477) (lf 127552879132686) (lf 9740205138888510980100)) (node (lf 93696104730989123407855654) (lf 1144021519816441908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482325) (lf 8855247895680004816936) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735727) (lf 882790748511567884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 3473761) (lf 107763280150566) (lf 1543675923)) (node (lf 1564735) (lf 1144052856904466556) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 9150593961442522431532) (lf 761933) (lf 761933)) (node (lf 139104664576181) (lf 1130533259983028262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96218610196615) (lf 810737552788455440) (lf 7674737355146901635140) (lf 96218610196615)) (node (lf 40136939708425) (lf 9371954874934276915216) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 9298239976024551850036) (lf 7315693605) (lf 7315693605)) (node (lf 17249018103) (lf 140750777180230) (lf 17249018103) (lf 17249018103))) (node (node (lf 130303739076749) (lf 17046986878) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375923727) (lf 138550679928886) (lf 6375923727) (lf 6375923727)) (node (lf 9150666052579048063144) (lf 8855392030659290234956) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 9482770506747171700960) (lf 129749620293640) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 140751447654408) (lf 1138821)) (node (lf 1071952929991475342) (lf 864785697394393132) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 117661435084876) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930637) (lf 9372081013107238862932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3020005381) (lf 3506491) (lf 140750642249748) (lf 3020005381)) (node (lf 11511308769138242404404) (lf 1135012670153392192) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1761481) (lf 9298059825442386935848) (lf 1761481) (lf 1761481)) (node (lf 132507192107241) (lf 137999715434516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 156136825651212) (lf 3375473) (lf 108864805060676) (lf 156136825651212)) (node (lf 175926223011896) (lf 8264898028930557345808) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 7822338317239982850094) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69827109511255) (lf 15973179502) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57727112241161) (lf 13087604776) (lf 1153035867104346182) (lf 57727112241161)) (node (lf 15638012101) (lf 95669054717996) (lf 15638012101) (lf 15638012101)) (node (lf 7449927751) (lf 9371909859828724056118) (lf 7449927751) (lf 7449927751)) (node (lf 14020088513050138345532) (lf 140754334613612) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 9395699724) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 1144021519279570988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080987069898653896) (lf 139652339056726) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823917) (lf 16844488712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3293511) (lf 1044942872669356054) (lf 1171471)) (node (lf 1564851) (lf 963882483530252364) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 9298167911833444024360) (lf 778323) (lf 778323)) (node (lf 1990771) (lf 138001863180310) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 3506553) (lf 134155988795496) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9297969740255699828752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 7896026217641687826484) (lf 827459) (lf 827459)) (node (lf 136905775308983) (lf 135250333057080) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1400875) (lf 12885450816) (lf 1153056760107286632) (lf 1400875)) (node (lf 44535388872717) (lf 109962840309806) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 8265096213702441074752) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358887647) (lf 140747017928712) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 9076734909961325903884) (lf 4764803079)) (node (lf 103366241173668) (lf 918841538447507508) (lf 103366241173668) (lf 103366241173668)) (node (lf 1744981) (lf 8264916056523206393896) (lf 1744981) (lf 1744981)) (node (lf 7584211047) (lf 138004682096648) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361898509) (lf 3359063) (lf 130852890460196) (lf 44531361898509)) (node (lf 4094074925) (lf 1135024766928781398) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 8265006130714777223212) (lf 2056395) (lf 2056395)) (node (lf 68727329415253) (lf 137999715598372) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8412490009117514285188) (lf 3506559) (lf 1062958370958917688) (lf 8412490009117514285188)) (node (lf 6912925767) (lf 9150485859658302554128) (lf 6912925767) (lf 6912925767)) (node (lf 1925283) (lf 8265060178308352278580) (lf 1925283) (lf 1925283)) (node (lf 66528440393785) (lf 1107993270875504708) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 59926403964941) (lf 15033983072) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 131953475846196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915977) (lf 7822338331533634011208) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304358904001) (lf 13153894408) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9740205152083120300036) (lf 3506479) (lf 17181032462) (lf 9740205152083120300036)) (node (lf 1107989974220161190) (lf 963877534855512118) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426781003847) (lf 7527091329569755938856) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372026984762366017710) (lf 1130517865075179532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3556941843) (lf 3162467) (lf 135251071254566) (lf 3556941843)) (node (lf 4228309039) (lf 98965710602256) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 9372026947921477763116) (lf 16980386013) (lf 16980386013)) (node (lf 139104933028021) (lf 1107976778201088038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 127004935774343) (lf 900799095143686160) (lf 9002902928456405270596) (lf 127004935774343)) (node (lf 57729796874309) (lf 9372062961325334003728) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 7527136373262611120182) (lf 15906709733) (lf 15906709733)) (node (lf 16712114409) (lf 1130531063778312272) (lf 16712114409) (lf 16712114409))) (node (node (lf 1062952877763674252) (lf 810740302842593320) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407054862) (lf 116561118134336) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9150666052578913616040) (lf 9371909871923351961676) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 9482770504547611443392) (lf 936856480001851400) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1099008059235991560) (lf 1138823)) (node (lf 1466419) (lf 900827139401121836) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 138552156323916) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792233005) (lf 9372026971011221946454) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 3408193) (lf 140753863868436) (lf 95117487743115)) (node (lf 499755) (lf 954873077803057219) (lf 499755) (lf 499755)) (node (lf 1843413) (lf 8265060171711282511912) (lf 1843413) (lf 1843413)) (node (lf 132507192074449) (lf 107762541953044) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1843393) (lf 3539313) (lf 17181474884) (lf 1843393)) (node (lf 1597507) (lf 6641602564839673528336) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 8265096203806836424750) (lf 193520556818512) (lf 193520556818512)) (node (lf 69826975260727) (lf 16510050422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57728185999369) (lf 11677319203) (lf 9003074066341757288518) (lf 57728185999369)) (node (lf 630859) (lf 109962706092076) (lf 630859) (lf 630859)) (node (lf 6912794663) (lf 9371954895824997842998) (lf 6912794663) (lf 6912794663)) (node (lf 9445872513900345131228) (lf 1130538762373087342) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 127552744914956) (lf 4630618117)) (node (lf 29140480991253) (lf 918829992434565166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898621072) (lf 139653010145376) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104127590605) (lf 1269768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 3457357) (lf 1098992666072973334) (lf 3154239495)) (node (lf 1466539) (lf 1117004870861127756) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 9372026945722454507560) (lf 1827037) (lf 1827037)) (node (lf 111830139851395719213236274) (lf 138004279394326) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88255274414891845003001860) (lf 3375485) (lf 134156257230956) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 8855256889685120040976) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 9371765743541136310324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310323415) (lf 891820488761327684) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7181033515) (lf 13423370312) (lf 7181033515) (lf 7181033515)) (node (lf 100344237589254090412032012) (lf 123156980039726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 8265105220901695832128) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445881521099734106302) (lf 180232) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 1153051256375050252) (lf 4764917767)) (node (lf 1098981675319574692) (lf 1008905279020367907) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12544308438262509879364) (lf 6641611585233067819048) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584210991) (lf 17181925384) (lf 7584210991) (lf 7584210991))) (node (node (lf 1225023080250851340) (lf 3391835) (lf 1044925280483213348) (lf 1225023080250851340)) (node (lf 8389107757) (lf 1117015865977405536) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 7896125292435443646508) (lf 6510321749) (lf 6510321749)) (node (lf 66528306044981) (lf 91269867438118) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 30239724216359) (lf 9664225296) (lf 1071971067906097208) (lf 30239724216359)) (node (lf 1035945575462789314) (lf 8855355968876922372112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 8855392017465150701620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 13872496543863466164280) (lf 140754334285892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11068532865973856059428) (lf 16643981347) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854107422429315212) (lf 105565330604086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388457) (lf 9371864833728054919240) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304224751809) (lf 15972810760) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13624254603) (lf 3391797) (lf 8707745986390446866446) (lf 13624254603)) (node (lf 1107989974220161190) (lf 1116999922186387510) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12617996332616565440534) (lf 8855256902879259574312) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1144045712696983726) (lf 1098963530625744908) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704687637) (lf 3309923) (lf 7674728331454972461094) (lf 5704687637)) (node (lf 12953575599) (lf 112159850332176) (lf 12953575599) (lf 12953575599)) (node (lf 1135030266232471756) (lf 8264952088618760306734) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139104664461493) (lf 1269816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005875298439) (lf 954870333050617872) (lf 9002947964452679057476) (lf 127005875298439)) (node (lf 12101532530700077023300) (lf 98967321215016) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16443613413) (lf 9150449851752004452406) (lf 16443613413) (lf 16443613413)) (node (lf 1024123) (lf 1130537660848177232) (lf 1024123) (lf 1024123))) (node (node (lf 61026049810471) (lf 918841537642201128) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223437) (lf 136352327729216) (lf 6510223437) (lf 6510223437)) (node (lf 16040960235) (lf 9371954907919625748556) (lf 16040960235) (lf 16040960235)) (node (lf 3195139) (lf 1098986069003108360) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 78074720927756) (lf 1204363)) (node (lf 7717937171) (lf 963877534184423468) (lf 7717937171) (lf 7717937171)) (node (lf 132505178579145) (lf 131955623329876) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091627) (lf 9298276029010826690656) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112709673787525) (lf 3522881) (lf 458774) (lf 112709673787525)) (node (lf 1007679) (lf 1080973869248479299) (lf 1007679) (lf 1007679)) (node (lf 16711950537) (lf 9371864816135868874792) (lf 16711950537) (lf 16711950537)) (node (lf 141303419347153) (lf 138004682096660) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 303139) (lf 3309941) (lf 17181491270) (lf 303139)) (node (lf 680003) (lf 7822203192758487072784) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 9371909855430677545006) (lf 15101305041) (lf 15101305041)) (node (lf 113039213253971786519593014) (lf 138001863180344) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10920940896786378424328) (lf 12080930868) (lf 9003056057440805912656) (lf 10920940896786378424328)) (node (lf 15772262603) (lf 123156845821996) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 9372062982216054931510) (lf 15638257831) (lf 15638257831)) (node (lf 9335178535360133824700) (lf 140753864188020) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 135249326424076) (lf 11074117765)) (node (lf 64325255864341) (lf 1080971124630487086) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151123) (lf 138555109113976) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368016167116) (lf 107762541953032) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783705509597364358) (lf 3457359) (lf 91270471270436) (lf 783705509597364358)) (node (lf 2056363) (lf 963886881576763476) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 7527082324569524437036) (lf 1810587) (lf 1810587)) (node (lf 16577880275) (lf 138005084798998) (lf 16577880275) (lf 16577880275))) (node (node (lf 125905692598437) (lf 3473789) (lf 17181868148) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 8855301925681393827856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 8265006135112823734324) (lf 1876163) (lf 1876163)) (node (lf 9372063017957968363734) (lf 1130517868833275972) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15772000427) (lf 14228414548) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 139649654702126) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487820840) (lf 9298167925027583557696) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304359002361) (lf 127550328324104) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 9076536752677232869390) (lf 13356032135)) (node (lf 31339772698647) (lf 1080971125033140276) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509764628) (lf 7379508369780556333096) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140203907735787) (lf 747682759690207244) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114908697059469) (lf 3318163) (lf 8707745998485074772004) (lf 114908697059469)) (node (lf 16980123837) (lf 1117024662070427760) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 8265105209906579554348) (lf 6241820749) (lf 6241820749)) (node (lf 112434528969722038816768052) (lf 1130512369261789222) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88859811084653856798556166) (lf 774698305241579536) (lf 1099008059235991608) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 9298113855443775946768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 8855446060660679245876) (lf 7047258181) (lf 7047258181)) (node (lf 141303956300021) (lf 1130531063107223622) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 95119232770189) (lf 16912449571) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747471) (lf 117659958689846) (lf 7449747471) (lf 7449747471)) (node (lf 136905372803241) (lf 9372026963314640552008) (lf 136905372803241) (lf 136905372803241)) (node (lf 141303956250849) (lf 107756703383560) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1155085) (lf 3359031) (lf 1153035863346249742) (lf 1155085)) (node (lf 35737953558569) (lf 900825489529700416) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650887) (lf 8265006128515753967656) (lf 16577650887) (lf 16577650887)) (node (lf 62129856913489) (lf 140754333827084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1252030384766599174) (lf 3228009) (lf 13288128568) (lf 1252030384766599174)) (node (lf 17114325167) (lf 131951059927056) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 7896026214343152943150) (lf 8523620447) (lf 8523620447)) (node (lf 9298276040563618513076) (lf 13288824902) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8486322021408760414342) (lf 1116982327450206224) (lf 1153049061109858372) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 112161460944936) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 7896125297933001785398) (lf 16443547813) (lf 16443547813)) (node (lf 2072827) (lf 1130533264412213352) (lf 2072827) (lf 2072827))) (node (node (lf 11142328842320922066958) (lf 1080971124227833896) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7583965257) (lf 116561655005256) (lf 7583965257) (lf 7583965257)) (node (lf 1941613) (lf 9372062994310682837068) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 1044943972181000200) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 1071971067906097160) (lf 548883)) (node (lf 131403384938639) (lf 878300894926897196) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 138551887888456) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930661) (lf 9371954912317672259668) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3020038157) (lf 3359035) (lf 458772) (lf 3020038157)) (node (lf 66524279119913) (lf 963875884313002048) (lf 66524279119913) (lf 66524279119913)) (node (lf 1761493) (lf 8265042157312772997160) (lf 1761493) (lf 1761493)) (node (lf 1657386792662171728) (lf 891790799799894030) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 156134677839884) (lf 3195245) (lf 16375513144) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 6715371526736136437776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 8265006131814288850990) (lf 17114587351) (lf 17114587351)) (node (lf 69827109511283) (lf 16846225512) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 57727112241189) (lf 1135014318145765392) (lf 8560226107782356140102) (lf 57727112241189)) (node (lf 15638012103) (lf 136350717116456) (lf 15638012103) (lf 15638012103)) (node (lf 7047274567) (lf 9150539923744552026166) (lf 7047274567) (lf 7047274567)) (node (lf 68727329366109) (lf 140753058881640) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 3490065) (lf 90169349013516) (lf 1089541)) (node (lf 12282388627) (lf 1116999921515298860) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 131955757547606) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307900154029) (lf 85221547401228) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 3342661) (lf 2097174) (lf 918828891648401546)) (node (lf 1548459) (lf 1144024264971190339) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 8265105207707556298792) (lf 778333) (lf 778333)) (node (lf 1153054011731837136) (lf 1269782) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1368227) (lf 3408249) (lf 17181573200) (lf 1368227)) (node (lf 1613893) (lf 7379508356586416799760) (lf 1613893) (lf 1613893)) (node (lf 2105569) (lf 9298276001523035996206) (lf 2105569) (lf 2105569)) (node (lf 140204444672215) (lf 130852286480440) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127554691580068) (lf 13087719478) (lf 1153056758496673872) (lf 127554691580068)) (node (lf 59928551710789) (lf 98967723868206) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 8855355995265201438784) (lf 16577781927) (lf 16577781927)) (node (lf 14093884496544365527102) (lf 76969572139016) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 140746884055052) (lf 1006706695)) (node (lf 93091568025196665124454420) (lf 864790095440904244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 7379472340983537303592) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 138002668584968) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95667109314694) (lf 3424597) (lf 114360215797796) (lf 95667109314694)) (node (lf 4362575917) (lf 1135023667417153620) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 9150404810258172526636) (lf 1728715) (lf 1728715)) (node (lf 68727597867123) (lf 1130494776941264932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125906229502117) (lf 3408255) (lf 140750642249784) (lf 125906229502117)) (node (lf 1630279) (lf 7822320286348798918672) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 7527172400960118521908) (lf 1892515) (lf 1892515)) (node (lf 9372058511608756486326) (lf 1130534361507938372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1417261) (lf 15033172003) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 116560312827956) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 9298276011418640646208) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304358969569) (lf 1062940778772611080) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 130851414065166) (lf 79791760605864921497911300)) (node (lf 135801968418983) (lf 864791194952532022) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416773) (lf 9297969753449839362088) (lf 16443416773) (lf 16443416773)) (node (lf 140203773485231) (lf 1130511268005314572) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422724115) (lf 3490145) (lf 114360350015526) (lf 3422724115)) (node (lf 4362592311) (lf 92368640737296) (lf 4362592311) (lf 4362592311)) (node (lf 1024093) (lf 9298167914032467279916) (lf 1024093) (lf 1024093)) (node (lf 134706483601589) (lf 1071947981182058534) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 127005338443943) (lf 878300893047848976) (lf 8560181070686570725444) (lf 127005338443943)) (node (lf 57729796874311) (lf 9150666003643397701648) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 9372026952319524274228) (lf 7852564549) (lf 7852564549)) (node (lf 16712130793) (lf 140750776918086) (lf 16712130793) (lf 16712130793))) (node (node (lf 846771849111306380) (lf 17046683715) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449665551) (lf 139650191573046) (lf 7449665551) (lf 7449665551)) (node (lf 8855486620552901755048) (lf 8265105227498765598796) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 9482770506747171700928) (lf 135247849521160) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1099005860212703240) (lf 1204357)) (node (lf 1071961176664260750) (lf 878307491996762156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 123158993305676) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930605) (lf 8855446079352376918102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167489029) (lf 3522875) (lf 936857579513495572) (lf 5167489029)) (node (lf 11511308765289750364200) (lf 1135014321366990912) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2040023) (lf 9371846801737359360040) (lf 2040023) (lf 2040023)) (node (lf 141303419363565) (lf 1269780) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1279072875734794252) (lf 3408241) (lf 114362363281476) (lf 1279072875734794252)) (node (lf 17248559295) (lf 9150341744470226436112) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 8265060175009817395246) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69827109511223) (lf 16846274670) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 31338833158153) (lf 11543085091) (lf 9003056051943247773766) (lf 31338833158153)) (node (lf 15638077641) (lf 98967589650476) (lf 15638077641) (lf 15638077641)) (node (lf 7449927719) (lf 8855446061760190873654) (lf 7449927719) (lf 7449927719)) (node (lf 114852565098911132447113276) (lf 1099009161364930670) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 107761535320076) (lf 4630585349)) (node (lf 1482805) (lf 878300895061114926) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 131956428636256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104396091597) (lf 16844505096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140973575) (lf 3457353) (lf 140750642249750) (lf 1140973575)) (node (lf 1564843) (lf 1008918477656555596) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 9371954888128416448552) (lf 778315) (lf 778315)) (node (lf 7986913395) (lf 108862053597206) (lf 7986913395) (lf 7986913395))) (node (node (lf 29140078370853) (lf 3539321) (lf 135255500439656) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 9371756716550672252944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 8264961099116549947444) (lf 843843) (lf 843843)) (node (lf 140204310421719) (lf 138005219033144) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3154485291) (lf 13087801408) (lf 1153055660864077932) (lf 3154485291)) (node (lf 59928820162573) (lf 112161863598126) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454243913) (lf 9150539929242110165056) (lf 62129454243913) (lf 62129454243913)) (node (lf 141304358887615) (lf 107756703088648) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1153035863212032012) (lf 1543626759)) (node (lf 1098981675319574692) (lf 954862087988478004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 46734814781461) (lf 9150359772062875484200) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856897071) (lf 138005084798984) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 44531361898505) (lf 3424599) (lf 134151425392676) (lf 44531361898505)) (node (lf 499765) (lf 1080987066810892384) (lf 499765) (lf 499765)) (node (lf 1663131) (lf 7527172396562072010796) (lf 1663131) (lf 1663131)) (node (lf 68727329415221) (lf 1130537657895387172) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412526037914533249156) (lf 3539327) (lf 1107994367903711288) (lf 8412526037914533249156)) (node (lf 5839052807) (lf 9298059812248247402512) (lf 5839052807) (lf 5839052807)) (node (lf 1990851) (lf 8855355988668131672116) (lf 1990851) (lf 1990851)) (node (lf 66528440295481) (lf 1130538759554515012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33538124849165) (lf 16107462768) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 136351522422836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915945) (lf 8855355999663247949896) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304358772929) (lf 13288128520) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006739467) (lf 3277107) (lf 936826793187803150) (lf 1006739467)) (node (lf 135252682399922) (lf 1008913531129298998) (lf 135252682399922) (lf 135252682399922)) (node (lf 47834326425623) (lf 7822239234749645635624) (lf 47834326425623) (lf 47834326425623)) (node (lf 1080995317913796782) (lf 1044920335097200652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704425491) (lf 3195235) (lf 17181229094) (lf 5704425491)) (node (lf 8523341879) (lf 100065222246416) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9372062976718496792620) (lf 14832804045) (lf 14832804045)) (node (lf 136905641205941) (lf 1130538757541249062) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 100617059360903) (lf 900827137522073616) (lf 9076689904751377694788) (lf 100617059360903)) (node (lf 44535120437257) (lf 9372080975723843518480) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 7822284278442500816950) (lf 16443580645) (lf 16443580645)) (node (lf 17249018089) (lf 1130533262801600592) (lf 17249018089) (lf 17249018089))) (node (node (lf 8707709974640019669132) (lf 900812295390167080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407022094) (lf 117660629778496) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449976939) (lf 8855446073854818779212) (lf 7449976939) (lf 7449976939)) (node (lf 9482761497348356702400) (lf 1044942872669356040) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 140753326931976) (lf 1204359)) (node (lf 3691421747) (lf 918828892922937388) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 139651667968076) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824881924623630630988) (lf 9150666047623862812768) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112709673787531) (lf 3440961) (lf 11006148630) (lf 112709673787531)) (node (lf 1007677) (lf 954873085252239432) (lf 1007677) (lf 1007677)) (node (lf 16711852233) (lf 8855355982071061905448) (lf 16711852233) (lf 16711852233)) (node (lf 141303419363537) (lf 138001863180308) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15101075601) (lf 3391859) (lf 114362497499206) (lf 15101075601)) (node (lf 565315) (lf 7379472327789397770256) (lf 565315) (lf 565315)) (node (lf 193520556802128) (lf 9150539919346505515054) (lf 193520556802128) (lf 193520556802128)) (node (lf 69826975162455) (lf 16846340214) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10920940896786378440740) (lf 11678277678) (lf 1153051260267364422) (lf 10920940896786378440740)) (node (lf 7181279307) (lf 112161729380396) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 9150666024534118629430) (lf 16040927463) (lf 16040927463)) (node (lf 9445872513900345131196) (lf 140753461534830) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 129751768203276) (lf 2483200005)) (node (lf 64324987412501) (lf 918841538044854318) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855446076609772716176) (lf 136355548954736) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 139104127590573) (lf 2056200) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448974183116652550) (lf 3490125) (lf 140751447654422) (lf 9961448974183116652550)) (node (lf 1466523) (lf 1135019269370642508) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 9298275998224501112872) (lf 1810643) (lf 1810643)) (node (lf 16577896691) (lf 138004547862550) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274414894044026257412) (lf 3391869) (lf 135255768875116) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 9150404794865009737744) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 7379562419573154644020) (lf 1892581) (lf 1892581)) (node (lf 140204310323383) (lf 891820486613844036) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 90068884478223274941366282) (lf 13691543628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 131953073193006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129453998121) (lf 9150548936441364922432) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099733975230) (lf 107756703105032) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 738668406630432782) (lf 4765048839)) (node (lf 134153036538020) (lf 1008913530995081268) (lf 134153036538020) (lf 134153036538020)) (node (lf 12544200348022960848916) (lf 7379481348182792060968) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826438324271) (lf 698136016963354636) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225023080250851336) (lf 3440987) (lf 1062939679261130788) (lf 1225023080250851336)) (node (lf 1024061) (lf 1144037461594194016) (lf 1024061) (lf 1024061)) (node (lf 6510321741) (lf 8265060173910305767468) (lf 6510321741) (lf 6510321741)) (node (lf 66528305913909) (lf 137999849816102) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30239724199943) (lf 13087408144) (lf 1107999865461932088) (lf 30239724199943)) (node (lf 963880284776317062) (lf 9298077826646756917264) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 8265105214304626065460) (lf 1876069) (lf 1876069)) (node (lf 1693419988264583224) (lf 936857584546742342) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11068532857727317475340) (lf 16644333688) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898083468) (lf 109963377180726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899561) (lf 8265105225299742343240) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304224686305) (lf 16375513096) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11476787339) (lf 3424565) (lf 8781532962685419290638) (lf 11476787339)) (node (lf 35737953558581) (lf 1135007172595253302) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 9150404808059149271080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1974385) (lf 1130537656284774412) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 1153035864956862502) (lf 10182981059645083369476)) (node (lf 17114341567) (lf 116557896908816) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 9150395804158429397038) (lf 1826911) (lf 1826911)) (node (lf 139104664330421) (lf 2056248) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6715398561535624495238) (lf 1008913528579162128) (lf 9076734940747651481668) (lf 6715398561535624495238)) (node (lf 12101424440460528091144) (lf 100066832859176) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676933) (lf 9298023804341949300790) (lf 15906676933) (lf 15906676933)) (node (lf 1040507) (lf 1107999867945271376) (lf 1040507) (lf 1040507))) (node (node (lf 61026049777679) (lf 954870334661230632) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965261) (lf 138551351017536) (lf 7583965261) (lf 7583965261)) (node (lf 15906726059) (lf 9150666036628746534988) (lf 15906726059) (lf 15906726059)) (node (lf 3219847) (lf 1107993268392067080) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 3162383) (lf 639588116658765836) (lf 1335435)) (node (lf 92487031301390908245950482) (lf 1008900885470511148) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724066449) (lf 136353669906516) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057873101) (lf 9372063005305799114848) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552868493) (lf 3547567) (lf 13288128534) (lf 112711552868493)) (node (lf 417835) (lf 1080973874818842696) (lf 417835) (lf 417835)) (node (lf 1843401) (lf 8265096200508301541416) (lf 1843401) (lf 1843401)) (node (lf 141303419314385) (lf 138005084798996) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 319523) (lf 3252619) (lf 127557308317776) (lf 319523)) (node (lf 1614019) (lf 8855220860888101011472) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 8855446057362144362542) (lf 17248821469) (lf 17248821469)) (node (lf 113038991888536552793096246) (lf 138001997414456) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 128104447402149) (lf 12080144436) (lf 9076843033735778336848) (lf 128104447402149)) (node (lf 13758980235) (lf 131952938975276) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 9372080996614564446262) (lf 16577847527) (lf 16577847527)) (node (lf 2089087) (lf 140754334679156) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 17181016076) (lf 13221601413)) (node (lf 64324987297813) (lf 1116999921649516590) (lf 64324987297813) (lf 64324987297813)) (node (lf 102158438002440724053245970) (lf 139654620758136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167084) (lf 138001863180296) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79174434898054) (lf 3162451) (lf 8707610890496253411364) (lf 79174434898054)) (node (lf 2056347) (lf 1008922877850550356) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 8264952087519248678956) (lf 1827027) (lf 1827027)) (node (lf 16577880243) (lf 135250333057046) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517145063557) (lf 3506557) (lf 891820483057057848) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 9150449830861283524624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 8855301945472603127860) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968363702) (lf 1044942876092203076) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11745452171) (lf 14227767363) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 100067638165556) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807456308923179341512744) (lf 9371954901322555981888) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304359002353) (lf 11006148616) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 108862792384647) (lf 3375405) (lf 91268994875406) (lf 108862792384647)) (node (lf 65424767508519) (lf 1116991674574110772) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916741) (lf 7527082322370501181480) (lf 14295916741) (lf 14295916741)) (node (lf 132507192090799) (lf 10403020812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940559) (lf 3375457) (lf 8707755005684329529380) (lf 14026940559)) (node (lf 12685058221) (lf 1135039060579942512) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 9150548925446248644652) (lf 8389369941) (lf 8389369941)) (node (lf 139104933028083) (lf 1130517866820010022) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88859811120682653817520134) (lf 878296495001272336) (lf 140753326932024) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 9371900831738748370960) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 9150593965840568942644) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554793) (lf 1130537660177088582) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 130303739125925) (lf 16912449603) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449698375) (lf 123157516910646) (lf 7449698375) (lf 7449698375)) (node (lf 132506789159081) (lf 9372081006510169096264) (lf 132506789159081) (lf 132506789159081)) (node (lf 141303956250817) (lf 108856349229064) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1140957195) (lf 3424567) (lf 1153049057485979662) (lf 1140957195)) (node (lf 66524816023607) (lf 918839888039215168) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 9298023796645367906344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129722695761) (lf 738675560569667598) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044238822162438) (lf 3309929) (lf 13959299128) (lf 10256777044238822162438)) (node (lf 1144019871287656622) (lf 136349106503696) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 778327) (lf 8264961095818015064110) (lf 778327) (lf 778327)) (node (lf 9298276040563618382004) (lf 16845946950) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8486322024707295297670) (lf 1116971880478695440) (lf 9003074065242245660740) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 116559507521576) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 8265060179407863906358) (lf 15369543845) (lf 15369543845)) (node (lf 2089211) (lf 1130534363923857512) (lf 2089211) (lf 2089211))) (node (node (lf 11142328850567594852366) (lf 1134999476013858856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436416017) (lf 117661166649416) (lf 5436416017) (lf 5436416017)) (node (lf 68727060930667) (lf 9372081008709192351820) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326211) (lf 1098987168514752520) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p40622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c42ac0ff10aa4c76485883486b3016c1ac4257827e094e12b82a504a5490602e9240a63711f41aa5319871615c42f15317897612d417d87b6a62b1ca44174149824a00f40a4470381622dca37fd035206619f481c46478e0614ec37f46438c8e14e4321531385560a8c3e087b8a623106c27583d6a61f1dd4271808b254618540ec930d927a218e4898862a6171b4c36b8db0a613161c2e05307835e07fa982c57f02a14c0e03980a2a6031adc37e52ff85f209aa97ec551004921ae0ff877710d5240644889008267047401981d102654bee35b92f0a5f301cc05e47458d6e1c023a0c7410a861d1297bd121224619e488f52f585ea22ea979c94f111f0a8444f888e90ff24ac43f52f18b3e1eac39f52ef83d207c40dd80a4a5db01cc05252eb820a0292974c4430d854b9e03980bea5cb04a40dd8024a5c7097c0af52e18032155296fc31900ae0d4a96ec22105814b6e2708454a5b30aa415d81e6a5af049c2d18554a5ab19c440752c786d24b1a969c067108f211c4998810a5a319c447c52c7a58e4b4403348a991524b46498880ea4fb005c93e52cf86e60d9c72152cd8372082274fcf2b04723a7a965c455259324ec463c92b118d47563ba91d48d7b15543c086bd09a14b1e18c811f10a222a40af871106a54b161c685e2a587165c2f2493785d20c12401c93710064b064708510925324ec3ab8805900a24a295fc31706594af649888a8a57712f426783cea573097c63552b7823a04ca3c4c7750f114ad63ba82d10f111ae63c086b8a5670c5c2ae836d06594ac633781b905811ae635c84d0910308e42af803702690a3e14788511262220203bc1b900ee02f2957c6f70f3102ae1ca84d70769029e053800d01554a7e94f8510a55b13bc19983cea5571dfc28387390f6d4aa62ed841d0d5549d61749274a54f1bcc3718554a54b1ddc38687a0a5470b5430a878ca543144c94fc309253b239c474889aa537135428652998efa13c4375879ca52f138c30691d4a52b0bdc3dc479b89e61e6a949c77d0f321e6c35b85750aa94a4640887f780121fdc3fa45f98bf20e8a947c77f0e421edc25f86c2a51b144c3d3928ba39e237a944c2fd0f754a162b8833ca13f15cc0cf85e6a137157c099435d809201341ae909e905f0bec3da435d81a20124025804506424a1484d85a906ba123493047fd8ffa20ba941c5a125054a1e3c89236a50b012c942804921314a1602285a925070e0c930528188fa0d6a93fc50b023149f600e80bea4f708a4160527989de0f4a93bc22104d949d61658308a4e70b841718150a4e30b1c8e447bb8efe1eea441c90b110549be18f812500820092936c2d9023124763fe891ca4d715fc0208340a4d3237445252679266211a427c59b24c12006400884e90632004418407b820a01ea932c079017d498e1908356a4c30c841ac525f8b4249762d4820aa4b70c8492d494b8276009245ec94b117905fe3bf817f0b46169c3dd525b8b520d6292cc12702fd495e3688803126e477292ac0c9023122ee0dc820e901b13ec26d83eb101a22ea929c32106b9494691d8512a49f0c842d4835ca49b049c2d4817ea4970b6c18952498c7648da48fc44108d1207648f881ca46315749185247928a22ea416c90b1059242648f890890f71adc37d480b901621ea922c2e124871df43cd48a39266228a920c5a902f948fe46f88cd928a233291ec85d11c1201e40388bc90c324e4430480d901a237c289523ba3a22382468c8e911a148e645288dd109948de27983d4a46b0b6c900523390ee24ac41e52318ac61a2a41dc8031076042a3dac77f0f6948be451893311f548b608280bea4571b4c168878aa45317d431f52218e1e4882906d20d0d0d489e43b892b1275250e4a1894510e548960dc820aa44716642f145ed837218e409e81e88bd717ac29b85eca44316d4907521f8a861524335521d8a6e14e4335521b83ce0b04096821504854866420893ea42f01f490ac5fd2401484e2cf873ea42324dc3078803121e1a2a907c651240e1a24906c943128a2432905c6871223201c48851e785a6479a904d1cf1269481e3bb85030ca21e828fcc2cf23f1481613a82b50425480e094812b058148060dc81eca3931ddc32891c8a3ff0a9c10551fd8efa0b8c31d879ca3f716d434451dd8eea47728fcc77509ce1b4c3c551f7912a217649c883a904f477c18248099012209a3f9c2df037204e48fa83c703d106de3f9885d036d47d609c82df03cd21d649c8874a3e70c8c19284d0a3e310e422c51ef85aa139c8df51ed887211da8f5c0a1028a07ba8e9d1d30d1547a630781d8a3cf139c307878ca3cb08848f1c1b905be0b028f0c4e70215477e8e88894a39b129c8e651dd89ce1e2a339c57b068519c64988850818b19c42a086728187030c00a80c4a3b7253c8ecc305113b202c44e48ed8fe623b429a486b90d61e9a4a5c913129521ae4a5891310d5219e4a28866a3af04fc0d351d58d0e1e348e9c90f23a324e449b51cf928a250a8e6c4a907d9472e16f81e8a3930bac28187a7238f0c248e2c943128a224a8e1c2e923830b24184808711360434420c809108146fe043810d237b03548ddc83b1272208a8dcc401061b13ec289430b861a0a4418551b789b60b2408551b58caa1a2228bc39d0799145628b84a70a2946ce2fd82bb09a1) (q (ReplayFast.packedGroup 6 0x4d0c99553bb91f6228c1fc92b2a773039407e53b78dbe15529dac2f306254ece288888b11c14ec633e90cca75f088412653ad8b4e05ea9d5c22925d14ea60e08554a74f165c2b6868d0bc94e962b685e4a7470eac95953a18ade16643af85e4a73f0bec16053798d6e1d749bc539d89d60f329cdc55b0ea21702995c03526554e6618982a504d54e5e2b3832ea72b15c41a053938d26178a9c8c5990ebe4d922e2c2b504d5170e26383ce8a57171429585c2a7170fec5865385873e01ea902c2f924094d9e3fd8856a6931db42345343a45e4cea9a0d33b0aba00e447d88a3065d4cee2ae85bea66316841ad48ad915a4d12996c52721a54cae1d692b2a61f15dc1a052c78bae4b163b3876d0d861552957d1d111b94a962d1817aa54720b400452978b520d6a915c59b06b547a602b9342a3cf164c96351bf89b614428d9c36b2655426e0c49340928b1dd494b493985a646fa499c58927090a3e025828e92630b54987417f824e05fa495c7832365246616a91e8922f0c7c9c5471f84be1c7a489c04b26cd242e18f93309207015c99d48f786324cb247ac11d213523ce3ba92a291e31df495748e98a024a92055c3f50155239e2b892c48f1f1dd43c74137823a04da098c11d026104d608e813486570c5c1954331862e0cc20b0c11f02c1056e08f815a86a70c641a9415d823e05723d1c7770f451ea63bb87a88f4b1ddc3d247a18eee1e8246ec77523cd236e3ba922a8f171dd43c5478d8eea1e323d3c7770f4d227e3ae93489087227c4214829913e20a2446c8e91119232647488e6916f23a4464489191d222da3ffc8910ffd22164488884902f224440b47fb91ba1fea41bc8dd106d22d648988b4915f244c457485b9226216a412c913104921de495887691b324e446c488b9272222a437c93910dd22c649c88b08be725142f948bf928a22fa43ec94510f91fe648587f8903724cc40d4889926222223f8c9310fe11ad648c86b491b3245c35a45f3920617ca29ac8f70a69235e47a853491ab23cc29a48d391e214d2259c8d70965230646c84b2917f234c259488d91b612ca445c8d5096510fe460843e911322fc21f42a1911a0a82438c88b054121be44482a0843f21c410f47f990de087a004c7f900111fc63f880088ff71fec00447ff8ffe0022999c7910aea4cca9c7c5490c7d4e362d08354a68b015c9a2435986420d62982c12526094ba63c092e88267159409953138a0a4c4a2fcc3230bf11e6e3be879a9103064444052958efe4a52939c12524e54a1618f9284a13f167484f40eb820603aa361c7810d85071609481c48f671dfc3d947b78efe1eda3dcc77f0f7105ee093817a82f3049c0bc43a386460e8a0a8c12502a1053e092814e829704940a5414d824a05320bbc12702ed0cfe18f833e868b0c7c1a245fb8f0617ea3ccc77d0f311e5e3be87968f2b1df43ca435b86420d6a116c12b0459112e192844a8f3b1df43ce51dd85ae47721a0c31f06810cf618f833ca5570bec955524d80ba4932935c31f24d547f627991fca7170f141a052d1856a0abc13641f18fda1bac3f5415f8b12047c968815e83d707ac15381f086af0c842358356a713168493053538aee4d4a8f2c2f923c921664488858a6f3167c9bc53878a0e4a22990c18b2641233e25988cf08ed4e160c5874f00da4b4696885c0a637169498d538388aa2384462c93911894e060178068a6ff47dc181432f862e0cba9bec11f02bd4dee17082c0a6f31eac39e53778196019a9a4c57526914dd60158068a6e7496c13848cf919e24ac46b432d862e1574196537180ea13429b7c05b24a54db62fa87ab0cd5493e02e924ea6d748bc98453698bea1e4431e4901902e24042df531f80a64c7a38fc1890096164c3a6871ea51b13f49465367847a1d3414749079266241a443c56708a61b72147c18904be0a3c036481f9262207a42ac04d01ca098c2388855268920d64a288870541204e41a890b10254d3e2cd934ea6cb1adc39e53638ada17d43468640a4831524337491d824e490238fc06d0d5e1c7c48e8858a6c31cb4138535f85b6079a1a1c31f06854d7629c866ea6a70c7c01f935280db047c036535b8bde18623fac9330fea01fc004535981ca03fa9abc5450a8e009299dc31904c64cb49a288ada67622b29aac04d00d10e06190856d007e0e049a9c3cb06814d3e2b8934ea5030c842cc8387250121464288931101e00029a8c66b04d31c842aa426784ce09a416049238d1a4d2a48ec891124523be49988ef0a6905f6093817c914b247445252e38b360e042b885e880db164c971406b8bea1902000c06b000201b29a7c3810bc54d3618b802f065d4d2e2fa866ea6931adc3c886faa68f07041605345823e16540af5341823e09740af934110a14d0e18c811f0b2a057c1a9825908d61d0a9a0c931101e01aa990c25d0ea208f41479320a67f002c00d857b08ce0d0a99ec8a311554cee46e8856a67313041e6432d805e0cb299bc5590b814cd62a48674a66718fc2a486faa4b7017492d53318d6e15ec2aa4673863e19ca997c26326414cb62c8847106a54cae984804d265323fc40ac06904e7237440a427184e20ab413953278ade1db42f44881823a2202992c6fb044a191a990c11f26414c8e33786750f8a1eda990c58900a6057a1aac32106a94c7e08f80e504ba) (ReplayFast.packedGroup 6 0x558608181052ac155962ef8390aac70414063922d03e603249ef52d5a5aa019aab0c14d024a14f4012555f8206041450b8a1900495576aae83af07563992aaece6b07623ceaaadc04d00cd556650a8429144523c627882e111e1555e048810caaab058c0d455538c3e18ac2aa554987ea135c048810d286a5522aa8c129024e0822aa7c4fd0eee136c445554d837e083aaa5c31f06460f32aa4c4d729a5551e314861d0aa9551637286f50aa9550e27e944125161442aa0c70b0d921d5aa9fc1af016221aaa9ec5430a6e1c02435c2f10cb621aaa9dc62f07a954e60b192ff03520ad4349820aaa6f136ca96544185de5102a9ac4db2a5a54ce91e8510aa63100ca97c4fb1053136ca968295a47a144a0edc82911d5075e0ed829503ad54b61698087021954ae27e8bf8aa5310d41e85173a2e640141b2918680d71a44035552786c20dbc7ef552586de0db48095523a2f23fe41b9917caa43058c106551f858e5372a8ec57d02a1546e0b281a0aa3305a40d042118e4e141c3db420d84220abc10648f389ae49444795437872a50daa8bc62f0799545621c88beaa27058c13855118f96543e3329502aa1b1ce4137550b8c8e44f2a84c1632a0f4b4410555058a0a1f1ca81c2fd0f715406324815305ea082aa7fc5a702f153f626c88daa9f706bc49854f9889203aa86ac12f050e16d486a54f785ba490aa7ac05902ed532ea65893aa9e716d489854f190ee090aa77d1030f22441a124c2cd025e0a1c12454ed8af20532a75c4e30f1950560d79414a5e71ddc387821725e61e920a5c579029553a639487b6a9cf04bc0ea94e5853e090aa71c6530f45538610b827b0485537e0a5857d0af21e72a20c4fd288153760d781d8a9b7473ca4454d989c623ca45cc89d1171489e36d9226a9af1f143329314a9ab17740d554d3872a0edaa68c7d3299f1bb43cc520d8a064832a66c70504e9532e4638458a99305bc97f54c78ff6235aa62c7310e6e530e31686210aa9530617594878a02521aa5fc6c523b952f617587a4a913140ca4454bb9282512aa5cc2d10db61e2aa31d20d0d0e12bca31890ea96f1434464892ca96b04e4111824ca9170b8ca4554ad813652b2a59c139049952c62ce85e2a95f194c3d354ad812a0092a55c139034152a61108250a94f13041e954a58aee0d0a465c8270f15202e40588caa9470c14a50d1df0f19527e30683950f1a224644883b2a93b0e541d9522785a2489c3c5548b89da522aa4dc5a302f1526633282fd041601641075497818641a2a4ad1cf0f4d524e1138445888a03aaa48c18521d1523e0b780bb0411523642188ca925f2274497548b8fae51aaa44c6510f4d521e38687a4a90b079ca41c579029d52062da868aa8ff0b5c27385fd0f1951f609c824ea8f7244434454798d8a0942a3bc15504c951d61409100a8e70e541f654718b6a1d52a37c059004951b6329920ca8d718c4921546991921432a33c63328cb027c0f6520da41a1e9aa31c8b1076d51862d28354a8bf17f40f6545d8cb61e9a709c70f0e32384a913d2270489516e3d388bd07d951662568454a8af0954a2ac2b503d1514e15781e8a8a301f40f5544f89be1b443c5544d8a06510aa25c6d123b92236446894ca8930bd4107446188c21342a23c50306921c6421c8472a88b1c643d2544385de510638787a4a87f085c41a543da86a0ed2a1dc2cd09ba0244087c0f5021d50e62ce8178a86f0edca1ac8b5107d2346468894c9123224449f54338afa052aa18c93b100a1d6aa17c93d116a0edaa16c5490c7950ae0488b9ea853058c10454278ae6052aa0ec56f283945fe2b7857122fd211e9ed884700014dee2ca815c91871c0437d822126f5116e461845aa77b01649de54258abe00b4408880f24ce19c447a813507ae0b340d78868a843081ca105423909a09cca01d40300d121a62c4804b07ae4df410b82ed10d1508606d80c0a83f0324061486990de21a40ff541d8b2e1a4c3b485e4a83714143db541980b64e22a0bc6950bcd4e5e24692529183114c9cb48079146012c08f802f0aba1fdc19792bf073613741f6880711814a9602c92a4a7cb03249f25415906a217c0ec52418a864902a09c03d029950062bf9400a823067c0a7540f829e05ec8f2817ca81b00fc19f540b8ea200ac8d954098afe01041a245f980ea17e2a03c895060d24062c3836b005a157c48054058a9214e438053778052011c9bb540386ba0002a00c041068524064808066a7ff11ec23c84d0a7fb036c97353fb86fa245a9fac55d27e94fe62b8838b122d4fde0148062922f00fc48b53f5865e4afc26e8439076e4fce45a88c0a793067c9e453eb84764faa9f8c56f0ed2178a9f7c27300c54fb62b592be870b166c1c253e18b1e00a406593e0a7d715a409a53e9873a17ea9f3c22104dd4f962928434a7c7163c02580cf27c307dc9efc06725aa05721c2c38506b14f762d4817a915322a403253db807208e409a53d980a609749be44b388b2231c25953d78afa053a9eac22105f209ba9e9c53724c14f4629b814ca79f0b7c90053cd813e0f429e5c57302994e4e2cb9392a79316742b993c782fa05ec0a791e502994f162bf814ea7870abc0f653c18afe05321ebc589031a05721e8c3d109720f5a9dfc6330d494dae2ae936b26554ef610385a324b14a9610392a4a687))) (q (ReplayFast.packedGroup 6 0x10a019c103020a27cc012853d020a040c4f9802506423bf401980ff1e0a000c0e78ef906c638d4026855d1cbe00d4434844d065e229c40b8ab9020a4ddc033956b1d0521a601980ff1e0a000c0e78ef9020a040c4f980251c6a215472f88691e2228d455cc1951de928d61908efd06c638d401a8e8f26fa23024f9c0030066073c77c80ff1e0a397c15d82a9024a079c4f983711c6927ce78281251d92049c7688187034a27bc4f580870122256420f89f290d33c140e78ef90aba397c01a83211dfa21a43a48ef51c6a06548d94869a58e1bea42ac103020a153c97e41cf8aee0e240e4c3c3068100ce07f8f051c52397c00182bb02060aa40828f0110aa009409281270a7e15340f38ec91da200cc2af8589030e28d455c92c50b7e23ec47c88ff24ce19c413992b7026a073c0e49343294a0dfc71a8efd07b24ddc434534388ce3a3c11f8f10a58b0dcc71a4ab9800603fc782810502062154012853f0a9a0aa415d812503ce049c76885891d92061c51a8f01103a0adc33b863f1e321e447888ab906be0d9c2d983431dfa0d6c7478255090a08fc52f4ab99e023c1433e81251d92049c76881871cbe00cc7148e35034a0344025895900ce038c0569424946b3c0472f84cf097a3be41e7836d268619dc32048559e0203fc7828e5f099e12f418f83211df20f3c1b683ad07222a4a07fc003099e040c25e810501fe2154012831f06423bf451a8f01079e2ae434692c49573397c18f8ef9075a3c64559852708022ac251ac105020603fc42a8025103a000c34d83211dfa0c7c77c854b0ada0aec15482b1097a0adc1c793192aea1dbc3b387991e2a3bd431f81e7213e559c768826d04be29a242ac0ff103a000c2b682bb055212f4092854d03ce215434d838f263218fc427d575109d215615482bb024a079c2a6812701fe000c2b68e5f099e131415884bd1e02215477c83cf075a190434c868d1e1a082c3dc8a350cb62ae242ac1251d9200cc0938ed105520adc1c68e8f0686119c7888255047e2814043885513da060c77a4855824e3b440c088551c692076081810526ad03fe71a80ff0302004400980032abe3c0440e83871dfa21242cb92c587b23c32424c56d056e132c1ec8f0d0bea4b149d3481d9c6a212477c800301fe557c780836f1cbe0eb406892bb030215b45a280e3103a0aec15881050b2e167410580c6aabf06042b6869b071e179caadcef50b3a062476854238a8219129bec8a7102e500a963c7911e3103fe4248ef91cbe0aec15880ff0b2e16742cd8f0d1da2082c77e8e3500ae04141b293e12abd4a061c3838f06573bf41ec8f0081ff212477c8027000615b472f8e8f01fe1a342fa928106be0e1c1c78efd1e024aec71a8043009a03441d6864100ce051409d881118be228c07a832a81ff3a3c01380030ada397c78692c71c6a24ac98c8f0101a20f6477e83870bd203fc0cf8ed0a63315b434d838f0bc54b1e0218849800615b40208ec91c6a15941c688490d5a24ac2f152818022004c2b682b70996312634685f50bc64b1c2f34855809603fc77e859506d20f6cab18e82909f1dbc3cc40ff809648ac9408ea708d63c54072957904c6204c07f48499d1e38d42ce859b0b323b4442a8efc903b179c356c6991e31000eaad884f1df201047648e35000615960c78ef4826716742f4400385520aec0f6955b1e12397c4278ef900823b240e88e35004e04cc424884d103a09cc3568f050aca3c041d780d106e6024c00180668acb3c147648133109a09cc71a83890aca32f477e836b189132f61ac94228acb3c14764813324ce23ec422867103a2159471a84c50562160465e836b1dfa4a0c2d485a51e1a3b440d28f150f7619e4025937d18a61c3c2de4cbd9d92312471a46ad80823b247848e5f026621341398e8f1c6a009c0088013197a55bc3568efd0b3a166476888559e2a21547534cbd871a397c7848ec903a23a3c15482bb03da133c25e82b707a63c0494283af08ce3c4412a823f19791ab62b88ec91e1204cc4268273108a159408e956f1dfa1ab434a931912571dbc78c46ad86323c2426784c5097a132c4958f0d0aaa17bc2c686acaadf0e14a11cea71d06032cabc4c49a84604ca427ce5f1e12556c2b183b1189238d4013956f06be0dc41b2884f1e0955be95f88a7102e021c0328cd380923a9a624c4bd099e0c9c1ea8e5f1e120ec42b1955b004e0aa415d81ed2afa38d4ab78ef519a632f409f8c49032a06247828ed10b3a55c466792bf114e205c1c3838f1dfa3c0402680d100c955c61af932699a73a3cab880f5199e334c1b88365090e3c149158efcaadf3a3c19384bd09963c44234956eaafb0c9c021955a909f213c77e557b962e022466755798092018aabbc35f000155d62b7876d0bc54fbe9f7884caae70d7c1b994191eb555c607a849919a555be2298cd28d5b1ab4476556d817e083aab5c0c9017d4d660249358aad316740bd556188fa09baaafc0c71d05556e15482bb03da133c08184bd020a3c2472f955b1d920744aaf83d5063e2644012555f9d92074408181052abe0ebc1d88f011df20c7c01281270a7e3b441a0838b1c6a06940c289eaaab7397c78482a9057607b42678103097a0414092926f2ac200941ea8ef903020c841d88563006a3bf450c80872ace4afc4538e35102e556aab3c3651c69) (q (ReplayFast.packedGroup 6 0x156c2df49018006000402c80450fea15940148067101e19c478288a987ae3b4240dc6770006000402c8ed50032006c3fa85651e12554c2aa85770af218b41c8957f034a3e4c623809119010f9678486910cee15942cf83e51eb639a476d8eaf1eae3d84014837325aa4cba1f2c5651e120f8401483e51e7e3b8475989031f050f961b58067101e09cc95e88ff0a560f947518eb123ce3afa1f2c58111ee3bb484d8f2c87c339bc72c8e5d1cf20dac481405f9e121a3c001800100b23b5402287f51eca017c0148e6f1cb239741b5858700d7426c731405f8fea000c0228ed500020164784868f1eca002c02f8f3f1dc23acc2ca909b1e45017e2a18f090d1e19dc2fa8003008a1fd42b284c505620dac2c3806704e623fc33a85bf0f6e156c35b8f9c80033b5477e806b1daa000c022800b0fea1594782836b00be000401480671022203c13988a310364af447f8e8300063c242bc80190016006c3fa82b7099601bc1ed83e707c23ac475c85f50b461a4496b866f0cd605940a7814d038e024c1d2863d1d8655143d586c287c3011400c88f707c20f940a98ee70b0e15947848f3b1ee23ddc2fa890b1ee64e6c79043e582a63b9c0058f09039e3d147a6869126da3d421f0c1531dce161c784801b0aca157499d92bf065e19dc1d2844d07c23b9c2b28f09273622a21f0c677146900062c3836b1e12389c72b80011022203c45192bd06a60f841f283db1cd6073c96293f51cc900060008e62903f00a472f405f80be000a05bc55d257d01ae76a957f1dfa01ac0f98e5b0fea000c022856500ce203c40f8e831cbe01bc05b406b800601ac0d2816d0fea3b547828f310aca3c242fa866f0cee1a444808e7f218d4b661b58f3f9e7e0da47b5406b9daa01ac7984f3f86d60d940e78f3e9e633bf474183e71e1901ae76a932b1cb64b6400180450fea159478485f50d223cc4abf8f051df2019c2ae881111464afc33783a50a6e01aa9f1c73908fd4cae3fa856501c62b9a76aced50006017499582b100b60aec104800b0aca3c2478c955b27c63b42aadc37d03914f8e7868e5b000601143fa815d10ae09cc03393779e0a0dc477c415d8b1e05749a8c1f71d054cae158800300b60aec02e8209008a15947848ed51e322ae47868ef91da23a0c7828e5f06e24f8255cc37d15713c662fa85a10d2219ba76ac2b10006016c15d805d041200642b28f091da23a0c7828e5f1d4e3c042c4802906e64f8c9bb8f0d1022203c13985f50b42228c33888ff26564cbc77c8f1512163c442ad85bf0cee19b43d58f189c7349443c64ab9878649aa2b2cf090aca1ab671a8ab91e0915960c0856d0aca0494718800300361ab42cc8e390bea1a349a893a69c733c340c085651c6238d40018e3900ba3bf402c83e71d0539263b385e88d5b38d4aad86ac9c733b440c48ef48d5b15940c08e310006002c9e5856d003638e435685e49c7304942b682b709961db436185550c42128cab34e31807a568a2b2ce350aca3b22452ced51c9238c40c58e38910f229444355a5894610d276ad5a51e46063476a55a5832a0624770537da6fa3daaad1c57903ca0532ad0c3c725d54df69be8f5aab3f0aa425e86430c8215d43cc559d820604142a5854d0049566e2cf866eab2f07ccacb559982222fa2acbc67102b9565607080a29f3315ec7cc559385760aa408280a5014e00f40f4559188ce1c02ac7c103020a049c02e8024a5a715ac01d92d3256d563626784bd020a029c051803f079900060ca8000ab171264a045589893e122c1aa557386d255caac3c5a506b556162ac818d0b7d560e02c80c6ab03139c16b878caaff3c141b58efca7bb01749ee557d89ce1e32ab8c4e7294555be42189410f193e4e7c98e6e989315b400c801b056e132c2cb8c48aad7037c06152a3a54603daab3c56d0bcd1fd60018e5f0fea3a0c0658e34a7b302c45d947f5808a016c02c8e351dfa3b447538595023e0c640148e8f1dea03940c493d90fea214aaafc54b0a7a10a420f8640a94b0d9c1b68f34a84b1cb413754038f7a1e6273fc3db1cfd4df61b08f3e962f2d140488b16909f213c2f153698dbe1b0a9abc19f0bc94d0e1e786409f330e247cc52fda53a46e2963c56d055212f42f385eb0a821db43b787990c794b16014802f1cc9213e15484bd109d396e01680291cb539062cb866a9c7b39041b18e3ca4bb0aec1588105018e49741ac4fa19022018a798c5771e613e66233833c9f2f15243224f939cb639a4480c04d12013e3e347859f26d93cc61e1806a9dcf3b9c2d1859f1dd93b9e7c985a71dcd32f60268352946b3c9c796936d1e6122a64548f8f1f324db47ce48a98aea22a47c993691f4122a62ba86b7113e3e5c77888818bea4b5a434cef91e0207262bb81c881ff17d43dc400381fe3c140018ab91c6900ce45488f6800703fc78280330abe21a40138e5f00060aec15484bd11020d7c71a837106e60dac77c8f011dfa01041e181e71d920cf42339343026a21341398cbd0a821914320869d0f31220607f8f050066009c72f80031c6a500c4408ef48abf15742af8ef900823b224f9c14503cd220613988ff1022499c451802711023be42ae832f265611347808a350b8227cc3a78f14946b160c2c38f0d25063bf24f9d39b1e22227c78c488180823b244408e8e90d300cc00185770af2) (ReplayFast.packedGroup 6 0x159415484bd0bea1a349b6855525261adc31e863f1e220e940e381e50ace3b2495f9239256d0f5e000838b0ece01b41c68ef9005e07247808f0900be01ac77e815d009a159442a83e100ce203c33892bd23d23b441eb83db1d050f5e03583e507ae3c321f2c10528410f862378f0087170724035838b078f0cac786438b8aca01ac77e8f0900be05740e48f0100020e2c2fa868d07b619bc1038e8287170e2c78a43819e2a0e040678e8300b20e2e76889031d4d0e0602688a880db00041c68ef9005e07247808f0900be01ac77e815d009a15b42b284cf05760aa425e80030fea397c1e7801b0032019c94083ad1022203c78688a30ce217d42cb9363257e155442481e70ace067c7888ef51da21adc0368f14839300041c78f090002017c0e48ef9005e1a6c0358efd02ba01342b282bb05620e041d283c700061fd40338811114631249f68f0d1d920f9c84f8e83041655aa1c0cf0900021a6c292842c83930e2c0e4415d86be0d941b4886880d701ac1af83e100b60c8402f958f1da2012c00085651e123124786815d10ae09cc1c087f527ee397a1c0c35f0642563c08283811df20dbc780869b078e4b1c05481e5034101ae1f0805b1d060ac4190805f2b1e0aec1048ed1009600042cd85651e1201ac72f93e107c901ae1f082b10642017cac782bb00b60824768804b0002166c784856500d601a4407867102ba0f964918f0c87c30c8402f958f1da2012c000859b0aca3c24081810500060094ace806b0702049477c8ec90ad60f8403488111146499c9f692b7074a0f921f0c56d06be0dbc780869b078e213c31e405f80023c240058003007e3be402f836506de3bf4780859b12564c6202fc00b00063a3c01e8ec9007e3be401385651dea334c02f881510990f2e2b5884680bf15ac9ed40019e12000402f835f26a64dda02fc05f1e09073e092803d0049017e0008f09020a017c1e581cf004e00bc016802b07c23a54054855f03ca431a0e7c00100be0f2c0e78f091df23c042afc57727f5073e1e580010aca3c2408281cf0016011478083c72b4202a406481c703ca157a0e7c1cf0796017c40085651e120aec1588ed11e02012c2c48f192ac60822400c1cf0796017c19080010aca0aec158820b1da23c04786804b100200f40d2838324ba4d4462b48019e120f1c2b28103020a568401280a9019204940e3855fa5a63b220e7c05f000201741e581cf25063c020e7c05d0642563c01e82bb0562073c10781ab27b9073e0e78f00879700041e5800b007e11bc01e85651d923be42af8e8f108e3bd2237c0c9019e4b9c74143cb88de017c19080010aca3c24ac788070796200440d881f00cd206e0818105008a012c01281251d892006000846f100e0f2c02f83212b1e159409681a510a2019c023881a87973c2408280c90146200491c83ca9037206c03348519e12207e40888a30795206e0818105008a012c0128e8101b62562403c05f0642563c23780010aca041405492eb038e032440388f5109a09cc033804b008e036c74048079e12041405481e51d9111be000806b1e11017e0008f0900be17d42b28f09020a3bf4026858708de01ac033881104e6228c93388ff10020f2c054803f0abe3be474785bf26120cbc46086770e92113478893332b3d0f2e1d283c707963c049598ef89003159478481c703ca23d4764406b820a01aa237c04d1e120414064846f004e00bc05283cb1df111be06485651e12041423780a52b42028c1d283cb1e02071c0f28ef925663b24453880111e911be06485871c5201f42b2803f007a157c77c8ec908de029c0e388f5108a213495e926906a64afc1ca84ff07f24fd2237c03f1df2161c2b28f09078e3c049dd840526750f960e380a887c30f1c1e58f3a80bf017c0008f0d07ae3cc2035c02700d50f5e02c832b039f0374916405f80020aec158820b1dfa3c341f3805f1d0501ae017802d1df23b241e581e50151017e19580dd01850006001800100b23b4402f8ed52afe3c1440f85890006011400587f50aca3c24033880f04e619c447f83d700d60cac32a81cf26763be2035c003008a16243fa8eb921363c9a02fced52afe000402f8f090bea000c02c8ed5008a1fd42b283e500d639a476d8eaf0052019c407867107ae4cbc0f9959b1ec101ae2b287f50006011476a800100b23c242fa805f07c20f94005858708de39640358e5c88df02b42b2802900ce20444078671257a11bc75183d703e655aa237c58706a613fc18c83f11e1217d4324856511ee11bc40d83d7268a07cc07c959b1c56201c0e78f4c903719247848ee71dda4db477843e59eb639bc7708eb30052165448180671f06203cacb959a87c3017c78485f50006000402c8ed50aca0f9440d83e11eb63b8475989032b363e0a1f0ced500020f943fa856510a2159476a800100be0f9440d8f090bea000c02c959b07c23b6c757932f1ec10f86001800100b201143fa856507c200a4454c067101e4af475388f71e29206e0018059008a07cc4548f5b1db6206c1eb48a9800601143fa88a91cde3b84014859527bd22a600180451152206e3fa885087cb55cc7b5836b1ead017e78485f50006000402c8ed5008a002c3fa86910d1e0f9440d8f6500be07cc96c85650006011476a800100b219dc7b289011cde39741f0858707ae1adc3388e7511f2)))) (q (q (ReplayFast.packedGroup 6 0x580e179826aac03088413555ff8b3a082aafed49b29fe1ed232fcee70cbe198c76d8781263557ee156824cabf31da412955f786024952aedc2fd2bb557d62808eb89af7363c6bd85b31b213b9e3168ee6abe70c2444984e3a39e51721d7c4e3075e1e3277ec2210dde47943c08efcabe30b2c3c555ef8e721eeaaf6c8072a5a335aaf5cb9d1c4e306aaf4c6ed2bcf0b84a5455e58c621f4442a483b90762252a71c70f29c507d60fa87a2ab5f56bc0864efd8442479417c87831df9578e30f93e8abc3167c3a355df827207aaaeec2eb04fe1c3c1838893239e140c3d255db8cd2199c98d55d98dda575e1708250abab1ef439493170f31574e17d872904dd03fe12982510af20ab407f8640aba3050412955cf8c6607aaae6cbb50caa30baae5c4111bcd57268f480d4ab8f0b2417495c5a8ae201aae1c4051271570609f824cab7f17f43c881d5025a093aadec07d021956ee2d581a8ab731e4412955b7856a0932adac27f1cc70b2473155b38c5e1e6aad8c2c9100d5176281945cab5f129c3d255ad973a3c0461755ab8bba1a8a222c223088956a60e995a7825a094aad1c12b266556860dc82fd0cca200496385a72449567e173937eab3b01f4acdc78d2b2f486440f558fa3a22174273881f0f1a561603e85fd279d529e25a94a6aaff474442e82df09ce397440f878d056a01f4a2f55798f0606f416046ef85be051c377824eaae7395c612556f891e3372404c80901ad559eab38308aad71b841285351828e4d42ab3ce5d1129558e3e29314aab73c345ce55578d3e06a2aa4c42f0d4d54fe10a883483eb0a7c0fa8264a7f708849fd553b8206088c8f1551f89ce0b5ca75810aaa1b4184a7a90e2a9d748648ee54e5aa3e52e6431883ea8db52e4a368caaa9730a2413e8d90a95f201c6bf54a590ba0b7c9f053bf883a4efaa3ec14525d951be37d8250a8db09fc6395457a3ee0c22a22c5df2aa950a619983d0a8430ba45da54118bea07a29fdc2df1cb94fde09c8252a7eb14dc9ae53e1a7c24fb615a8e5ca7c33d6c0f653df844239729edc15504fa438a9e0c27f17bd4eee15a82a705764b629d4d2c7270f0ad41538250a6fb137c3c7537b844a1b0a443c8871181287e50f8a210aa92b3e5678ad10aa94dde3078cd6a6db0894370928ea6d70f541c483d2a6c71e3479acf3512814d4637782528e4f1c9c9c3533384460092995c56f04a54c6e16f91e3240608942aa531985aa139cab78f0ca60b22d47b952e185aa138c30a878d127e21047324f778e6e3dda404c80911354b1e10592c7041d07161ce839f03894b6690193a905814b561738bdea5a7030c8f4906ca58b0ba496252c780b205f2962c2e719fd4a8e02f85550042030294bc2fd11754a3611282c0a503201c6f1525d9df209528ffc2c1240606f42aa51e981622ed28f3c14703d545fe44a909b90ba207a7cec433224d3e4e14f81fa9f0719a42aa4f778e6215527b9c3f929a53dc60de93e89ed71ca4a894f6185ce209a7adc07d103d3d5e42e88069e9b10143434f458cce4fa279fc6650d4524c616594d91262250414d8f35913a0c22798c85104993cb60de85fa9e4f177c7764e49883a0ccc7244f2384423962790c4c707993c6630694ea9e2305040d54f0d89ce54b2780c8dd09ce4864a964efd8aaa3bc40b8826c9df30ad40f74ef18e461cac2aa4eed827206aa773c2df028e3b860dc81e89db7197c33185549dab0bc4a364ed18eee4a3247ac2f511e90f5e3b583d69d8b1624ac24ec385a6552275fc36726d53ae617894ae839307249be4eb385f6543271ec5032a7d222601595788ef713cca9d438b871638f22f9c77b0be51de618e8888887f0c7421f421f8246087a35ac7790d6923663bc88d88ff3048c3fc41b7824206da758c2d31cc9395e1778e5690ab0b8442a481f85ae207a757c05726f53a9e2b6917e9d47137ca5c48c18072230274ac57328213a3e190931a91ef015447b4e8180824f0273fc05d252d39e602093049ceb0bf43348167244939be26b840d0a2539a6a7281d29ccb1394aab4e6389ca0c1c8fb95569cbf49ac9a981e69cbb4744a3c91dc9cb70b8437b82509cb3058c97f4e578a025112724c3cd1c6b131c2344e2b8a0a0bec3db4e29858e0c0a713c4e12a59201e272880699a713f42884c4982ce198c9124c478f9a4a5251ac4f9237d24ae15782a303d1248e13e830a920301bc01892a291eb47fc18948a985de2f5a434c51125161e9242bc2f928512156376879690a30ad4152813903d1213e105820f00e651ba426c2df28ad212616f813928aa51f2423c2cb289d207e273810c903b0abc151881b8c6607b240ac63b0f35201e044810c90030bf433287b484d31c9413443c9877a0f24268455f8aea2202237c5991c910f9682d905f030a3ea20e7c103020a073a1f0c47d0e810f5e3c883c78a461f921c5c36b06e23cd20afc25d02bd0e06375879886570f0c31e4001800238d20e4d4a51eae0d8c79d415d807615ac95b406d8c660292035c0590179017e00d92e080033c24000856d00d63c342cb805f0d1a178c2fa84c5056219ac3b3876f0f6d01ae0e4806b0655017e0e48f011e12017c0358efd02ba00042b2838d1df200bc036859907022072036c06d00020e3477c802f03923c2402f806b1dfa05741c583d7078e006400d8f090ada) (q (ReplayFast.packedGroup 6 0x4772b19c4ef0799570e2d9868aa4270bb41788d9484b758cc37b82d92c5a096c3e19213183630bc27091e92b8553362fe879aa42756cc8f48c1b181e13841fc893884b758b45da81af0dee1bb416c806b2c56096c909822105e630d4af58c2f1072194c8e7886703f61e8c0a994cca42730c461a95eb185e2f7c41c91cf2425096e3ec95b306260bcc06480a7035e0b4c043825b205940961698e272501096eb158c3517be57ac3bb8839106a096c812563d90822532b1dc2211d6558e636294eaa5234a440345637986653aea758f0cac6b0bdc3e68312ac671b140358c3329d6556ab18c5dd0d5558bea5c81d2ac5b01ac5ce50e9908643a2ad6d5ad186558ae1788c34ac53021c5ce56278cc21ed2af1c65d2bc5588e41f886303ad3eae0688faaac17165cb05562187f25242b0cc5a70ee13dce2fe8f72a8c71044178865328c5524605880d4a37746ec06c4e7b9cf64324a488fd29cf739ec0c681932179516e281945a91fb242447e520b856a092c0f4406b80d64952381d5b903d101ae035870305be482c18994e3827256e4798c13905be3cc2905c1392415514e3ec86312813514c189521385da538a741cfdb21de06148694e7b9f7e061c7e14ad1868a502401f81e6914b15142a5866a8e072e0c0358e7b03720b7c17a83130fb21f543be92130442479400085fd03d204940a388a50e0605bc7418ad515a216d4782521380d639ec16f82f506261f643ea961928ea06e42ce9213258d58660dc922528ea484e16f92c3274e051c0f448a5a44a4b0c452466d8b4619b273dc06b1cf61f0c16f82f70625418e16f86f50c6e1e5a82fc73b04dd1c0e2ce87029fab16742f24e7b80d60b7c4e489cd176a30d45c18e7b185e194c7ea8bdf04420bcc18987d5186216d4b00906320be09427eacb83176a0b7c12c81551faa438c1408c310dda1f548fe8313181e0ab404492129fab05e4a4d859d1faa44140ca912aa4270b7c871902b050230c4376885503ca093a73dcb8305be03243ec86312b660c4c15782f303d207b45ef8145014a39ec00a8176a0bf1bd416f95450bca3c14abc50598fb218c435141098112042273dc25905be03243ec86312bca1e6c92183130f2e12e415786e50dea07a40f68125028a029497680211cf63484140905f2426416282fc6a70d4617ec2aa85c9085d39ee0aa905e80d701ac73d82f524a957ee16b88069fb33f640ca912eaae70b5c8f0520b85be57ea73dd25500d60ab416f94b300d60bcc73d815302f253d42ce82f323d258845c14e7ba95601ac5c1830f15af442c87781891fb501ae03592548cbf17f4905406b986656740358ad7024e197c0b781711cf63b9c4e695729cf701ac56b865f02de39ec16f8313024e1f943bf89cd1d0555ce74187810f06155232fc2df0626197cab987cd186955ce03582df06262e0c73d8ad7037203243f2877f2ae605f4963801b2c52576c96186acaae72b5c2ce9475985e2f7c61885b528e9197e03582df06262e0c73d8ad7024e06e43cf87e52ae6006c02c820f0d261ab432f557382fa169c5c18bdf18620a0438791089cf701ac56b81272ae605bc73d87830a963a0a73dc22104de273473d557385be0c4c3e48c33091e30d45ef9573239e5862a6dc2ef29b53fee1b18ffa95af52ac16f806b062606e4104922518660324b11962715ae006c00c962b0f9a1a4c32f88a5195d58ae064806b244a06e4104962715ae1f943bf86670cd206e400d922501922e0cb1492c3114a4c6ab14c00b002a0b7c0a381e903ce18e40524ad7ac5248b456b562983720b7c3bf80bf245a4b9c01081e7028e576ab13d2250f3e1f944e489cd17061a4c452865eac470b7c18996010f921f7c61a9619239e2f7c617961f85de5222ac7c2d72b1d2b5e3f28ad915ae197aacdc5032929417e8f4905ea5f30b5c273959aa1d325043c7406d80da079a838d1cf1cad418e2d3826e80d701ac92a4fa9a1d206547e1406b9866567403592f89d173ea480e80d120c51c0e74585e480d70b7c18980c90e0608841378b830b4e05ec02c801b024e41c4b0f8e8b0bca1a7cb1191e900d63ea483090630582063c068905b03ba4072745c2df1d15587e8f4950d9f52587c830507184420b7c73d87632af21ab45c1506b9c6e3bdc0ca8f068e07054c0bc94ff29ea167438150599a461c3c8f490708e07589c639870320b25434130906aac4f47a4b1056259f523e940668fd0ac4738dc74280cf1e0558867d4950d2c3f065483252f9a9564be2acec13905be093427382d7056a21448fa85fd2b3958762e58554a5f3580497c561b9dee3b4c0c48e36a5f34be45da541fa3d2507c830561989ce0b5c16f8839126a207ca5f878d00fa09442fe9617856a07b297cc2df06264be45ef5615a5861794b05c5990f754be6b059615283e585a03bc07725f207b2b05cb832c163f0c87181950ede43a2b0bd06120b2097482f56158e0630c45ef81550502438ab03c2b503cd3a2e0a3856f049d394e7298e8a9cf70884b034e539ca6032c73d56139e663e240ca8e54a0ff47a47d6907f032a41caa5dc2d723c2210ca5d5611882e583e2d986888897112c268560d903e46ec069560b82aa2f7ab04c2f1290d581e3778ef0ac0b1ca4136557f85ae55fa741c0c923ca54ec08280010fea00942fe80a12b2501ae082806b1d05) (ReplayFast.packedGroup 6 0x5924885507fa0fe2f7aa7ac85d23a2478411e91dca0ff59245da815521e605e4a7a907eac9301ac13c8bcaac7f15bc37e562d859658fc18155d1aba234bc1418d72aba309e413e8d3ca8f348cc122541380d62f2a83fc59d20fd43a627382d721d2207a9d4c1ed03d200f49eb5221803e0044052506f807a0932822d48919c541060438ccca07b41047f080cb20dd409617594889f070b1c0ea48658cce3e0a37fc5a30cd5076643081d880d701ac92a42a1a5ce016c1c840ff88861342035c0ff05ea0a84170806b01a71f0c189406b81fe034c7918c3501fe0a8417080d305ea59a418990250f2257443be85fd0002480c03586230dfe0ad41128865139a1552432c1670416165c0d446ff854259a472d886480d701ac32082a105c217f400080c900d6029c07f903d056a58942fa820b0866094c0cf86ff185d40f681e824f02821902812cc350542208c432c8652c5928860108013014521966178c1b1c4e411441c40d381a6219407f82f505420b8411082510f220c4a432c06b01fe0a8417082f501a6409411088652c4a13cc3ce86e50dea58043fa8171207a021c50f486580d60a8417080d3204a2194b348a2109e61e7437a902d2cde3e92812c2212825288603580c9014e40b4064806b014e0a8417080d30442396c432966901fe0bd43be87f51f4a0b040d68a2105a6409441f8b8310c6063c0e94a2181fe0a8417082210fea40f43be920300d603245108ce319ca335cb00841102e25514b2440d3acda2194035966901fe0bd4150965d0f22034c043922081a701ac15080c901fe51e481d902d275218d406984990bd640d43a88c3081a7034cb37d67117054ea603580ff04a615e432085410bea4ea2b2ec86500d659a4b37962905420b8403580ff05ea59ccb2e902cace70a8417084f30f3a1bd4035966901fe0bd45c1965d1f4a59c60c4819520563f5481a565d819259740059413056a4b9cb2d566f80d603240539625206e40b4b378c2f0c22303a411c2e10dee13c43ce40d380d6208c06980d9015a0fc4745566f998631341408ce4acdb0a8417080ff2cd70bd418940d381a6208e411885d2bd5219603582a10faa0b84376879909e6589426988550bfa58b4ad381d710ca2104a96566981fe0bd415082e10fb20c4a410c82101a9483e387920ea443338c6748cc3189a339420292209c6b13bc71a83d4accf3c0466e4fc983163f226f7c6151bdd59961738302a65715cc99556619d020f42a21c307238a510a8e6c2cb239120864108939248e4732b1ec349222d58e6a8187b50a0e58de2d38742ac33171cb0c42058f560812986c129024e082a48cc2d50c1e24649868788ab37141c3dd5551a20643040e8902ca68f083c105805925cd4c660c98fcaa41b0934b25814ca0a330d4822d1cf2c3e2f7a150c0c905420462821c6490f411ea617785030e321ea281ec783268d0816102826c8407080c97f42a198660a8411090432c591e1e328840524190a8603595ad18660b6407f82f506261f7c064962d00d61e1ca7586c504ae0a843499663207a021c828503d85ea0b64189868f0d2e4c0c051958d2aa20084946966085430b6407f82f506261f7cb1a94eb0d8a095c03580c92cca02b498186c505aa1dd407f80871e1a139c98c902d108224e42fe825107e2085415a82250d4a082c2e5819f0e7e409c81e81cb0e9a599c150478785b258d407f82f506261f7c064962d00d658e4a3c90450c92198c34b86930d1e0944112873f04a63a041e896372c4a1e1a822cf0d263220fc2fe8825208951e6b2f965ca08b021c07f8251056a082c10792c7015a167406a83f10d49410e16c947929d51e1e3c390431e1a387cb33959b10711e1e89b90450f0e59a4b1e952cacd3387cb3387a2a0a31fd416c80ff05ea0c4c6189663251a4bc48219045a08a1d4482850438e9a1d2c82156679c3e0bbc6c8566585b20bd41079663856a0942b30d5d11db54a363c0928cacbf00f4129565bacb6083ab2ed303014600540df954d2cb708242d1817ca8070b843769402ac4b021c0448cd69d17589474580cb019e40cab2cc70f0ea9595e2fe8796acab2174a965653888211a4241935291a323442395651858e0c22b27c7050ea55936128964b0d731ae437d4aaf955e2ac40125413ac96504c12654e985f653a2b25c24d0afa0942b21c8b1118a0ed42588454ab53022c30a81d6a60b115425883b2a4270714160425b89e6096a07fc0ff24a9096e317879c81ff56a4170825b260a2ed407f87c32c5a0b4c04381af2c86094410a8221242620d43bb84ab1c3654b441f886329ba17f4308879d09e637d2b24d02d207640cc3a88437071e40d207fc06b260a2ed4ad482e104b623c43cb87990bfa12d426984f32c92338c66b964b01fe33a2b25c08928c54c16ad482e104b61f6447887972b6617f4982962d2c930b4c04381af204a591ea5c81d8a60b096cad482e10fb21e6426987970bfa56cc478806b1976343c0439025260a20faafbc5df035156a6afb95a8ac8b0bac184415782b2055ca63564185e251720fac2ed239e21f40fa8834ab53096c03596411b7a341c66682d51e1a021c0d7883f10c656a2b20c06b2b5a0b64b1a82d92c822ed2b21c2d310be56a2b20c25b2c5658b41288215186a06bc1698777106a20e47868c3284b7096c92a563fa3be))) (q (ReplayFast.packedGroup 6 0x1e5c3628246a5030b3c940545f85c620541678c2f181e02244038411107e517641295c889c7517461a8bb5186658ac035942709c624d2a2ecc3500d62f2c0ad8bb5019257d408c82db059e58ac3bb8c3317be139c10b969b103e01f4a2e894723a2517c437545dac565172b56c5fd0d8a1e3aafac0c902320b6c179968b2bea30cab55c503297907d610b81f4ab8b0b24ae256a98dd647f2b53c85d28e95a962478d56ad4751d490c8ea2ad4347dca3a562990ba58a2b4fc5dd0d565a76251842ead37138c41c5281a8ea4a02b4cc13b035523f647e8618a3b353d48ec5697859e0c22b4ac125024e068ab49c0c522750e062788380ad1b0e541fc83ec9c375a3470d8d22ad231f54189547981ea51e2b47c13b014207aab46c65b0ca2347ab45c7df06255a26113826e83eb1ddc38781f4ad0316cc3ac567f85d659ee1428306aca718bc3ca415b973a056c92a55eb84ee09fc6af4eaf86323abaa9cc2851b2153c617382eb1b294d9e3d59512a6070be4a9c52878e0a544a0e6c1cd106921c6a7888708ef70c7c1918a210ef5390627996809abb0a9c9a3485f883a177c35548538bba06a2410c6490425072e69e91c91ab9056e5c180c926ce2084b4481cb014e021c3ea806b205a056c42f8bca82b740b43ec8bcb02c640ac12c81f3204203d4078823d047240ec81387911cf240dc81785631f4a012c0ad885311460cc49a683ab06be10dc81941cb80d62f2c04387d500d60324720885f039541462be803d02a1217e618827b17bd072e064806b010e390427982d30faa1f0c3ec8bdf185e30c4828883910be21cca9695eb094e30d481687d50f861c3c17792f32212072c3a087912ca539063e187d902c64c0c8169021047208f4943902720760e7c1ce951d001602fc0d48e4104194a1e11c823d204e40ec73c9286a607058cb3d88572cfe4c0ab44c82126ce0b74b35482190422e72b43c7c302312086064882102315a0631a96258dd21e52af7c2fb2bdd4ede279879b0f32188c31a93b6a9df30bc61a968117e12086064936705ba20843ec95b3014e589406491e91cd3030c80e41cb85ba1e743628e69039653ba365c6cb0daa14d2b42c0f50dae0912ae6c59b0aa920868f48087185e573420288209c37195470d5683a8ea336ab40c2e90612224c44a91cf10ba3ae4253810cacff00f40d0555b854a09baa5cc6eb0f293996a6e94b91cc908d635b953d0e7d074e11a81d2a6cf556c619420582c6215c10682b504093abe02b93671d5d59f62f081a8acf359ec42b555b973a59e4a09955b1e1959ee15a8e58acf33c342739679282558a644a9644a9eb0b5ca7a560d844e3962af6c2e91c5156b607680f10ffd06660cc8b82aadb05bc10452d3a43a053a897c227058106660cc8c329e0b06e490081e91deb00f4668c573029d15960508099292600920ccc1992b5a3344188819925a63bd417981b92bda1dfc3e4960d00d603242b285fd0c1a303c4e689c9186216d4782456585ae139c3bf81b90aca1e3490182c1127e08a4420881f00fa48040f38579029e0034009800b10ca55b2782c77f03724ea490081e90142053c2b991011e0a44b4160874d044e44bc3d5884eac1b01ac6ae8e1705a20a1c8fc86d3127624fc43b8841103e01f43fa921aabdb4b4c6688311033201ac3f28bcb05a2139caf6878d127e2104b3d55ed80d62f2c2fe920100fa207caadc84312823a8c100550d825e4aa681f814921a533460cc8ef505e60c4c16d95ac833330cc77a92d3033201ac27382d725521f7ca86955b00c256a4786881f2bda3344068841d21fd56a64218941284d556e77a92d303323f2aa86c7df062201ac7e59427127e210440f807d01a2480434e90fea84f2f2c9e2d1f918614aa677a92d32216066603581990fbe59745e5419985e60c4c15382db28260a1c61882d709ce0664030818f032a4aa4786881f2bda3344068841d0bb6447a954c06100d620fc4128863255202b4b148b9d180203540eb85db07e217f435552a980c24aa482d94272a194aa60658b9d03ae56a42fe8c0f255230020ccd55b282620fc412885b2c1a02b41048153173a04bc04380d9278a06641f885fd0b561aaab06d6292c1959eea3a82018936306a0fec201053607f2b3cc8431282236c61852d3a5a656b46198ef505e60b6c18992d300d6504c5da95f50f9230bc61885b5050e1b4c88091072ceb15bc2f285430df9517e0d6945eabeb507c16b8c35185e59d48f09475047a306c8ee8935239e57d4b3bc487184959d641c8843239e2504afa8ea3184a121c60d545fa8be1e32a14c41d285159b6421894123f14b4ea0f92d30fbe59b2969c0c925a559b6a09965d850e30c277acb8301923bd408c54dba9b624d277acbdf1dea0c44b2e5649847e477277acef5170551d616784e101ea042a77acef524a9485e27380f5244d41fe16b84e710ba474490b4ef598662f7c83f9649282659b4ad6966d04f20bd403581b92cd259cc3bf87c91dea0b0461894750da6441c35d963eace74144617566fabf6486478c566d8f9a1f7cb3796732cda20e449a8f0d23f23392b39cce91c3e59c636994eaacdf59a461a966da39e5134618566985ae139c41c8935242f207c90b878cac93507cb248bdeac471b4c8b0507f9706032408c966b20fd4f1604396231e19010602093c4acbb) (q (ReplayFast.packedGroup 6 0x13e423956d58a9e15143a156d38812570ab68ceb123ee5942b67c2eb23b6521ab66c54f0a7a1c02a5cc4f129715b2e1758c349ccb02443088e64ad9306bc0fd56c79d02052cb62c14907a155f627892a70f31525e16b885d23a2207cabe807d292d5b0e36b8d8ead8305bc13856bf8512442ab5ec56d0aea1dc2b34c56d2451421684296691ac142163699084817b02f495152d182c64b4442b55d1aba231cc631827718f95aee33f9126aa1b438ca8690c0ad73003400580bead6f053c00b853b04595a6e28387b88e8b1d143db566f85060a1c6dd565d845a0b02b2bc6370dd21e5aa86c1851f95036606c92548333141ca8140d981b20bdc0cc82dd062506660648199023151ee09f81a0a8271afc11652a98a0602c4b37528189e2490a087c2cf09c2043a7c9c15505023e4ca3b50db865245e2822d1db1cad41068ef89368de31bc412841d983b2243a06cc0d918692056030819c81b301ac06c8bca839717f4782415b85d6571206cd25503960b6cb3581cb0332587461780d9181e2ed4208815b0ca630c416788070b6a51ec41f4685811246ec40340d98396066406c8c2e83335a6c0cc40d985b620540ad83812d220c4c17a80d9059e4a048208839107e20f4433891110ee421c13c818f031206543428cfe81b34a04822883f104a03642088c0e8d0b194c17881fb03fa0a7c06782472cae1a12822c089181d410607a8c1a839701ac8208301208a32fc16381caa08b4104162969b05d60c2444991cf00d6056c822812f010e4aa2820d041282542163688d52a0834214b4d806b02b64104b4d8b9d02b601ac097819905ba5ad4b2e90daa10b5a6c035815b210a410666690412a1942165ce969b02b601ac097819905ba0e04b5a969121b609e46c280f521095ad6a19814b0f2d595e3629656ad6705c413556b182e209c2b48c2dd05e65a42b57c2171b1d43be16e838083ef07dc877569b8302056a122c2c5048916262c4858f0d055a2e165878c8d7b169435e5673835e0b34437566f8cb65a32b24c2d10f1d4dde2bc81aaa66b150c99a4def9bde37cc67386111c3137be6f7860d26ed37be6f78ce2ac3b0b8c40a415b82b64952ae4c13b2b9157d617186df0f3152be17182c0a83f04f42eb81aaa3c359248f053c5886a449a9b3c13d03d5138e27783d509c60f4a95ac5d52c39486e0f385f523d315e431e4d8f859e51e4a3a40bd803e006405e464f8c9e35ee2d686888eaf1c443ab46bb84ee0c0a271c3330869056e271815b0d761f0c17b924a8d77056c8f484e3170601ac5e592b505ee0b6cb1a95bd03721dfc35d8c33059e35ec36991f9127e2104a57881f00fa1fd413d921a9af7385caf58df08d774d9c35d8e1d04f6364a35dc5ed059e39d40dc877f00d60324b5193c5127e210440f91e100fa08f43fa82c10d7630c413d8d8f1b0a101424c8d7b0bc610d48ce5367986606e43bf8c310da647e449f8841103e01f43fa921aa56b0bdc9259367250d47a627182f702b647a43e1924aa3d30664271815b23d2507a90dc2d1243607b443b85fd12764ad2a0fc2db2b7a01acafa8d611c3a364c13d941eacd31b5c70255f580d62f2c16d95bd176a0b5c3ba82f705b61dfcafa881f00fa1fd461886d323f224d449d887717be0bb410b827b106a06b490d54978bfa07aaa1fc2ed287d1aee35d86fca3d301ac5e584e302b6507c61982cf05ee0b6cade806b2bea207c8f0823d047259a415a80c923d2030ca4b905b027a1bf4398826eacd30b6c17b877f00fa1fd4ade806b03ce0b0409e82290dfa525e06491e9292d57d64218941278957ae16b966eab9302840f355bd85ee1f2418944e389c630d2360c6c1089208b2ad7c2e30c764ea48fe55a98c6254e69d4879689c72e0c27192549a5f54e469e95eb1a5d54e6ad495eb2a7156a66dd827b1ae5565e114826ca84f085c121528782c60be4912521585924722115c78104560b024e4c13b0341159600e800f0149138e271815b250e0b6cb3582f500d615944e48bcb242a0b3c5ef8c31181e0bbc10b827b0e1e201c41c91cf10fa1e8c132864902a6489290ac63b23fa480477086c500fa04b41678bdf18620bbc10b827b0e1e090c4398879239e2104ad749c985b601ac3f28c33139201f404492010c66303a4e4d597284d159694380c905b659ac17a81b900d6058c42b92251796192416795a90fb230bc2b28c0f0822201c41f89112aaa06842d5813b0d024bb490a456585b659ac17a8163244a56a43ec89cd139217b431d91fd243e1c042438564ab532f2c16787e518661a3c27395a92b7a4802943c2f505b65a44943968b186659ccb34528785ea0b6cb459691186630bcb3491cf250e481a271cb8309c630d22b2c2f30ac953be162967e89c7138c5da4565a9de09c41378169056a1592a77d3910e7a514e0b581a88acb15940f644e3819204640358bcb059e514c618815b09c60b8ca7786310fb253dc3cb93b5102a13c43628bdf18364a0410b827b28f153be6178653019247a406180c520cd514e0359453179551761648308a8a7056c2718bb528a60b8ca7786310fa2177494c88150d564a0460783f1107e0224a2e54efac562fc416782e329de02241848c0f112a18ec42e929928bf51d460d5453859e0b8c3ea93b5102a0e04940883d10ee2f7c60d945f042e03d4a298631025a) (ReplayFast.packedGroup 6 0x22b496f4ee58f061e0419095cc9dbf15fc3c0877d08ce1bec3b58fa29dbb3bbc7994ec18efa1dfc3a483c69d5b23fc1398cfc9d4b5d64a004e9d87624afa1abc00b1d320d5c98f4e2f88ce1bea6c6c49b2801340e76f8ed91dba2ae47724d01809624ca3a3c5a50e8d33f61b8938082bf012c19087830f021dfc09297bf0aaa155c2be8cfd1a021d1c7608f9b0ea2057a680c7810efe340267ec7810efe33f4680c7471f0933f63c0877f06e23d3c3a3c47d0e8d29ee1b583711e7129d62ac86790b79240e15c82b304d6060426184c903525f1c48185810b9e172c2cb859b08fe29d47778fa294eb0acc15c826b1dee3bfc15e82b304161dfc53a8ea51dd209842388a7b1b1a194c6c54a7594ea3aa253dcd0119fa1c346814a7584be1dfc2388d8d1b164c7c3288e9c94db3da4534cf5506ca3952481c12505720acc13581a90ae65f1c3c1878109861324bdf8555064211fc481876d0ede17845348a7b1de63da453683651d5a3c747a584710e3d29b671d8e2f04be11c453649038352130c264832108fe0ae4159826b120629a453d8a751de739447b183651e9d29d63bf8a7504be098c7554a7b9c663b741b28ed892070c8415c82b304d606041af85df12063bbc77984c309920c8423f877f1f46097c53aca7b14da1c3453a4eef8efa1dfc29387e492073b5c7558f1f12063cba534c4c309920c8423f82b9056609ac3bf8a6915322aa438c8f2f1dde097476057c78f021dfc2cc87670e7d5f16799874f1f455f0e2d08f0eaf831d947c457bf8f061e04092831f0afe1552bdecf5d1e820d9472557bb8aba156c7a557b9885610840538697207d5ede07a8b46af6b1f7cb3557b3881a183471c57b18aba0d8c98457af8b2e168c0d257ad847a221a2e1c4ef0b8611a2bccc2eb09b25e62bd5c6531da15ea621286330d4d5e9e16a860f1c71576e3bf95daaf4b0b6c83f56f585f25bd2a68c2e109da5342bd1c89b237f23248df456984fe599201bc0370ad204da994c02f032a161c994933aa5bf165496f44098826102464a57a1a8ae46dab50c4ef07a943c627e94692979435eb508302a17f42fc5a5840716a942fe20a840f1b9d3f1e85f8fc11fca060c7e350bfa1ae063c0c490bea1af435c0c290f0968b104c20c8b44a813139c21c80f52eed48e616d9408807700ec9f5923906615e7e16e8796a4bb0b7c09c925caf3b139c286923b23b95e6e2da82810eb55e661658cd310d2238447591d1113a57c43a68306925324a4af854a18596183ca509650af2f1bb4ba357958d0e5e4e48888e4af2318bcbc1578f8c5e1efc3ca578d85ba1f64ad9578badae226a877c7d521dd5e2617e87b4af0f0a14ba057858b360d52b3fc515253a59fabc1c7d129715e0616282852d9d5dfe31193e8aefb18d4379879caef70b14b3d577989f21442bbbcea30db6532abbac2cf02155dce1788868ae9f5d3c1b8836b2219595e44e830a8213139408443d78d3a0f5a97dc2e32cad1d763ae92fa9e8b07047a2530d857600042fe82a903d9213e986884ea5e70bbc97954e7859a539a71cc4d91c7133ee1778cfaaec70b24bb1422b820608aabb8c8e114695d1627e97450a211ae627a86b8aedf0b543c5576d85a60432bb5c4fd17155da611082512ecf0a8c13757658946123c1ad5763a6fe0432873cfd1030a439ab98c5712e615d86a208bdca1cb3f34872818921f55d7e27e84f918595d768878fd106ca445abadc37f09495d662338250aeaf13f45815755a7da07b2ba9c0150016028aba8c5a90aa9070e0e185fa9fbf3f741b18fdeae9f44441b29118a297450c1b2914aae9b0b24950574b9fa63f341b18fceae235c4423457498a6e0d6aba3c2e10f3951a6a34894cae8b525446f574389fa0bac95057418a2a5cfe94e830aae570494b95547d85be07a4a3e81ecae7b0bac768573b856a08849635739814a0514a2a906eae6f2bbc57f954316055c061129700ae6b18c4411573389b624e2b98c03f06855cbe03e972d85920432b95c12903d15ca6a6c8bbaae4f0b2cb225725a8020f42b81c5fd00014c962bd932488931124b815723a4d60cf42bd8252ae433f440c490e6ae3f15bc2b9824eae3b15c41a14db78e1e1c646db571b9b5602245a1571985e60bd4926520b85be482ab8bc4d72a855c5617095450f3921a627e8868ac9b112cb26571389e60f32225c22308953e5e29d8f9688970ae4112844aae1f5c3c57456fb824a5beab88d26b04a55c3e7588af4ae1b04fc021570b97d65c267588b92813b0274012570784420bec13557058a7e15343225703844603aaa11c53728455c0637392e8adff136426b8b5688c3119423051ff85be47fab7ec85d02195bee09381a0adf32174758555daaba3c22b72c57706795b7eb6f96e5170e09fc5bb56f785f61cc4acb56f3810e5bcab7acf770f755bce0488af4a73f1dfc110939eade3160c2df484d828e15bc4264fa9ade23ea487156f1ade23f4c0c58fcaade306340c49100addf0164b0056ed919a11ca999d20326660b02b75c5b906f15ba68ef830aadcf150c29b86fa9e6b0b2c79a95f0904f211c1658826adcb0a2413e8be2adc70b9c13256e196e609f45d456df96f22fd41408bd4adbb26ec4c994d913c15b6e5c8827f174151de1769476adb3094435b946fac9651bab6bc8c90a292026404830a88e7))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec45187731df61bfc71b45919e5e065472843d7865a206c7c297c107ad163691f850e87af0cb440d8f851e821e04159877f05720f5c29b873d0e7e11ac75a826b1c960154195802f20d601a440792bd06a616347448f7e87af0cb440d8f85078e3c947a086c50a561e0c3c082ab09760ae4264812504a211a474c814f047a114c0098c610aaa392c2d381891dc50f1e47e877f078e15742ac83d6878f0cb41958773078e23ec47c88ff11464af413985911e563d2c2dd8e4f0dff161c017934d1d5a32f495f843909fe0e5426e88ce8b230cb419586ff0b223a5c71f8933809a4dd22c8c57d06561e043be85910df611341978f5f007238b22c8c76b0ec23e8a1e3c58706561e043be85910afa1bfc2df85c10cee1d241e386fb089a3d547508039065e229c40b8e55009a33f237fc57d0b0e0cb419587810efa1bfc7978f1d1d261d8401c86fb089a0cbc45092bd12664e04755846b00aa0d4a499ced7031a38ea37fc195031638cc2be87810efa39443b086fb090e4e022c8c32b1e5616442ddc1951c9d16462df85c10cee1d241e38f9e865b23f477d832d103641ac33b859106564cec47c92bd11ee3aac1958e370cee0134994432d86561e0c3bf85bb1e362a6c1968f4714da5eec37f8932865b2a6c55c8f1b0b76206c1f8832b0a5629a4291877f0efa41ac64497b1191e323464388fb09b213f44518ed105225ecc1964a9b957216ec40d832b0a563dfc792870505660ae47258a9b1dc609b40c492b895733c6c25183c692673b644998f1c95371e0c3bf86fe9267015c49945bb9e3623f440d85bb0a6e0f1c53687492f762a6c55c832b0a5641ac2518c88957319e47854a9b90360cac3c1877d0c7a0e94835930911f6228c196ce37065a3bea47ec81b1e0d16ee3c18781024a16ec47e855494db1dac1e34a698e0a280676097c491fb14ac40d88fc93fb0ae412848fd8efe41ac4fe8651140116ee40d85790b763c2c33c8f068b77206c2be8a690af2155c2c8832b11fa3df47a18f8b0b7623ec45192df1d3523f640d857d11fa29a63a483c71f121d2c7cf43c78efa1dfc1e348fd8afa155c382881b065623f4bd68f2491fb17bc2c883190b7623e495e88f711fa23b43578ebc91fb2b6c2518a9a90370e3c47e852b0ae629b419582bd05661dfc40d909f0416586c6478c890ca6315a47ec52b0ae629b4787481b8d3e3c6a195c35f11fa206c935832b1572246c5344ab995720da41b28f3c9573391c1b08e3e86570d7c40d926b065623f47218f3906de3d6453dcf691237148c48d4a6d8b2e505a40dc8fd06560d7c40d940114ea1494536891b8efa1dfc48d4a758a56133425d83cf1c620f3248dc76f0d3e1f9240dc8fd06be14ac15582b9123617ac40d8ef52eb223f4295835f123617ac40d8e310656133425d83cd0d3e29b240dc52b099a12ec40d8e81079e1a6c1ea491b91fa14ac25d84c9123601049a4491b85560ae4378481b857a0aac40d48fd91fa0cac1af852b05560ae4bde8ea5008123f6195835f0a562164020940111fa216653d8e4306c638fa36ed2cf1c8e0dac7ac4357823e3aba195ce3706ae21641af837318e21b741958195031a246c92d8ed8923704942bf93371dad1b7636e94010a56010447ec2ab05725d6236ec7490f021dfc36e8f631e9d1b763a78f1c8b7b3bcc02e928286570c841a3852b0f06133415f84c30976049477d8e810afe0104bdf926b2802071c99b86bd045e16042d083a5089a23f41958f9508ce3e4435786dd123619c49978eba86575efc2c0857f157216f453a867706552ae693583a50a563a040e388fb11f2241c3388ab90bde19e430c4ab99e06130c190812509761e0c26682bf0afe1af455c9137265e3ada47ecd031dd217bc33c88fd14e931c642c834706be1dfc2ac8c711e7a0f5ebdd8f4307ae3d52638d40108ce3c7a42cc35706e238da0b0c11f0d5e098c29a885902c10d5e3a383571c951d1e09285731dc90d5e1af828f9e4a14ac3c082b30efa1dfc15c8eb512063b8c135818904ba31ec3a38f850b260d5c14787490e9a1c347c08c710afa121c37d428f83121df42958c7918ee0a3c24d822f18de4f5c36d8f808e8f1e043bf874692072474ab08e7e8a57240c295835f24b65f2276ed55912bd14ae76e8eff2b9a38dc481819f030204942d493370af215f478397cb0a553ab60248cfc8a573bdc7898ea90ea20124756852aaf973c2c3c1877f0cee19e43358f0eab9b3bec76e8903024a5732bd6cf811e823e1474c86af2f595f2676e8efeaf8f00bc9d155cd8afe5732ba8c5791e15573677f93378f061e0419097509dbf19ac34b8e549dbb38dc481819f1dba3c1a744c7830efe168c33a866b040e3a241ed8f6d0d2e3e2276ec90303021e0c3c0858706d63b7418f857f2f7e4b5c2d38ef72b9a4e6c99b874f1dbe3e6a99bd3370a5619dcbe3832b8f061df4785832b1e055f1e33e8f0eab9b240c76e97bf0b4e0dac47c92bd1e2e23dc7544edd9dba3bec789855d005e01340c087810efa15f467e91b310221d2445186fb089a3d7a76ecefb03020dac0268ead1db94e063c0877f263d3b762ad858726124cec9cd87490cee3b7298fc5a70e794b7e1b188c09ec7169423e873c9ebf15741b8934c9e3f15642ad8f8b1eea2ae47af4ef38f060af4159877f0b4250641048674915b) (q (ReplayFast.packedGroup 6 0x23ea47cc3f1063e21748e8881f2b0201f42fe83d112060b5ca2784a31569206e4da83ad07e223e440d870709ce23ec47091d12b020c7c42e881f00fa25de2fe83d112071264555481b87e2124440d8aaa8e0f2afc55884ef0e0d23e61d689b50e2a238449384a3093e113427387850a7a153c37d88f911f62b5247cc49f07e20b5c18f944f127e210440f807d11f21c1c95d84bb091a23f636896a307e2139c190801b00260c7c47d8a5715960e442d587530e0a1c34388825315b229bc9e482fb24ed23ee27d851091f3008c00d801300422abc51a848d1559233e1758306903713ac383477392ee01ac52b474785ae21748e883af103d1cfe1fa840115650eb61d683ab25f11c5642e91d12ae6114c8ee46798efe14148f9451d8a46147433c470786460c7caa583cf0dff17f435ec07d25f119e618f8f511eaa146c8f946718d3607aa2e6c5f50bee083a2e0c0cb00c516f6093855500be004c9e34033809200ca2ddd74f2e9516a637b94a88b230b5430784d90f1914ae2b18590878f0f1c5c285b3170d130e0c890fc87af49ac04f8e80878f16dc2dc8c36868f447c0c890fe865f0cbc6558e170b6e376a197c32f195216cc643432f8b6a16e46ec432d80d62c32195c8e123710a3e72e88e082bf0b5cab840b7881e37da01ac15f094600d40af80b70a56010426682bf0556130c25d877d051e0cccb26428f806a562c0afc2ab006a5004233852b13fa010205bc035091a121ca00403582be00d402e85a9272e496a01acefb006a02dc1958e3702be1d1c783867f2f8e228c47d83c6816f3c2c05b80350a5638c41978efa816f3bec0af87471e0e38dc017815f006a0fc453a832b0aba4acc45388a3102e23ec19680b7068e0a3c33b96f0816f0cb405b8e36865b057c3a38e37024a3c1c785818d0af24cdc769428f86421e0c3c081250af25f0c2aa4035865a00d41478e4b0e8e390a147c0351e060cb41478f5d065a29ea147c0351e061d1c1c1828e806b0f5c7818035065a390c3c1877f1c9a168476f4035806a057e1968efe806b0f5c78180350ab20e0c2de83830b560cac29582b305723ca40ca85bb120609ac75d8ee918d609840af45bb8b5216947748d011f290f5e78180350ab216ac19586790b063bec71b906b0b7e23fc1398ead1d510f1e7628ed2806b0cb477f87471e0e0c843c187810efe049401a85a10aaa19ac2bc86971f1900d609280350b025d4499b4035806a3bea05bcead1d6d00d601a855d06420cac3c184cd057e130c25d81251e1e3c2c2c185790b824cec35e8677140100d6195852b11f6228c7858e311cc200d405b83a5068e1a7478d432d87ae1e0c3bf83c7065a165c33586931e350cb61e3832d07b614ac7838e85254a1606769818d1c6d0f1e1ec8f0e868f1e0c3be91e8865f0eb4730432d9df60cb453a8319065614ac3c187810efa1dfc0928e9100720f1c2b183470ae60cbc1d58c81193627d44f88c9d257e155445085810b9a165c2cc85c91932325c33d85ff1f2a1c1c476432f868e15cc1e385631d2200e41968a75065614ac09285bb0ce2113419788a7102e4d5472346718f021df43b686fa8b771e0c3c084bb0efa13242348f750b76114c37f8ca313ee18342aa85c919410d1e1e38e9100720cb453a832b0a5612ec3be84c9068e15f423486710b0e1c547ba84531946324430693408e2b4e8c91787728ce33db47c083ab08a632421a3c3c70ac63a4401c832d14ea0c64195852b0f061e043be877f024a0d1c39f8f6d0756326c4fa89f1193a4afc64b85ff0aaa228433d85810ce23dfc47692d70b3e3b8c7c2871526891cfe1a383c7065a29d429583d7075619fc64b43d7865a3c0a1a3c3c70ac617f47488039065a0cac3c0877d0cee0d1c2c385bf268223ec226845311461aac9d18f750ed61bea1a3c3c7065a29d41a3832b0a563db41d5839119010f1e748832d14ea0cac3c187810efa0f1c7b785790c7a19dc1eb8f6d0b0e4d0422684531eea1bec3b58f7a878f3a441968a75065614ac40d88cf11f20f1c39f8453190627dc785852b0f061e043be81251c6215e473885550b9218f21e3c52b075a324422983c71f0123e61968a751036233c748852b11f20eb464884531e2523e6748832d1036233c2d58347065614ac39f84530722320a467c7810efa15f437d87490ed61db47c48ebf1f1a14ac7188e7c90373a441968a75065614ac25d84c908d215f440d88f9119e23f46408497193123f6295832b11f2233c1fa88fd1916124c64348fd892e124465548f98906120464083f5190d233e195852b0efe233c47c88fd190a12441fa8ca691fb1dfc3868c8f09220fd465748f9993a1c3464948cf9e2e1dfc9c88f06903711343c1877d0b0e4d0433b863d1e151dce2c3867f26751cfe2958f8b1c6239da37fcc9b13ea32442aa86d10b9a32622ddc77d190632343688c8b0ede3dea2c8c0351d390f5e34c8f7a878f3cac29589f50f061e0415982b9024a15cc2aa859d0b3209b47758f9b04be31b2196c3d7078e0cb419585910dfe3954799855b0b0e4e6c47d88f911fe228c95e85ba8dff164440d96128b773d5413987730dfd16461e383d70ab60cb440d832b0ee6148c2dd87490eca3d3c2c88e512f6223ec47c88ff11464af413986fe8b77156c3be877f0fca19dc83585870b7e23fc13988f9257a) (ReplayFast.packedGroup 6 0x10c6218843509d619e2102c2fb04091ac653280f52ee9181628384d08b7b0b64b1a455392f6261c307895e815f13acaa54037806e02bc28ec51d06420c8c19283150a4e146429083611eca3da4268451d863e149c28c85211eaa3d448f940af806e0c8428e80af06de0d847e740af815e154a2cac3711ff5159e09c82df2b6e47d22a9c03706420c7cbae451d863e02bc28e910e8a570dcc7f5451d86420c7c8868037063e0da47fc803706ce0da418f8fef006e0da41af853d063e1dbc9c983d91fe50f9e44d88c90a210d462778468815f02bc4e6412384420b7ca5940af815e0fc418f81230a2a238442e91d1103e4774ac0807d0d8a17f471a89c0836f0b6cade4123815e0fc427384fb0a2623848e8812311b6270424d89da82474744ac085fd0f0a2684a5296dc82430484091886e815f06dc05796a307ce0d42227c2d92f690f9e1f8851511c24744ac085fd10ba207c01b8321063e0f9c2c885bb222a1a7c4e943e780fa264c9e789a086a3139c1f881b70a2a238442e957323a2477422888df0eea13ec45f83952b0217f4b518351146e28bc1f38425294a28f4bd38a0287cf0fc428a88e123a256042fe89632a6a5294501435187e200dc0db851511c2474446f82d7289e23ac44e91cf015e0d7c2a9854b0a8a14f42a7831f2c820d4421a92a312ae276c4f480b10f8a41e21a8c11124ea26ba0dbc0af2d460fc42a585450a7a008c00d80130a9e0c7c010877314ae038400181b7155e0e541a885fd0c2a287caef81eb13f200d42de90e486a3139c4489580836f037c07083f1006e1e142a585450a7a0c842a7831f084a2b3c0db8351143e18fc30788dd1fe245a483a893d06d60f9c488868086a3153c29e85450a96109456783f1006e0c8418f87f30272577c51d866f292e17f432a916b121e1a041b58ff2836f14f42a2835f06420c7c2f385ba815f0fc438a88e10a2a273201bc0af06a206dc55f96a314ae1dcc01b89b505ae139c3c287750a96151429e80230036004c191854f0042147420f842901c22abc27a8acf00060e5478c8935127e2104ab98eb1089e287c45f84a3091a0b7c27b964c8a3b00dc0db80af06a22afc38a89270e0e26d43c2853d0642153c18f851d08a6128c24683910df62b5456590b50b56462423887528a3b02bc1a881b7157e26d4a5d84a315a912ee22788be86a31c1c18ac5250a4e14642908f791ef647ca0dbc499136902be38384e7061a165428e80370e0e26d418a8323063e237c47088e511d6219c923885d23a21c5441289112ae6207c8ee958100fa14ac36285670bfa22844538e3507a20f544a9841d083e12ec25e8ac112ea3c042ff807f09f6286c30280af0d9e1acc528925d13ee06dc058865503fa035c0c68688836f286c16b8775147206dcbd291e5111e2a141738a6a815f159c44388ed2b5a1934057835107dd18165608953062a1b1c476864d1af5165601b859511c221748e8881f076256022cac70709ce0c3228ec7070a2a00dc4da88e10e2a240a232c089287900de01b84a3136900de3838747006e27f208ec8e10a2900de383874708ca01f401b811d063e26d416b84e709f6144c47091d12b02513c4bb411d89ce0c7c55a8a3f07a100de23287070e8e26d427387750a7a004c047809101062a6c08e8add144e206c27d83950a26237c47088bf10ba22c48e894972ae60ecc8ee814f0c0a1144358822f006d047638387470a2a1c1c3a38a9b0106024404782d709ce237c47091d123ba5604a2788db0d8e0ea4302851d006f4744ac091dd0ac22174ab9870708ca1d1c4da84e70eea206c190831f22ca3cec79e854b0a8a14f418a854f09f622fc0748037218e16f487a811f00ae1654a63403781d2047401b88450fe20d3c3bc481b86420c7cab2451da3a256042fe8a23294a2972232c7070a3a1d1c4da8785103629bc53d807d12ce10a420f87ef08ca2a6c4e944658e0e1e1428a88f915662ad447088e509ea13ec8e889112f4e47e42328a19149a5e9492e8a3714da27d253dc7070e8e27f6273881f13032174470830c92cf1c1c28e874714de26d4273807d13fa260453d8971153613ec28988e112ce23cc76e4967a3a2139c46d94a512cd2a6e16b84e72f663c6430684af112129ee191841d09c629a44ba4a758da25e724fec07d0e8e29bc044808713f929be38384e7147f17f4ac0893f11920c324fec81b0e0e14743a389b509ce1e142a9854b0a8a14f42a7831f11f227f4277841d0df61fbc5378add144e46e447097a5254628fc33780b10caa41da537c51505ae139c47088e523a22444a2788db14362b0452897a524ba28e44fb8a6d8caa47ea534c6d1140313ecbce49fd8e0e14743a388f9136a1e1424c84f491f30c8c18f83d5156a23e447ed6d7127d23e616b831f064a4774a2786c508d22aaa40dc31f22291d1e38389b50a3a1d1c40d87732d46126455f481b85ae139c2a585450a7a008c00d80130a9e0084214841f159e527c5574747936a1c1c28e849915aa1e1429e854f063e2afc37d86d122e9147618f851d0a4e45e2383c9b51036127c16b88f909461d1c1f8870715aa495c47e47478e8e23e447e8499093e2afa47ec8f9091a1e1429e854f089a1bec47e849f15a923f649388e1063e1b448c18f4b1e92149c47e48f989ce23e43a389f091f3139c47c89f191c2))) (q (ReplayFast.packedGroup 6 0x13a42a9c553006e389c51544e9a26e145450388e512221a043a7874b22b9037645280dd08631f0c4f04325806e2b7a18ac74715be28ac3088ab681bb0c54452877f01ba0c94278970329ed037618a8023114a152c2a2853d06420c7c31f80dd144210c450189cd09d2124c24888870cf2178c29281c888630c8c18f96a081bb008c2a5853d0c7e037427484ef1406273206ec0dd022e273206ec023062a22943bf91f300360c8c18f87732c66037218ac023114a152c29e84b5098a1eb428289cd09320c5431f811106460c7c51083d501b90c562a5853d06460c7c08894f7144210c49a140dd8a9614f432094f71405008e0118315139a320c4e9864901ba145447088e510ba244440d85ab0d0217f44e684db114a1d842a2853d0bc617940dc82fd0026126401b8c89040e036ca5581a103da49cc5318974991306e4071820900fa067c77082c30219206e190831f0722206c4da4c7b80fa038a06ec54b0a8a19ba011c8a50efe320c4e9831518f6152c2a2866f05fa27344f082e3004617f43248c70804706e416085450a7a008c00d80130a9e07b40f480dd04124f1c0b181390459320e18a88a50a9615143378c830042004c0528c890231322e2768678991306e417e854b0a7a0b6c0f680d30c79321e3e1961c9907320c4f04c85862a2732641c8a52c3a1f04b434c7b80361dca638d7950a2931aeb7e88e0968b00d40f44a2faa4a548a230c2e1299d0c96191831f064a11845174b0d90b25ef2572cf5711c12b661698e64959b00dc5724abd89fa27a2557c035057a0aac0f440d385ba034a556c4db23712aae3088ec2953f13cc31f4a9789b613f47688513052223844ab8f571375294e165929e93f30b6418949638802258a4d0c29528e91d8601b8a5307ca128c24d848f0a160c7c3b089a1157a2a645668aad08261ef419489f89343128c4da84f90ec2136c20989a094c751d4531476187ca274a158c7bd0efe47cc15882a90f6e1d843cc4a538946294c20083e507f62a7a529c49b09b6123c27d850f11c2217454b8abd28ea294c01b8a3b15992a5e26d84fb1343143c470885d11be233427d84a309360c844e089b5069210e454b947508ea11cc4d08a39134e09848a84a978f7a2782525d0bf081a2d1240dc321063e206c8b9836306d63fb250ec7bd2c39206e190831f22ca16548c343e587ca206c4fbc30124fd206e40d849b1036128c24789e1155e0f9416489f709b613ec1fd850f11be238442e8a4b155a2af47589475143a57945294a4ba48e2abc3e2834914962aac1ca8eb107d2286c3248ab50c621db43514a4b869210e44dd8321063e0e541948f37117d27de26d8a99152e2a4c27c83f50a1e238442e810d28ea27dcaf28a4a959722d44724a578cca5482526c2fd14ad206e40d89e10f7e1dec4dd4a31a53a0c1a40dc3e5059200dc26d89db103628c45268569113623245654a3189b628c46238b0c946331843df881b074a0f9416484db13b628c463592ab15b22874636d6f911c131ae1f289db0592206c6308a310ad2136c5058c479d6227c642e89f094630b843df8631248612d4a878c471461318626d889b119223ea623c7bf25562712518c56914622856174830890370f9416484db13b611acbbc88e111d62174462889d021a201c758856900fa27843df8b0d11e20b8440d86312486577c9e784b5142a5b549e187b6942b151400d817b2e0d206e0098a0b12be286c110843904a24834362881b08aa0ca450a4b0d8f7e264c571c2e3156a18c494096cc8ef72abcb0e877a95bb141c190832527c52b6e13f830a95b34aac5568acb89f629e61fa8512949b0c841928acd14f2141c9f14a07806e2b8a1f2c3e5022226ba4c6ca4d1d62281a4c3c64907d923d636984d905a249443c543e58a8a14f400d80130042261c47a80bf24fe2634565817b133202c42de814f07c92b56058973295970bdc52b82a72c6923d64c389af2c6a0b6416e853d0a16004c16d815115962b54010801b11ea030451081ab0d2a3a2a56ac7cd25560bdc29e831f064a311c3da9315096a4c040d585df08d2129247ac7cd0cca058c47a4acbac6a0b64009853d05b60544a6a963505b60b64009853d02a2151400d8acb0cca49640d04acf89b2135c55b4acb8f9a0bdc62387b50a0e5b524c3c96b006e261c16e9634958f0bec394955b2769278601b89e095830fdc1ca942e957f00d49e34ab989c21b5c8f84ab585c618c43cb4ab185c651aa557c425112313cc4484aa5a8ea523422c4a37946e452c7f14a9b87ee534a547c5fd07a929ee142830a94df14f42a786fd0e0229b62788a5d8fb218c4a7b4a578cca083a528c6311dc128fe0a68252947b0b64a544a3b89e6500a51cc2212ba528de7ef836b06e244fa517c4f108d1206e214881a91970b2c4654a198442580a501c037156e152c29e8013063e0084054864514560244758904920aa21741d5811c93fb176c35549f9885a45e24fbca93012228524fac2f12e8925de175886892eb00dc5634967ad1a491c41c4963880625ea4a9c8e123a23a8a481c283061523e62078512914319dc219489186460c7ca8b488795262a7c2a5853d06460c94552863d0c1a3c247c684d08ef310141fb89708ee7038400147478e8e2acc30a8a228e8f18343078a188e2b02c48334707806e2a3a359c2f52599) (q (ReplayFast.packedGroup 6 0x49244c949c593d2271428e8a351399282e010851d139a27a44e28a0789f225ea501c89b13b7232451a47618a3a27344c0876113b527a6246898115ba14744e683e50ec200844ed89b513a6269c20989c184fe5d024d7c2c52cfd2636144830a930300844f482eb0a3a273455e897b89b625d6164929e92e358743b591fc8a3b127c28e89b492df0b2426d82eb253d25ae66988eb113a0baca2e4963a47a28d24afc89d15b523e61a4918a91671c34a5e4021804226ba452c8c711652246175888789fa206e26c8a52900723c4b9a87ec8f631fb4b0e47af89b6334c94e874c8ef71dbc3f447738a0a1eca3a6c2c9119d008608880208c830a44086454f8faa58722a5c2f327cd10c627e8eb8817b1064057c2f12f5500863208545003602bc010925905e6492c2188773022a273455e84db12c61d32057c0230c821de44cc877313a615142a5854f0a7a008c3208779017a1954057906683ef41b40fb913a8ef30bd491247738ee62782010c6410046006c01080bf25e91dce32082db004614f4009802120b218c4bc687d9156a1dcc53781110ef11dce16d81112e721dca3bcc5dd029e4bba3b9d3c3062513a621484e88e9b144c46f91cf0c82008c00d8021017e4bd44f4964113311d1e27e88f88e7f51a4a2047078f864a52358c65111d119e68648fd3031e4402320c1110c82255a322d65511c1190608a89cd2a62264a2a9d28b253514ae92888da8a43136c289451985ee1ed2274c5db0d51130e1b2918c8847074489043cb89fa54d21c5c9bb1d62264a1b1c2f10cb602c4a2d432190061e320a8c2bd1689045e1b3852a81830e2c7c340af933202c44ab4037a1ce431a011c023015e0f2c08b80c1006d045e0a88525139903061e580c102a227342a5853d00260c7c01085210a32045c05284230c8a55748f98321012202244af4321863e0c8473983ab1ccd03064d783630181108e00d800323e60aac15e803503cd0f2e0a889cd0a321484011801b002600843be948b23e602a4001436382a2044c4e64037806e2ada060c36302a2273428e80c1093e2aa2060c151139a14740108013014a008c00d86650f9603042908679093e394c4b7436382a227341b183cb0a3a127c4b743cb82a22734324848b093e0f2c16482eb0816201c54c88390a0252521e5c51d15250d8e0a88c84864314947358e6d0a4214648f941518c920c841e584db2e7a19240a883210796108c261836309b62a0427e8ed10a260a44572436392e20d8c4b544c387960c840a8864909d1108e1e583210c92044426d8422879705441fa89ba8643008c1e583e502a22aec261869307ca0c8418f855307222aa22a9c321063e101c28fd11f0b2a443a261c02307ca054455d83f5224e0f2e01183e513d20f2c26d83f10c92108eb9e89ae87970f2c011869709b60fc41f28649084627a476882ef134d108e16c93b487970544011869707ca0f2c211864902a20fc426184e982222a5a261c9af0c92008c1f2815107e21a5c1e584db2e7a108e5668abb0026008457180a9145a024481f43cb80461a4434b83f102a20f9432483cb08461c1c0888a971599108ea5c84db13821454470885d0d623b4414882ef0216108c07a8a852d2229aa211ca492d22290a1e5c02307ca0f2c566815107962b3c1f886492e790f2e01186910d2e0fc432494b909b65cf426d83f107ca2994564898128e90d8e26b973c864b0bbc7684315825e409a158c50b085d054601180af93c2224434b877a80673fe41b1900280470c8c18f802307e200cc4e68151056213ccb8983cf0c7601f427d80ae856300cc4e68023006e100456f41518066273439f8022815f136c28888e110ba04341698401144500ce01183f1114a00cc27580af2e0619e2019c033004500e606d80028067044c3bc8ab307f225ea011c0390066008c452801306460c7c010815105620c5405180a908464e72158c4ed19160aa492141518066008c4e6899313c2004c191831f00420ac427983d52b2a0f3206ec0dd02a246b43a6915a82a31d2c3a8916281bb45848d8874f235500e601980dd004622943d787ab0f5a00e428f89cd0ec21fbc27884f3139a1d8428a88e111d6217444e81510562289c50d82c9236e15a407a8a0b27ce2632158c51511c2217475889ba82a3283c7588a8080731dfc8f98f09007226ec4e98611132500e600d801306460c7c01083d5079a1dcc051403380462294324854b0a7a17f431f80330f82273463889d280672294011854b0a7a18fc19280330ec20ac428289cc8067008c2a5853d0c7e17f44528033139a00046454033914a008c192854b0a7a18fc2fe80dd0efe15141908013063e142c08c80c9000247cc28387b10072178c25288f102a20f2c85791711ff242348be836b005600cc8c243cb864213a48c991512006438484884c306e20f2a274c9b506ca0d8e1b1901280730324190831f06be557c8d3909322f2463485b900d007200ca06ec11101b90c962a5853d153e190206ec8a5064a192401180dd09d2034e17b80d289d3288429e854f062a27343b086fb12ea145450388e110ba154c2a5853d0c7e46bc3688c7115bd0c563bf85050a42152c29e863f06460c7c8f983d5062a3c22192c8a50f860c94452802301ba1f3c3e187c90a7a153c37d854b0c7e27343d58649022225d428a88e110ba) (ReplayFast.packedGroup 6 0x1026aa18b8b0502100c87f434595fe2c0c57789991601076e64991e5037247d417a83e52cb610249e782d903ce15e494688810626149c8f181451532076c05c85fd068a1f0c3e487bb09ee32f455e8afd16020b5c2008e38957b2af461c8d0189b6252cbd288e0957b106428a88e111ca2444bd28b89290230f21a2c2d90372079c0a282f51926478c1f28a9923ea4794b2d80b90626480c94693cf0af22af46818527081222041258d011b9e448c1a28ddb197b01ac57d4345997a0d12716c63b0fc9376e6ed865118122c0c5c580610b6e3f4a6edc51511be376c3f291fd0682300c1e391729bb72334247849b1806309c5f08c3b288e30726e7c5271b9e18ec3f284a31af63766200840315f9373e1a28a4b1af701ac5b083fd1691102617a82d9037247d40f383e5028a324c8f18a9923ca596c05c9203251a4f3c2bc8abd1a060c4c3bc86490d1e2a042044d03828a15e417a93c90ef217d42cb8a6e957b2af448e877883b70bd47c787790b4e5cea06bc0d703b6144a5a4c06b1691340634e8d0087cb0b640dc81e705ea324c9e7857923ca4a341898c9d1952192456585f50d1e0f9454080bb14de165c204c2f505b20c4c9e78d011f5206e40f381450af247d42938d0308120d161c884990689340e7d485270c761f9424d84a3068616ec5bd4d018a5210cc21a8cbd8c76128c3f24ca9a5ea01643bc4ca79faa4b0c3bc4c9d80b6017410446798cf232740c89318993b3efc64dc195218110265bd8b8516fa2e2c5bb8b830812135c1924c9385b20ae615c80350499068e0d18e7b13d5054601a82bd02a2079c347884e802b005400580a499231dd426f888a99170ed4258845699130ba4b68496792ce201a642c34907dd320e0e0977e98d315bc43d4c6783b6035a632cacf0f6d317e39a872f0a45317626d8cd298b7021cb23953698b30b2c9b14acb83722b2a62ac1b911762b2e104920107ca079a41dc2c910761d321d9cacb0765310e28387b2968b141427687b7159e1ee2552c4e101ea2a920f1c1df03c60b02586c26104ba43b2572d0a504be4262571c799096a12f43db920304d12b7e1298e811c692b7617195f525f6490c3128522959f167c92185f50aa92b363948e2a9593016c9314abd8bea168429145c1808e00a42e04abb87a239e48634ab787025e0c15282a3251e1ed43308a20956713542884901aae6240440f47dd8fba1774354401380265bd2554c01323fd2a7e00997149533004cad14a9780264cca549c0132af92a1600993b690cb004c4324a818026576a537c013263529ae00992d894cb004c9dd4a6380263bf2524c0131eed290e00994c4909f004c4274269802609a20e7c013039d220600988808abf004c2af4a2d8026530a515c0131db5289e0098ef09443004caa349818026554a4abc0132a89246e00994ac90b3004c97246dd80264b5a2c0c013254d155600992928a47004c2aa4025802600921f0c7e501b10ace15c877f0566148c4ab8f1b0eca0f84513891b0b0216ac01a81a30dba4b3c4c0885887c309ac1f049578a463b4c78d852312360ae4159826d1e2e3bdc01a85ab034616043a7825f18ee1dac4ab499989b2550a190c4d909fa0c82291c91b0b5600d40d5906b16f6288478d891b24b616ac01a82ab0efa1dfc15c906b03561b749678b0d0a4626043b5824f133208fc6338c6918b622446314999806a0ae4155876b049e1f7c11f877d0efe31546328c6718d2318c17884d92f5526064c08f1b0a4600d4155877d0efe0ae477789990d3a093c11f8c6718d2310c63189c509fa0f144798c5e94433c6c48d925b0b5600d415e82ab05660ae45108eef20d606ac51386dd161a1a5c34e89991302083c12780df047e310c4e283c5014d289e48d85ab006a06ac8358b7a944710e426f977694433c6c510803505720aac3b5824f123616ac835823f16e9288648d85ab006a06aa50dd3ad04de05da507c9351417473cb20418b8c1e3c2a0c3c18b030e3b320c5c0350322062c76349e1913a09dcb324957806a0ae4155824f047e31620c3c191030e3b5a48dcf071e361e0c3c0877d12ae274c48d876f1dde27a401a8ef71d9608fc71b8f03031e27824f4c0132df64ad24f0cc5d06de0da477d92e31dfd255e01a82ab0572093c3b4895693a71da4b1f423f806a08fc7668ecf047a3a3211fce9f047608fc74949cd8ada26d24e2c0351d9639840e88f0a9377301c5e196a317f926d634c863e934f03448bf49998f021df42bd8e2e932759cc44a4981806a0af415581e726a605424abc0350f020aac3be82b9049a58fa4a5c40306191d8620c92a080e7004c0f681e900e6252a2a2c01305f206e411091e52a760414986906f004a5bbcab6453d85ee566a28ec2b5054e093204ec013012e02721f2c0130af222021c5c013039e000a191c6b72b2d0c7e1fd84011b9d008e00996f710c90086a3a8c0a803751d45cc4013863e0c8c28e89cd13020f943b089d3138a2384472885d1222282c14889e109b6043403e899312ae004c1c584f307aa0f3c2fe83f1083e1a2c2d989b4802714744e684db138a282c14888e110ba043403e898113c2008417389a705d22664172877f0046151429e801b002606e494382e30416079c001940e932714744e684db138a282c14888e110ba043403e89e106460c7c044952d1376)))) (q (q (ReplayFast.packedGroup 6 0x297a248c98b019226ac53784a10a8e14fc4eb89cf059257142028309136e2254b0e885d1322021c713904f137a106c24885e30b66414a4d5c7d70fb61f044d58ad105920c2444991cf161a2792649c5b3125d31de348820c98d704a409282dd03ce000a586d025139d2b9620c97aa95c3136462c4ac5859213940854a7789f2206a538c2d704fa0c1a530d7a30611296e270883a949f5b0c42e8299280d262e093812b05ca09ac4c54a25850a09fc5204a17810e022450b4a09add22372502c439154927fe16f818a93f70b7c12649ef8a0a54424f5c2cb1ec21e2a494c4df0da224a24e2c349209526c691d97788307060c50449a389b257c24cbc4f32f1d262e17389a292fb1364288496589b23cd2248c491136125664499650925f0c1c417c92f0eb108fe0938037806e08fc572909c847f098c58690e2806f442458690a4800700dc00182a30315068e16a860f082638e201bc00305ea265c4c8899d05e6268c01b8187adf6262a01bc127024a055409790bc803319240fb4003800627ac00c8187022a04440d182b30a7e15443be86fd099a1534008801f01462714043863f2e0a39dc20e92ad006d068e29f85510efa1bf43bf812512fa259476782b31f3e04bc3f28a5b12b1061e4f5853f0aa2000c3be80190dfa20bc789401993d6000c155877d0a9a14fc18987df0c7e08fc00c96950346061c4ff423f8a9a14fc3be863f0aa2274c4f7877d047e289478549ef847e28124f5c0030556062e09581250499061e0c589fa8033049c09281871e0d000e094812b00320b7400141a3824e04940d1418394ee183c53840198032060cb7d8127024a27bc74189ea93df5bec008801f131627bc0c28111014527be093812503a227ba4f6c9ed1f7d0616093812520563e940c29026830704a4095831100070b040888002806f00dc5708a610dae2b1201bc183149e1b4452f40198002480c00c80369587433c4dad0eb030a3f5a4adc76304d91f8e2a6853f024e049473d89b5220500de16c80370fc60494093811112b604bc4f7cfbf218227b60c490bc8fc704444b241838da61b6c5614037824e04940d0811112b1006600092030a9a151c29f801918d618fcb8280370d360f0c20e9261024e04940d28e7b0b7627ba01bc011003e032405182d9024e0494b7d8037204e40ac816818313da27fc11d90e8806f5bec09381250fc600dc0688fcb1f7e060c7e14c6b862244e2001c0110032007c0518002988704a409582db2e565c0c160497d92fa260c369896496cb18ec171972a80db0b6c0088129024a007c036972a96c759048e2893696c3049c092950c969309dc1854b338a8e0064213926095a30bac4f24abd842e485a53aca75157a423c1b79088957b0d941b4908a94eb3ec47d783611f6529be008801f01465874910427984f20a0c5334a5b8bbe5a52514c547024e1544095826b04e20bec39e4a2594c2183c52d49998fda490a417ca25140a1b4c51447e3810e27aa3f0c7250e422884bc144b98c3a12e43dc84b50982490c15385fa89730a8c1579243097217ea3e7ca49105d1d7639a8c42881309dcb5743e587ee51ca196c6650f75076e1fd84011695073e0b1927680bb044402e930d19260bd4a9d81b905b20adc837884f062609441268139283a073c64e81250a8a1d7478a86ad2c960f5c0ed96350f861f3c3e48865065a1b9c5c084f907ca31e45838c7518ee31bc20c8a7487cb1c445c341db83b62e2a1ebc4c5099611fa0edcb770e1e1dac5c3405d99260bd4a9d81b905b2480c94691e303b601f402e83e52396482c0a3803d109e19245408a2b07ae027c8fe8dd909b6102427e8ed10a260a44635440989b61024289894b2ead102647097a518810f5e08881b9192647940ed82f523c60f9442891cb007a0f5a1f2c2f505b20c4c0ed81e504a606e4946857500ba142c1a283e519524ff21f2c1e504a615d43c8868f15021dac3f24345841e2204104405d83b60bd416c831300ba0d140f295b8868b0bd402e81db192647948f181b923962144905803d23fa04441eb405d868a076c17a8c9323c6479416c953b03720c4c1f291cb10a2051c01e884f1502017465387e10222102202ec1b907ca472c0a381db19260bd4a9d803d109e2a0416c9203068a4794189805d0fc61f94204809f01c2246c64e8391092e2b423f1c2f505b2149c18943d7a5da0054b2d405d83720f948e5814703b6324c17a953b007a213c54091e310a20d148f2805d07ae0454204c06b16c22d8c5998b652c3e5e944a3405d83720f948e581db19260bd4a9d803d109e478c4288345022a017406d94190811017617a81b9192647948f183e510a20454104965b00ba16ec600440980d62d841968d7b169210d42db917287cb076c17a81b905b24a34649953b06260794129857507ca027c0508627109e29bc44085972f5e39ec293832c87cb076c0f282530aea1b142fe834500fa0bd431e85cd01b60f9408a806a87cb04548748b62868b076c03e82f503720b649468c93240654ec18987d90fc63b9c515806b25ea213c06d80a12cbe51f45b186c50bfa43a20edcc9323ca0bd48f181b905b20c4c9e791f503ce17f40a283e51532596c05c852703b61f7cb1a87d90c661a7465e8345081230f46208c152e2e2f92204c4d9157a10244cc8c3e957b2f9c4ccc2d70641) (q (ReplayFast.packedGroup 6 0x14623f3c7c70ee51d8e20c88288dd716643b185e28007000c37547e380062ada081c00302051c1e00187068f9f000c568476980062c3237fc0031665176e0018b448b03000c3e745558006317a2a8c003159d15360018adc8a8f000c537454580061512039c00300e50276001809c8047000c01140138006004a29fc003153d148e0018a9284f3000c542426b80062192134c00314c5093e0018a48847f000c521418b800609a20c3c003145906160018a2a8307000c513412b80062882094c0031301049e0018956824b000c48d411b8006242a051c0030b0101b60018554804b000c291401f80060092008c1e30299000e7468187024e04ac0928e7b00060044151806d0512007c136876313ad007e0928187024e39ec2a6801100da007c1708e8d05be27340518fc7000609f41448a730bb6060a051c06d003e3a340938187024a39ec0c085470a7e57e42f4406d96c2061a00fc0110546000c1808127030e049473d8e8d02560a24141827912b6297a008c125025609340018187002239945b04011824a04a409381871cf63a34008869903d21a4c34f8677000615342a3853f023615443b184a10ed2176c3e8899d05061f8c87f91072182441487191090ac204bc2c785ef0d5e25445088a1f11da101c482935a80233a340018127030e049473d81810a8e14fc09585e516c21d8c3b4828304fa093c1388a408007000c088801f024e061c0928e7b1d1a291c0088769030e049c0928b61158608ec4f6401f8316049c0c381251cf606042a3853f0252154415182a90556271400f82e100da17a45458b610502299c24c88c315062b0a036c127030e049473d876f1d19007e15182ab138a049c0c381251cf63a340958a47047e00460c38a8b050e2d82001c011003e000c03689691d220b6c03e80a52e562d942fe92f9130501b67468003024e061c0928e7b0302151c29f80a300da1dbc2f240a3800627fc1358a8d0006028c7468127030e049473d81290aa2291c4e9818503d20a8c37f8a8b1d260a1c4da90d88dff049c0c381251cf63a34095823f8ec609b474e41858dfe2a32051c26b1d1a049c0c381251cf606042a3853f02523a440f381eb05461a643f385e51cc21d8c11f8a668007061c008801f000628340518969010e0612541ca8b151a1b445414e9d84f22d8274dc4f32ca53a3674681869d330fecb1e49b5830e049c4da4e9789b213ec1fd852a9d272a2c3698a469d2304a4092935f00053a3609281271d053a261748e8589b639f616484fb253d39de27d881a9ce7183c7364e718612226c4648aac9cdb100426c91d49cd70a0c7314e67812253947584a2faa4628bc8d0837120191f9e3f384a10fd53996141828914bd3986093812b2c09395627d8e5095cb0bc426c8ae49ca713644a54e5188325e9a727c4d924a23a8a726c2df273d392ea2091c515b5391e09e8ee09bff201c6ff4e4389e61e7271fc6a90bea1aaa71dc5b700c20dea71bc1451531013e072804f0fe138ce11394f892670d94499437d86fa0d62718c723045209ba22cc4e101ea11624c3c0ad130d23de2b7856d0f2907860f081dd04cd230647b933d1181040e081891b261938be02083d0868f0d1c8634c5585f21e043bf88bb0f0606e410486dd155e18b490e4ab785f206e4104816f0efa0b8c55b891b020644ba55bc2e30efa0be40dc930d24f6315241dc0f510751f861428a308dd71ef43f086eb156d108e21190329bb70654a054ad588062b520f1c03503c50c7e1fa831e916713f44594ab981ea2ae2563c7c9158d16561b6859489731efc25c4dcf8d1a59a26bdc2db2cd50cb617e832c8b530b842d44d0389e65df215ec2af05792b363e38acc9953189c7b84ca7806a3b2a0abc11f02ad32761768f9298d70b3c8f04c6585fa58e2225c2b70895310e156973a94cb15b49bb484d8ada213215ec2bd14c92d1628392891906317a599c50718be1eda586c50715a30b7417b8706952308a436147078f8631943834a898f7a0e02543c7bf2b6529fe17b87c9042128c6518851094fb089c97f4a6f8f822d12528c2e30c765192514c09f2b9d283e50791f8944b1df4a574a1785fa0b024f2c0db03cd259e2818966939f1394bb149c59886000a122c277042e09124dec4db0e7b0b24ba1444185c62942135c26b01921df439e844118860462220c0c908820c3c5378c6a936f0b24bd04761858a1d8239ec0c90022007c051873c9357100ca48499189fa20a24c5c4e101ea0a1441d473d98d6110228dc85d11c239ba248c2cf100d09e613c8a4704fa2902220d25504d7045413589ab019229bc2208a8909221494202904e8923021c0448a0d2c3a29fa220c115291626ac0648a6f1322262c50b826b094214fc2a88a8b148e11043808a8301ea1b5c811444189220aa413589ab019229bc4c8898b14fe522c2508a8b142e13b43be854d0a8e154400f83a3136e2ccc213851b2f7229f4268931308822a4439e8a870e1a27124dbc3f92065124613589ab019229bc4c8898b14fe522c5068eb1107e22d42728a1709da3dcc921426b819226ac5378491291609ac8238a172b660b844c5c4a109da14fc2a8862f08420f44ac8879484d712841358991131509ae4d58127025626dc151826a936f264425084ed0a7e15443cc8701090228a24c8c2e10315262e5128a7304ee) (ReplayFast.packedGroup 6 0x2d16044808719a92a365468c2496671064ae54b0d8f0249ea484c40523f5234e1758c2c809f24244694005800a013a480c00512010586002816095cb001494846cb800a1b2a56ec0052b59055e00281568013001400447ff800a1ffa3f8c0050fe1234e00288d291af001446b48ef800a23ba29ac0050a69235600288d491db001447647fb800a1fea3fbc0050fed2b461748bb2959f0b6c18e4ac389be1b6cb244ab7a37a207a553c32708a92a8e93a97271a392a8647088eb29ea595a45ed2a9117a590254fc2d51ce5138e271839307d92a7620c840f1bd127e63ef89f8952b100c1b14a9385ce2f72548d07f11c12a366158bb3184e2b946164a8b97662b545cd4a85984e106426c8a73173613dc16a860f252a19248ea4a83976602f46134a73973639446134a6f98521c3c5ee49e791ba477c714495b830e256a4efc2e30a8d2766209960e93a30b7cbaa49c39e32103447e49bf85d6471c75c49b983724a1c42b8649015a0f920f8d61d03e247f24d6c2eb058e57ca4d2d44f24762aca4cfd6a711c12616174881a92ab136c950492187ea196cb9e483785ae5d0a3e7c4010ca25cf238ec2e9253d14ce46e893f1192139c8dc452f85ba14b63ec966a8a3331b47374457af4659421d7c7d902310c763ef93b4863716cc1fe91b486331efc558431780fa5d8a108c83911be24d440f83af0a25001e09c94d4800b261426d831d063600144e182111516277a002c007135a0b2453789e7130a136c2998005063a14bc18c831b09f228d49d987cf11be2384475829d119a217444e847508e646dc3828261134a4ee417d93e7106e267c490967b0e3908462438007135a29bc4f3898509b60c5c18e89bf08ae267c17082110f7a276428c851511c223ac462889d08aa2b6c36294a91349146653789e704221efc53989d0842326fc22b899f05c22614108840b89f62aca108c007135a29bc4f392ab134a115c4cf898509b60c5c18e88e111d6231444e845515b61b144ec8251055a0842003c985150a2a344ef80070a0e1c1c4dc852d0a2a0444470840b12a9001e28c8a85151a277c3e1898509b60c7418d89c309f24ecc54180068a332a1454689df0f860c0453f90ef138626fc28c845713a218744cf4a8d930a136c18e831b15171dd427d93b2950b29bc4f3440b9162102a419c2e32c3a0cf4b72857b0f2d001e4c284db000e0c64419975b1ecd2a0e27883170f86284c2338f5294df261426d831d06361ddc27e93b291a3171c095458d89e2028c3ca4519930a10044d68a6f130a136c2c6850f0e0a237c28c924711a129ce20089848b1b261426d831d063216342394a6f89f62612533c3fb0a1d297e3b885d315220092520c72929d212fc5199317262a198432e812b2c4a0092519c22926d118763be940310aa0b8437684b7096a18a430e8ae303160ab436187b30cc204aa516c18b0f6d115e4c2947501ea20f44638456943f13c43cc8795054a18d4311824f0b024ba41354a1385ba1f0c3cc49eb888e4dea4e5c21704f65b0a4d9c65d0971262639c832c930b001c4e545518f5615424bfc6d313d5115e18b831d09aa115a3aec6610eb9234632488d092db4104a6c48d186320c6c20083e88f9f0c7418d85110f9e237c14b88be914b13644d888da90670c5c18e831b1ea64eca3e7c31d063628c414e93b28c2f13c43e745318cca4a1a296c00707ea272a003c115000e26b2275c3b5114a115a205c3170636022427283b4877b0e740124263ac16178a080c6890d1619242fe93130f35001e24f89b3000e0ffc52f4007893e0acc20589b912fe108433b84eb12da1d2418b8007000a14b429883190a4e46347bc91791d1e496c8d390b721ee098c4d28e2b13ce0bac4688a41020212049ff8833137e0ef44838a1f0c2e468a4bfc96d0e9227442d983fd0a4a149c18b8319231a45e49a791a092f31bdc8fe49738d4e1b7c0c2496d894227624b0c03f0ce525763e5835528c229ba232c33f067a002c9e9440b94ce119424f8aa708162622232c46512e6522c3c285050a4e543c089896d08162584644895c92db1394516849f12da284c8e18a3292e71254250849f022625cc4bc840b130925e6550840b12fd1196516849f153a25e4205c40b08c929be3308772930b2a8c50f8a9492e725fc4b98a1f1309299e250848b1483276452089c294c70cfc19e800b2e91284e24f8a9d1546522c5094a2d945a297e089895494930bf42a3494585960fdc32a8944948f47e414296e894871b145524a4185d62342516c41108c928ae36b8aa491a30c7418c85010e1a2344a434465862e0c6cad884e508c92626089898892f3044c4bc4a27a7e60ed2510c60d2b01287e18b831d0da2137c965884684eb0b6496e421385fa0a9415382750f56084a508c13d0baa06aa506c4fb146127fe8ad9013031243e24adc1b9054a089c0f49201007a007a254c4a922fa0d948c944a986e20dac8b8436392b612a41b149ed8e8e275e91e849093a706e40c295ab2751273617c9508938b0b5c71c49b5a10a357c70186db1c3926762ad8dda93070f0cb72498185e63964a898163056a1c14821820a92d313f4611495b85e2100c4abc65b1da12546319923492370ba4950474789ae1d1a485c2c72e85241631886a68e0f0bdc16e84f30e0d230e10b922690cb0bf491245198f92))) (q (ReplayFast.packedGroup 6 0xfd45aa4a178efe06e450b4e698d3e3ea2732c5370a7614e411692b08e3f45d487a8fed0e3e45022a4d04d2016032c83d44a98a9212a499145498a8615249914e619502213a524ca49183d02de20c80b69ca30a146094e3997622eec4238bb89c5704e48e54e2989f62692707ce0f1a82371c36d8dae9c1f4c2c6a186d11a750ece1ca83b29bd72bdc7518aec92af0fd44ab46278c72189c0124d2d9a5a007a5aec4d909aa2d7202fc73b0e66017a62fcc5f13fd378637691fc9afb51bcb6c844708fd356e3b582508ddf1bbc5544cfb85d60bc467d44a9845a55e2019c4a90065352e806907d0196413a696c859270920860a988209a4f496ca0c92248d87111c3614d178272546a67bc4191a9d31b63189200941b0b9c5064b4589aa135c6054b33952a349a568ca9519ed2a7654a8d16951b526ca7f853c9517136427d8a4f8caa1434bc991fa94931b6c3688bce8e4f199439348d989f60fd494d455387ea154cb2040378fb6138c1c082dd276a59ac3ed84e32c3a293c46c8a5d14921d041c0863105ba0c4c15781ed002a05dc01b8bdc94bb138c0698380949f2924271838111b2297427887db0c62587416e8af9276a492c15782f703d204e4545840f149d2a2e6be8d4b1bd6272c6f04a4f953a1452524c7db09c6236455a83810c62587428582dd2bca0c4c157969f2751236657c850b0fb6138cb0e8a491f391f6e27183810fb6309446c84e307022be43ec87c3184e5d7c20c8a8c91b3138c1c087db15f22364612805d03721f543ec87c30fb60b745278a8b0c7647f4ad7928710ae58349bc96c100e52a2e26d975f1492144c470885d15162f244f68c0c951737b42488d5a949f5d7c26d8a8b11be473c52748d98702138c3ec87c30fb62be461284db11b12a7646f88e1239e21742488d2d1ab51c0e28e87029527093c4004a4f985a5d846144a4996662a7470748d382c6565a1c0c119092a138c1c088d30942522c3eb95b305c20b0c57c8bef18522e6c5e48a2d1831234e5248af917de234cae28c0c94932be427181190702522c5a280a713de4f6473443818702309a516c285149e389a1c0cbef07020b248e48c2c87032fbc57c8ad10232138c28287c1070228b452495030cd2101447886490cce2a4c32fc58d0cbe2262524caf917de2b4427181190f8258741c08a2d14920b847148a9386162f241428c28945b31b457c43818f82587428294d11c822b341648a931c560c0c714838129720a8c3118a2c9c572f2413b8bdc9c53225442e8b9b1c4e3062636c0c327b241b2568cc2717de2be45688e29242a37b2568cc0d09c604643e0850517de2be42088ad11492540c17186492b6220fc4888c6d173538a646995c49c2b0b8c1c04ad195f22fbc56895c493a71f441718631156a4bec36f89d28973199425c950f096a200439287211c2204acb124d59a5f6062a696cd59288234b2708c18b2f112b96163929e83a7218416282e9035e074cb394a8390ba23844a548d9950630b2385c85d06551b261ae8ae4887703bc3ff85350d9210ec38588d88a9b1ef497d854d2bea09ac39297889bd34c740044ddb8e4209aa6ebc655260d362e31b8625004935c627e89be8c1316c4304868a9aaf13ec05883e58caa0f924f0c8eb058a278268ece750cca0bf42ee87c51e7e1ed439081869a3736e46db8d709a0338547098d8a99c305944294cc19982338235fd66d103d099e13386bf2c6d29ce2b08a7299bf53d43a64c6d8c221a1a5c0c15503f92a8e167810c89c730ac0f7c4e3022a07ba4e8c53b271d269e00a92e6902b487cb2e41ef89c62be44d381ef102a2fbc16584e711a6470462c83090bfa225442e91d1173630a4b9691f900fa4f3c5e448158942138a0f7caf913de12846138bef1e022e6c0dc8c29148e07bc5498bc904420b7c72e8e59112a26345c041ef9852291c27382cb1e6a316418486c50da217f444a889910ba474442d881f00fa2f2460c849905be49745ff8c6d03de5b7c5c085b3025a20524d3c4e313a22fbc4d38aa31126473c61696411765269e57c8ad101864f644d38bb32b8e30324d3c7cb08420b2c184907d134e3eb21dac329076927462718af917de128466f8d1b05d2139c8e089d099bf128457c8f0113a30b2c5688309185222548e891dd0da62174273972d00fa2f245cd91d12b0217f44e8493784fe24da271c1190602138a5b0d4f5061529ce027935a89c7138c08c8c2514e62be466f840315f213645b0851311c221747868b9a99bf29cc57c840305b62d8426c8a910a252d8627b975f150b1f34a874a7395f229cc5428e0f2cce38440358d5705b641fc8fc96a3121e24fc7008841103e01f491a85fd0932375c20b95c2950b2a1457c8c271e022e6a542cd0115f129ce6128af916c22a14baf8a728ff71fec46b4a858f922a125b0c4d905b635ec3e4975f20fe2384545c5130832309a3a3cb610e8d138e2718bef184a2be45458bb305b658d457c8a951859335642e93e09983337c3878cc096cb128c5ff4a8d90522e6a271cb6517de2a346128c2715f2100c9ec8ab700fa0b5c26c8bb3185213ec4a586551cda269446f85fd1832491c2714c6da3ba47e436294a917912a3657c8a8d15f21f2406c80c308064f64ad2907c98bf06547e44b6589ce309457c8c0d16c2252a537ca6f18592d86470885d2bf5) (q (ReplayFast.packedGroup 6 0xd8e9ee81ed056a121ca0083631dde35f21b1c51511c247441b187029a67136cbb58e090a26238466a8b888d8349fc013848f0d821f343ec8d330806280650090fe9a675dac20184db170e144c47091d1090e2e24a258b7e94033bec6b4911f0b3a17a42b990c7031e3f42360c027091e17ac20190ff223e35a4360840324fe43fc013848f0bd6447c6b487c314011b0626d86c0940334cc5c38cb30ea22802704d76b09b62e1c28988e123a22dd4a7e8b889ad306547e84d33970e16cc5bd40278186009a67cc73b04e10f363f2863b2d1e10d41e64ca9953a1f948fe863b2d1e11ec39d8ed701450d8e75d836329fa2cce54a8c40909710bc745470397762e9ca7e8bb8804f121c0134235801604ec78a81ab0b3a06820f0d60b1d39009e38181e1004e49fc187848f0a1608d420e8a9d0fca031431d968f195211ec399873b004a17644254a9d8a0e57bc39c847b02765a3cbd7934a846b1c0c0f0802724fe0c3c28584350c661a7c34b8a112d1e06a4654847b02d608d2441c51511c2217440f8aa31d4a2a5467c4703891a009c1f8927f091e1c0c3e687d90d3e3bb428a88e110ba2a7428a88e123a2217446f91cf06c653f4a3a8e088e07009c28584348a2f207c5518bd085630ad40de826f046b1ccc01241e1891a0ac4013d27f061e123c16d850b004e123474582b3014208d438183cd142218cc1a1847b0e661cec01281bd1952145c0f48f0b097a078223dc27108f609ba1e6c7e523fa13cc31d8673079a145c26384c115a211fc399873b004a4fc4425c13d03551c0e28395ef1d663c2c23dc22702d234b211ad27f091e009c745807d046a1f343ec863309b634ca11ac02724fe123c74580a100fa123416d807508f61f0c8fe84f30c7619cc1e684c7098211fc11a85fb82721c0a23dc4030a2a238c40288e110ba123c93f8075061e142c3f284db0a0e0a2c2d5960b1d3a178c84f8539109a431c337853d0e0a35a43a987590476207c5e8428b8a0e0c3c16d81ab03523bb409e817f097605b41eb8ee880eb49347894027a4fe0c3c24782db0a16123426d8e8b00fa2ccc01387cd0fb201d414585ab0d323cc44a588e111c621744028f09153a11e438297730ea62ec43688bba88f309c4137819f28a90a2e93f87d91d1601f4a0684db1dda100c4a5851f11c2029684d885d1a9101d624682b308f611e423e8f0304de5a6409d82b50d3207a2013d27f1d162ccc12c807d09b612341878181091e0b6c18081c70a16292c28a88e111c621744028f1900ea16ac05287e50bf61c14399873b0dd6362c2ab813d25de431c01392b71096220c4268d690ea61d6411d828a8bf709c4137859d213e0ad41148d8b03d1029628395ef2c164d749c9407590ba3a2c03e940d061e0b6cb4c81ab03523bb428f92eb014a04f40f281dd02d601d458680250bf6426c6a487c301893c66246848f15a135a65518bce966701f424682b324fe136c247850b003a1f343ec8b330d3234ce798894b11c221747848aa31a652cce00a81a91666150c92c401d802a0acc1878f150a862b4459985990b2e16741eb853d13920684a5587e5014a0774512801d04592cce18782db2d3206ac77692eb014a077400e965c95a3496c7894a9d9ad22a7456896a3166518f60f685f50c793c5e8fe87e49e2b496474e4f139d3a3c3e2cd81a89d3b06a474e81a09e1706a40d08573272534ce5e79543103e34ca784c81f021a0b3c6b54f07983e236c6104f0389ea029497593709d2348d474881e89dd33ba423f4eff81622ef277ec539029d3beeb9090fe98bf1e043138aae93ff27fc62f8fe9031a43ca77bc24b05813bd6a00851e9de701640d44c818a3e3202778c1b905b6521491a4eeb9dd62eda777c4b509820f52647c4cb099132066408c8f0e8e32322e6c2f503720b6c91a85f50b9a18f2768c1eb03ce189c15a86c280330bc400c8ed08d832e2c5b980af170917d60f6857903cd02fe5868626801b06e405f92e7001a079c0f694830af218f42fa95088993132436082c09dd72a5461d4ee9888e1b04abc80249a2310642078d10945f2cfc5988b3b13962c924d0c4db1341130e517900d22f2178c2cd84c29dcf0b5c7144ee5a37e253219bc33700853b8e283950e9dbf1aa435385c7030d3b7616f91ea9db7141c3128637150215549444ed9896e3c8276bc0c519513b4e0de95e289771eac25d4ecfadbe5d8a766c2eb05ce2f9a765c4ad156538267048e0d28823622763c4f30a7d3b163688f34897732a42aa43eb89f60e541fa83ea8213100459540ab89b613ec4038089072a042414b84bb01553b0e13585da9d83141c3de94e89d7f0fec5794ebd88ce54a24c4c50713110d8e5e98363174d3aee61f836317713ade5f6947517813ad69738eaf814234b2756c33b01420f42755cdb328ea3512754c42f067e40248c4836522e93a966b594751c1935a66b494751c153a863e8961c9d3f50040f54da1a9ea238269bcda128ea34da74ec5730bc53a4e893906d019e3f6a748c03d25d93a3631897829a93374c2488d4896b736cc6a296a31b952d462078bfa969751d45924b47968e2c9cb518b4e963b2d7c5ad80af16392c6e58d8b51015e2d2a489d1a522b243dc8d3909312264032739c2c528ea09dcacf4abd84ee2af2736caed15ee5a8c5804d2d9a5a026400f4b558802) (ReplayFast.packedGroup 6 0x13ec00e8aeb0a22237c8e78afd1d722c0a00ed27f003a003453f816d15ce12342f58fa882ff064c869417ba8fe33520b6c2db0a0e2a34af787390b4605ec11a866f0a96002c77e413d8ca627d209dc413015d0076246801d001a142c0ed93c4803b030c246801d24fe142c09e816d05b60bcc0b5817f02761cb465483cc827711ec050813b03564fc4768417f85e62a720b6c13d003a142c0b6817f0ede16749f88f1682ff05b409e801d001a142c0d58eed02fe32940f081db086a4bdc59a8b1f16d22d9c595865b04f645520f0c7e523fa19b4243940482ff49342858435001a076c57984851de905b693f830f027a493400e800d14fe141c3e1817f051605b42f1884d090e39b209ed27f061e142c00e81a1035204f409c81e1086e150c2e781e50fc910de0d4876f1d39078628381a914fe078200ec48d003908d6150866e803b007411a816b24fe0034285843714962bcc92d84470a7a11e424785e288f349fc16d801d05e600342b684db08f22bac38297731605111e22381aa8a7b0b6c1798a7f0e72178c2b6847888ff51d45764235803a06840d4813d091a1bac1384075a4d6397c0f4401d891a00345aa850b086601d4579924d24fe142c23f82350a7a299409e801d03d514f61a094b10a3d11fe926800d24fe29fc3ea876f2dfe06ac58d8447a4d6147a03ad27f0352068409e86eb24d604e409d800d16aa142c219846b088e01d474e8f0b0a7a136c58d8487163a54f47548a7508a61c7c8bb44478ede06a200cc59d1b15003693f800d1af6030c22385cd0c6611fc006848f24fe0b6c9da85f920da3a4c1f884db2c6a00622fcc1792936167435145cd818600342858e93091a10d223fc48d08fd12ee319885e88ff49fc16d800d088e587418982af05ee11fc319881d1c5601f4201848709b6220a23fc0c30a1610d47494447801a123422340199dfe13f400c851311be473c38144478a16100c217912687af02c45dc434789f651ca150c1bd282107761798b0c819741947e980cb2069009eaa18c74802f490c3cb84f12a79003693f802703720bd400681dd12a24d1c006927f004e07744a882db037218cc0f4807d0fb21f34285848f002e017410386970d264b9c02d81a900820a847d484db2ed6100c289851f11c2426c646422d83724bc4116822b09960b020eec50b24fe123c013800d002e06e416d81dd0ef2016497392350bea329425d853c83bb142c93f848f004e003402e81b905b60d1c3f28ca523fa07a42be921f03b90d1e013850b24fe123c0068017040e017417a81b905b6141c3d5822b099609c4264422b88fe1234693401780ba0bd40dc82db25ea1acc2d18c5f02a2254431980a1013207a4052814f0a76005c113c16f12b60e2c1604017acb6247400b822d25e20f5c16040a5837217b40b280a50309054697a805d02a21f9490e921f03cb47f40eec4870e01054635992f505ea0b6c0a8816f1d6608a41138eaf1595054616d82f525ea1acc0a885a303ba189c223891d09a105460dc95c902a1077697a86b30b46317c02e82f503720b6c91a81e901420544b2d891d029e005c26884cb1cc905460dc85ed02ca09ac052c22b1a59003693f802700ba0bd40dc848f05b6142c3fa8151161a33e40528cb71b16061c3f287392d820032052c02702a249fc67c81b905b6017424792f50d66215c0b780a50f9a1f6434b86930d1e07a4020848d080649845008c80814b0544013927f0d6605bc97a82db0fea06e417a8b0d1596215c67c848f0a16029433587e5243a18940f4803d157d0296201850b0866009c93f92f505b61fd40dc82f502a22c34565807d0c92215c02e848f0f86145447088e510ba24442e685fd03ca4e9c1a38c6f03ba1a0424685b301491736201815124fe1f0c28a88e1004e1fd416d805d0372215c285843325ea0bd45868acb00fa1acc0b78cf9091a06e40f480411e0a498430244d18a0e1eac23f4151a4fe0b6c01387f500ba06e417a84c90bf232dc2e687d90d1e1a6434e877900b2269cb5c927d24ca05447788c49091a136c0dc850b0806397c930851f1a66134427b851311c2217483f8d488b9b49fc01385f9196e17343fa805d05ea06e424782db0a161f9451289a70866100cb5c927d03ce35f61168543243e1de402c8e95091a06e472f92610a3e145446f91cf1153300c4548c088bf349fc013805d05ea06e416d92f50d66168c2fc87d90d2e1a4c347923503d201f400a803d2cb6284420184db09f6144c470848d24c20d04302c51f014917e6013927f25ea17343fa805d05ea06e424782db0a161f94512921f045a159456545cda4fe009c3fa805d03720b6c3e687c3142e173465b89a724fa17d4a16822c8b9b49fc3e180270fea0b6c3e6805d03720bd4264850b25ea17342fc86051a67121c27a4cf982e233e2454c8a9291132de0dc82db1d2132ce1038270994b18cc71647f580021fd464cc5fd2b25256e114817112b5325e36b8c2098df32c465b95eb193118163bf86048d833294aa18c6e8a2f12d499c43638a0e57ba013c48d004d02de20784191bf202dc3688de483bb32ccafd8c96804f0acc013848f24fe0b6c285830f0d820fc421784350c661f343ec869f1a6639a433c86ad06c601f40ee851511be238447291cf10ba209428b827513561c0e75d8ba9289a2ef228bc4db0a2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1394b964c6da4164ea2634c2e30c6e391a564cac90b42496c10645ad8da60a1c88341df83be14721a9c5ad0b660d4a62fc6d3050a58b262dc27d2ec531262e9802496cf0b9c21f4b5789b25a2a549c7bf136610dc47bc53711ed03a6398824f025603a247bc6610b010d361a6834f0ff5223e20c8af48ff35904682455f8eee0bc4bb9888f0e261c5c3fc44a999b254b45ab427593662ac455a92fb0e3e12d45b3425593661994a878a93096a18a447b86a28307177435486ab1c7e18a40c187710dbe157c0d4400f959e2ad436f868f2bca2ac425e84b505c618c43be82552c621aacaf095a904ea165c157800f09512d1e27885fd0f222d1ca4e4b678dbe1ecc5aec66100492d563e286651a3a558cad04b47864e11a20a1c14304d5164e16f877f0f7a1bb442a92fb0c4a164a59ac77f05fa54ec0dc82df149a526405c8103024a27cc54b4a71837e29c246acba503922ef23fcc7f911a90a7e3be854484830b140978f83053e0902590c1710ef111b638c886887d31ddc1ca8651240e0fa4236888a963f36dc3868d74963b395c5d4960917c52c6e35486a50c621fa2571cd092c823722570ce5717c50afe386977284d309a415f85449597104c28a4abf85d6305a557d2ab13121fba23dc47b0ad12a7e1738bd8953b1f5423046458c8a145253ac61114e92a36b9f91b894f30b2cbd94a75858e5b4414d89208af715dc2bd979e94e30be496e4a6581222ba2479c8f317c9203e3f8880e949702e4520c0bb003d28ce0b1967c944b0bf428395030cce1bfc3db872f0cd21df40dc82e30f3a362c72395388f3b0b8c17e81b92a76289425e8001261a17f404d91cb0f3a213c0a386e504d5289617e81b91db64f3c8e5809b028e3982500c6b30fc6026c04a80bb1c66007a4fec0ad068d274e3f180db0d65084616b84d7042121b6464886c92db195454f495b85da0554b6447a189fa51a43d049219d620244b2348fd91fa1642482c2d51349235e93488d691b3100460848d38f9a4aaa39fc4fb247a1cfa441c62d23cd217eb948b8c885f10bc827484d880e10346ee48379d622e92418c4fb0e7d20b63288bbc902b135c49047f5882e38ea008c57900211cfe26b8a7882c3014c0b0434787ea0d1a0edc40303b51ce62018b548e3f1ef46ac470385f2234a375c2df29691ace1718c6c8d1f57944e944b98f7a12e20f7c78503dd00de00680368c3b1ef430e466d8e4628ca302c7bf148117e60dc88568b9f1d7c63441cf85f2073a2c9c7bd15c505862c981608b9b0b9c538456585a6316a2a2c2df0a8914f66ea84131bf514ee17186310f39145e6e884131bed13461748bae89970ba45dc44c985d20bac5de44c585d22eda23dd1c5288111e626c8478888f1efc4d9844688f30b2c518444785c210dc09384b70f2e18a4095855526f510fe26d82c9146110de17081270f310f3620083f51b4d0a86306968a84ab1f4448242358c1a2b82004c82d001108b6bc58308844f09542fe8ef883cb0b9c73141c985d259420e1c95f11d503a617086f50f2d023e8ee808f01d203dc3638831087d054621489fc829f0b2c4b640a5908e48ec46c40a1824a47d204cd4692c8101ce27e873e80b7136441b401d8742070a006d27f05b6007417a831324fe007417a81b9001a0b6c02d815112a218cc04c8aaf03d24d1c349807301421acc9738ef31f522b9a050c1b9044d01ce4a881b905ea4d1c349869701420b6c31981e9155e01743ef807324fa081c0d4814f008214ec28b822c80e71a4c34b895101420b6c0dc863303d22abc02e87d905ea1acc052804100e624741608391090e07245a34151a4fe007402d800d0fb201743e684872dfe5d5c11a851080e75adcb2d405ba4fe00740dc82db0a16017402d81e5091e054493e82a10fca3294ad785ed2a2601cc779848d0dd50a8628395ef0e7232ca0f2c01d24fe016c67c805d05ea06e416d850b03ca0a84586848f0fca362c91a8cb703d24d1c42b803d25a508ae23f8af680b7007493f850b00b608ac247805d05ea06e416d87e5194a05443be923524fa4d1c1e6921f098a08b21e6c2f503720b6c91a8aaf102a4d1a115c05b24fe007402e82f50372003416d850b08662d5424787e5045632dcb5c927d134e4c340f38d7d144908ae17a82db25ea1acc90e921f11022b2cac983cc80b749fc53f801d05ea06e428581e502a208ac265930d245a4d1c02d84d0845749fc93e8507003a017417a81b905b6132450b94130455079693f801d00ba1f0c00684fb14fe2d5426d851311c247440f243cd85ea06e416d9235155e1594b2e42a180023264986423591c2474411a401d890e007213ac6ab0d4e171c66882a10ce905ee47091d102f5079657f8aed29fa2c0202fce691df5007613a801d00be49fc16d83130c625874172800d03ca136c2858b032e8a1924246954884eb49fc16d805f001a0794bab93b509b6123c14583cc80bf49fc00e87d90fbe079400682db04ea017c34c9757079a2d7428888df11c2473c66a964116410f365b68b6f16be051616b89a480bf003493f801d0fb21f7c13a8eed15ce112418781e516ba19e483586ad028e051402f973685172bfcaa18aee84eb49fc006801d0fb239b202fc2db044209d4abc885900be4f9a11acdeb1601079693f801d03c30b6cb1a416d85ae5eca00ec00d09b6) (q (ReplayFast.packedGroup 6 0x12ae42e8bb5179630c408394750caa306c255852387e2107c8da85b3180112ae03e84ab0bfa07441e88abb06660ff460044ab8d0e0ff4234c4991801074e1e883d306760e7c00f410790ba5db408384ab03a5110e22186230c6a3b0c2aa86e513d5110e27997471e8a3b1c37a86690bb50f267e588650056421a15bc2052215028e68184f30efa199c334855104d6148c051844325d21eb47218469056e0f22671d3d50dea2512558ce59054a2ac2407c301101d2ac60b19513035206842b9894589e61544641824e916f1264197427985fa1ef472088b704f20a944a2826b190600924a2c7bd0dbe4a3a45bc5410cd23842432c0c9030207fc7e5480f90ca203c6af48798c4618d412748738c6a3b1a3aed2711869172e16486310b962f2c7988bb5186230d4b658b830512476cb2045cb81d22f2a269ceed037a172a22dc629005218c43ae87d11c2a054413a8ab1156a134c362848f186a306c6008c250eee03d419483950872341422d475d8c5200a43ae8945156213c40f188731869078e55884f1045e2ad4a0282e30c622f7c6188c1b03c61ba443c807d116e07ac0f68ab90afa0abc37f8c24996f36542048e06928b1d740148c31045e34bc4a282c517be2ed40fa88931ab121ce618822f1a5e0b145ef8bb5183607d443981e2928b1efc61a475d845e00a431486310eba2ac455a84f1280a306c6188285128a32dc61a4945a5564c5c612824f128a15f4a284ce1950232ba3aec0290f7e1d7265bc2c5146f2d8c5da475d986a30c4142875d090e139441d8c1a8ebb30c4bc08c248c5300a43ae81e5146e1f445e586ed10aa576431482ad056a089409581852c32082a659c2ad15270ad41128344946f2e743ae802903ca2a4c51b827717bd28de25c94f1146e39ac5c14a3790a6059c11794d51cf2177467084a32eca28dc60041e5973a2a4c0f24add858e30c4b678c2483cb1e740f28bde80db26cc400950f096a01b2549c0290eba095456e849b2bd213945498d631aa632fc3bb809118de20e41ca8d052d492a4e24d84e504aa2a4c6748cdb0eee51d441c83951a0a55ba549cc8f15260a0c5c14c8f8bba555256ec0290eba2b745ce82552d96398c618828917963c8c5c14add973a30c41428a9384aa5b2c731475d80521d745498d2319760bacb68475d976a2e7456e92c50eb92d1e3df88f1088e0b844d992430f2e12d409387b30b321a8421484a48ebb06bc16389b30f7e1d74170861d1cc6399c646946d0bfa04b43cb81ab0b97172c093475d858e398c646812d0eb92b764d987bf2556181407488f7161a2d1c56e8d191a4233d46938d14968f32fc6728cdd1a66336a56ec0e90c0a2b72586c9b30f7e163405186291a9204aa56ec2e9179632dc61844478f7e111a3aed5d129aa34ba223c75d088d2a4e6448b9c81d326cc3df8a93262e1cdc07440298052303a365c5b529020f74341421995ba14d4365821904851aee37586ba910b221429a4a9b85d64112014cbf1005248546174a81859232ca512c4490d75213e16489be8a9b1ef42a6453f85c606e40f4920105fa1dfca9d8147109e19a43338a81097a14fa4e4c2cf2d09043e167810f0dae51e24c3cdb5128b043ca468ab88c971ef4325471f82c6583438f85f891732e0c13e8bde910326d4a8541438e525b0496881632c1a068438189cd0172050c00f4865acde0a14655479da78230c238fc0bb0172272400f46e983c648cc08746bb83722a6a0f1c0f503c519b617d93e6876f22e41db424586ea01340ffc7f71f41078e36b824480532fc401481e3185e13946198c350c1a0a844a292f9126a24fc4a08bb500fa491c420889d03724c3462c92d51c9a2f2ca3a8c1b090e309427f89b912062e0a0f1c6e919c64b8470c402997e230d4617866d059200a43de8e151836164c5e5947510ba22542a6859317962ed444082e90d762f7a014c3f7072a0b8c16484e50efa30c40148bb505fa06e401c8b0d25aa2f7c18389cf1126225403e924710fa2174458920103ce4c340f1821503fe30943ce8c8f179651d45128b47183507fe0dc82fd09fe1c44b71815310ca261c104402987ee271c164865505d20c2444988951132219c42e891118de2b1434391fb00fa17f45c195df03da2f2c0d6828501da07fc05a80288a9b0bf42a684b52a061edc333871e8b27164c15695d891031ef497d82e329d21ca498a84b52482490c4408270961b06e4697946d2a762a6e68b80a0807306e417e82e30fc6036c05d8039240217d45868d8b04d605c443246e995362e72336cc2f14ea2e72325d4e90e524c5425f84b50cd2199c33680250dd25af43ca46018ffe086c29a45f389ce52821cbc2c904ee435c60d41b5872e192c30081b50be535f60488ccc9ab350841834d49849e4eaa699c4391455203e1448c628b83357c07a8e02805301bc0c08fcb0052203c2e04459821e523422c48f98e1a23e2693cab9291a50ea435c1af10d5347614483049a0b13fca8a4c75882231d21dac4dd072a0fcc1da454785c2151a66cc66510021c949634cd58f8a53a2564cac906a922363bb8439111a521a65bc2851cc532cea3a828326fd32a697a93472d723bc264cc2db0a593236048962f1d61264e1748277042e264caf642558f7e095254dc4e50c22024475894351535320612787ba98eb3b54253946298df) (ReplayFast.packedGroup 6 0x12c01495e50d1e18140e2cd6308b637d208dcc3100960b8c3a4839707aa027c31d91fd2c3a0714a338425056a0abc0de905f02350716180804b0fda00e41b1963b090e07121eac301009600a450081e4872f1d2402582e3072e0904025961d0e920c043f6803923fa1b1431d82c9185e30945da82e90612225444c88c512220c6c2918c01279a0c9c1998c1b08724b6a1cbc301005207944e9804a83cb0c04014804b181e116c2e541c5aa7a5014337404b973a012c0f2978d17e20b4c1cb804b038a0794279862f2f2e0f5461884092bba2f7a204c409135a2ed2204c2e104b61b9437a862f030a33e46418ec687ab0e5c175804b038a0b840f2825b0d8a13cc3179797104610946188c1b184a13842808439290e22344a38393118a2a9cb894397838a0b8402581e504832a1c61a421b80da169c10641fb85c256fa0e2c04b038a04443e881fb199a086c31784252f220a64b188240843704440fd8ccd0c52335a0fdcbcb038a126c166804b038a1f4408881fb0eee0794279862f084a0a643ca86c5043633ecb1895d1072e35cc6838c7d042e06bc0978870872f044467d8777072e33fc2048d14872f264c6c28a8118e5086e0e281e500961f4431784250222060c5f8842507aa2e0c0978283183603d484141fb809607143e8811103ca13cc31787950d8a07ec0c58cb71b7d062e27987d10c5e1e5436f95b3054639044d9818b2c4e00920fdc04b038a079421287d1022218140c18e071b7e5b2c67041e582222fc40888629181d071608881fb03ca012c2128ce5197e33341cb8ce929de086c44a885d03890e5e3df8997090a1b1466d84091a66330c9558cdc83cb33340f28cd683f72f2c0888bf1186207ec1cb804b08d234bc16684ab25aa0c1444991cf17be1c3cb5544ab884a30d4242c62f0f7e26cc543858d054619843da85990d4111a60f28c0e856f13c415b4397872e30c21eace792d890e5e1cb8bf0879302e4aa64397872e07ec142848715b90e5e02581fb049230d20fdc11103f508561698920821f085c08741fb97962fc41cb81fb1a5e08547018e1f0b82296a1cbc39703f630c402587bf1a5e2f7c5da8c1b042e3b8c09a8c24872f07ec5f88d2f079108565ef89cb183507ee5e5839700960f545f88c3103f60a1460d84e1107507ee70f8e071a460a1436b81fb1b1e32bc10a8e5887ab1efc12a92ab1a4234546998d1882370f4408d826e872f0e5c1ea8bf11836262c61843d5ac560b346df8e1f1c0e0a1486b439783e6012c3df89b305f64aac47b83970c5e10944cb83cf00fa0f546dd89871b590f561e4828518610f3ea5383d102361eda1e4d5ed112a2174a2f4397872e116c6dd8dad1afa261a1cbcdf11bc634cc6f342b78c5e10940e942998fa213cc31784251c8225cc3ca42498f7e26cc47b8b0c848332fc65d8c4d19b60ba454041d3813a074a10dccbf19ca5e0466e404b8096084a10cc72b2d61084e0888bf083f71b5c07a9475246609220e7c41f01c5055e27981cf10f2055cba3404b809630ba0a5c14b143e188c31a86e304d616020e2c4872d05012e0258b9c836704bc5c141b186760f3a0cec2e12f2e26620b0c3fd1909056611095d702af0b8467141359572202c4e440a383161dc2025c04b0eb9014602481fe80970c0401482c900a209e44e38c3100964b545ef879d2ca2224c46680a30886309427f87111926300424c8c1b09c247b4bb1892f01f603e404085b507922e0a051c27918622f7c5e589cb183659dc3ce8bdf25aa30c43888c9308d1012e180802900a209e4618804b0886121c5e58ab118360a145c196c305322a02025c3010052014413c8c3100960b8411080a305122e0c0e795552e3e2512051c22105c209e4618830b112e2014a54964b0d8a25143ad81cf0b6a2e0a025c05105923094180802904f230c45e582851a660c2c60d88951132218443a885b1222028c05d827918620a144e384f315622e0c45b812f032e067402581350bfa036c06f949303a504d609782850b123e0ca738241036606c436a821881470c04014805104f230c45e5828506162264488885b112a21d44308c251a66306c15b8b83116e04bc0cb815303e604d40a582131a06028c4a2920482973d1450f858d0de619a42c04135825e0a142fe887902963e0c36594e70366415c82e86d502c10146180802909e60b240e289c7176a0ba40d78157045e500cb1d848718621e745ef8c1b0ad2195427097631126020443381351bae01440fd4157838a055c962830100520b245e58bdf04ee0c0c44a889910ba2444a3a8c1b090a12aa0abc1c51d82176a09ac2e92ca2224c43381af03f605644ad889912222254430885d09c25d8c085808d01de1fc442281350c06182c0ab821b087504d67c186830b6204d20e2c301005213cc1648397280607142798bb5184a30c45ef879d035e15a444a889710c220143ab86c52e8e17f4ad38f82838b13cc17082c90b522ed46128c1b035e138421c81c9112a217443088c5021a01f4a5493af0d8a04b422a8f83064e17f41ea84cf038a4e7a1cbc30100520b2443292c50aa2126c5e5839717bd154696283011a5e1544181486585f62ed46128bcb05d206bc2ed87bd0e524c5424d8649183651d421c883910ce07ec0a9826d054a290caea45db976a0b2418080290392154644a88991222))) (q (ReplayFast.packedGroup 6 0x38d4b1d830b175a0c9c36a8bb2821f0b2c47088eb23a222744d185690d8a52a45d440a197725e645de82cb0f0a2ec471c89a5128213e444e8bb30ad258ec5d4401d803a2eec0508bb309b62ee4bbc88df239e034c5de866f163a0b9451e86e50a964c7cb0040a1814204442238aeb001a2ef41e58b8c8143121c5d884d517722edc0508bbd09fa550c5598ba911be473c2a58705240d02865db82f70a0e1f0cb4d8707022219245d7861b001a31c43088b8c803b028400e8bab17722eec5d984f9021e04ac288866f11d62ef444e80e915b62ea2095c2e10a16135c26a8baf17622a1c36f410f85ce13240748ba8803b02842248bab17722eec1708487088e2ec45de84c909aa13f4aa188692e8a2ea43828649044209c421f828916e652a4b2595c102d205ac372801f0256007401240a18142043a0cec85d07620e9c08682971115043e5d58bb9176e2eec5d982e109f2136c1648a3511c223ac42e8861118a2274b96898d15b601f45b98ba92952159c2d486c5171a4ebc5d8965114ea04b421c829b053a2ebc0ea8455276613cc1cb4019a9c64fdca558eed021e1b9400c40a1889211ac2858bab17722edc5dd82e1033a2ebc206851511d622744c68b7315b62ea4110963b2b821fb42649651171a00dc831813904825464050419d890e2ec426a8bab0a1622342648bbd033a13f45728b8c911b58ec5d486b585ce09fc35a46c98a0e335235ac4fb087d186e5758419176d0cce19994292d5a170a1f6c401176d0f9617095b2873301841a496ea86bb13cc54e421d89b613e420c851311ca2444327882511be491c46480b10caa0f944d5888d23f61a2434383ed02c201fc042835d00d21b242ac84b10732204448388ef0c361b1c384821d0d6906360fe86890d0e0fbc0428559031a46ca497c99d0d111c6638687191a6124ae2078cf6915b0d3432a83ee9157094c0218467264916c6a7188f086a71efc47840578802195427d8ab311be2394433924712220f941f78c7103fa47ec34483ed00ae16c42d98353073222b445582ed120e375c30d41f985da07e2494c5b70d112166200885889eb106428a88e123a23954627944b1895112e27a844a92434ef4352491b963e346a460c711167120ee27c95350e891c4e32a8b808caf0bc426d88692e8a1c4c38b8657107522de4ed894c911b100c0588c67129521e63868719166d21c62778e4890db13ec53344cd899a484a432d1d110ba0b5c40f878d00fa17f456f48598caa31c2428c40f105120ee27e84db0a22238442e95352bf6048627e84db0a2223848e897450eee0b5c190878b024229ca309c4192a5d157e1788777035e0b4c26d8a352e8a5dcc19088df11c223ac32b87190c2620d442e81210abe039c08546cb84fe1b2a405c27f087d1ec638687a08f2b027c319972514511b7e17086de8ebb136c69487cf1a491d6e20689c08e8b1d24660871119951bd66f687111b050676279863b03391bce27d84788dd3126475e46df8dee23c412d87ec8dab1d441fd86828d971c44494468386920dd2337c70d10d118d61648a148c5329dc01b45db85d239f22e5ce0b1c4e33ba2e2c9632a6d170616489548acb06bc2b2458d85d20b2473845898592136c48d457d91be0d24b76455182f628d229dc4d905d213e4529452385d225ea287c86d0a1d134e6308308897b0b245018a1489570b1c4df44618fa213cc2304469884a18ccb18445b884a027c3198e2f1451110632190ca853f1cdc3988129053d10263e286650d510f5615e820a839b139c3ba895902be0734bb1409da92602721dec4252d8d0ac616886db09be0ac421c94ca872f0e4c1938a8e8637279c5ce42b18db64df214fc3d124f20ce41de41b3973a06cc5e541c5936a458208dd10721f6427484390fd11824422087d06302720b8c921879710a224ac25a84bd0dca55e43dc87b70b3e0092025c77d0fc6479405d81028053012c17180290c62043c04f91fd1452519c21281bd279a046cb9a95df024e50042e493bf0b463ea45c1411b8052012c0878a290c62109404f82e328ce06ec8fe812d0d8a4804bc68ea10236038cac181c51a5e2fc43a682c9112a21d45e5942717bd071615785c4821f04445f8804b038a00a4359807d021e5cd414f95e502360bac6188bdf181e306c28183950e1e139444694bd184a251c45883b5091a30020e2c1c517e1090615784492c020ac40ba8858838b043c0e282c9009600a40f295e528da28dc08d41e58c6238ac2698848838b00a4025810f2bca0712087c04b0052043c34781e4821f012c01481e5088204b44e98d2f021e13c45f88029009614ec362811b17be30c45e58503058a1c3ca1389432979043e02581e50052274c359807d021e30c45e58bdf0dd2306a0f2cbf103ca303a109c02513d2514a0f2c45b179507160f28bf08053012c0148971038900a6088811b0f3e012c3d880288237046c109410f9b7635cc6d68d2f021e34f20f1c1eb03da15f41578744838b0444014411b8096046c1ea8301009600a43e895e50d1e09d40e2411b8236012c17181e30482012c171809f0c7648048fe86c505922f7c3ce8c31176a30bc49b8899112e2444402831b18021d5c2468c2483c7046c61a83010052012c3df8ab5136618c40f18bcb024e19845a3411b8236012c1cb83d5ac3a1ef461a43978602) (q (ReplayFast.packedGroup 6 0x514047856505b20444bc68af90e3758d4baf8b9b10a230322a9c3a7011e05142a945658222138a2a9c2d9184e044457c84e30fb600dc5cd8ad90aca53346064145811e051438d83a7022224dc00685bd0aa613f44a18ae90e8e2e8a4a1d2e110a22c0249bc111091e111c00688d911be23848e7885d106e3ac427e82f10f4a2e84382870f0a962e4246cc4d70a2a103cbab85108e37023c0a283a70222003438d88d9126e250c5cf95eb1745250ea7d8ad918711c6e38d893795d22b6457e471b89ae1c6c5cf80bd17491c6e207882915b21c6a46cc00d0f860e94053850b07ea10cc827808928562aac5744145811e05141d347ffa4221642147c4151d7d05160a28111051d184e61c8c410276301a304cc39027a3102147c00d0c26136c1ae800d14fe0b6427d86090ffe1dd40d782d511b20bc428888df2a7e0a3a46ccad5160505160888144909f30f4620954317c912ae32d8655187505160068613028a16f425588d8908b213c57f44ab801a13ec42287ff05aa269424384aa91df2bfc5748af709f6241246cd78d11b105164778144920f136c05e48ef801a1c1e26d8886828b00340a2861395ea2b545cb4145801a051461d8b030c262e920a2c5070e0e00342ed84870289176e61c8b010c262e8a0a2c4fb0bb62e840a28b9891b3003445fcb012a622e8a447c4fd07f60262446c6a70d52222e2e38128910f13f409e8afd2a6a2e7a42fcc39160202f4620484f95ee5d5c4d2484595fe2a5461f47ff95d22a545d246df8b222e222edc2d509f625b411acc37134a3072047c3a7046a023c17484d71cf9023e0478bee846b023c11a8c0c811f123c047455398824b845d243ad89ae0fd404c408f846a0e9c0478487168a176a047c23517d600641d3855317ee0eb42268bf717ea0b5c3ba84d709f60e544188211117e238442e91d1021a023c08543ad97d62fd45f6944b1276231c36882d709ae29a44d283ad28b1154e5f58447090e2fe4a95855317d9143e27d8bd517d22de45c983fb0a1e256a11ac019074e08d436f8bef08c230ac17484d9059613ec95083fb16c91b7e00c83a7091e08d611a838117de0ba4212850b0ffe136c1648309112a226c42e91d111925cb403e86df18560ccc4368bfe8dbf121436f47ff9852306426a84fb0a22237c47091cf23a259044238c2d18561fd61708a868c132ccc58042359d1208d22c9c6750b2e1aaa11ac23517ee121c16b8bf51c522fb211ace89046912ae57b8a95184508d63178823088e2fb45fc84d513ea111c32d8bf880331824613860900320e9c2558bef181a0ba42c982351855164e20684d705d22b64ba68b9b0b265d7a255c60900320e9c2558c2b09b22fbc97e927489572fbc6f08a3b17365d7c2558c2c8e3713f461d46d58a2639bc447464f881a2362305c4d909aa3082304c48f0031180604f81ea887716cc209868a80330e9c00c8c270b1a2fba00cc3a724fe142c00c87ef0876163461b8c392f3230ec9558be115b6226c464812a88772fd45fb82d717e610ec4e18bea88772fcc27d855112da2a2c4e28b9316f217f404f95de80330e9c7448018836b0b246b84137984625a44274057974232246094019874e49fc2438bf513522fcc5f684db027a2fe4b1d8bd500ae071c21d8beb081a145446f88e511c606d442d8911100a00645bc96df0b6a0554aa081970336182432788ed005a211409b443b813e18ecaef86d480af121c5f6878517260b4c5f989a909f61544559885900ae026447088e50c06182c05980b517f22174488963b2eda042c3278bd5011a03bc300843a8dab2fd45f984db09f615445278b788d07100430dc3fb180515462008bf2874f02845d3417b8b661a0a050c01d01420b640bd83a70c360444af280370aa22eea30dcbbd0daa0e9c08884fd09b20b6401b861b0a26237c47091cf1cae4f7c5d446d5977a13f45dd8bb706ba123c5d78e6f176657a446f9071175114d60888036874f04445c684fb15d620a420a81ef89462eb20bdc0a105b2007417b811102f627e451c81ef09b200dc27c899515d62edc30d8ba92bd6144c4e28baf11be23842fe86070bfe233442e91d11cba207cab991dd056a088c018807f1dba030c696804502d60a5e21c80ef0d9a0d343ff84730e3614d20f7c01d02f6164c5dd417b814200740888a7f052e07bc27c817b17190a5e0888a7f17762e345d98aeb06ba187427c8d111051028614b80a1175613244438bbc852f028414b8bab074e2ecc51a8457aafe23821d3d63b17520e5e1738e76852f0074050829717562e345de84c909fa115a14bcbab052e2e343c28397176e1f142478bb3146a238447591d1113a2d5c42f85fd175e1094b188a392dc20c2a1cbc4d90b22528449f82e711922ea451a963b17650a5e5c68aeb091e17141c0416b89362ec2050c01d01422eec6f084db2bca2eac5db8baf059210342c997431779028600e84db17562eec37682e1171a028412d848f175e2ecc4b18eb081432e345db8a75175e28ec3e78bbc803b00740b580a084830c9c3fa416b82220b6426c816b09f605eea9a8aea82d72e3401b817b2ef1043e2da871105021d62050c01d17562ee4050810f025713ec4be410f89b25e645de82cb0f0a238447288eb021e21748e888af113a0b7c08689a316ae217c2b4807d0d8a17f45d78ba90932) (ReplayFast.packedGroup 6 0x81c26d8c39160204445fb85c9188216ec61e84fb12f60b9c51c8be48b9313f44b745bb82222fdc27d91b912f623ac173889d0a872f944c68f231711142633287c50d4d13d62128c8f2cc112a617e86650f8a535cad58cd88027529c35283d10ae2004a225c7c513cd0ebe2998afc874714cc61342078192081a133cecd0611097e39693d484970b9c8e04207840e49fc22785db2a62113c16c8b9f0832145446f88e1239e4f7c5c889992c3e2e9211ac1632c01083e5cc8ba31dce2e82103c4fb09b61444470885d23a2081c10795351741083ea9a944b1745081e6108f0d173107068e894bf10c905f65f68b93120a2fd20b9c747046a0536a258ba0823702240438b968197142c93680cb2cd60462065c50b075d02dea1186a2804f009c285811905ea02dc41186f71cb6094c9c382250af253b4b5c8344816f142c08c8173016e4cac7ea92c3004e0bd4170820d04160ad4b5c920c816f032c0b980b70a16083a065c17302fa009c2858119016e034c246975f05ea0b8418989430fb619e42198a3510e6237c47088e3029a473c42e880500165ae401e85cb130e1b140658afd0b6a5e6c39787528197046c2da80ca8237136ca9a89c2816f05f405b976b03822acc46f88e1239e217408d87352a6a314ca208c448237271c62740b78a160464069802782fa05cc285811b0fca009c24384e30932121c0ed825e804f142c0b9811b0fca05f401380b7091a17ac21a81db234240340ca9158816f05cc0be811b004e136c28587e50e821294baf851111c221748e88207265617941c7838d1faa1504b73896d1d0618fc489803d07a25c3c26d80b7081e477425442078e82138c013850b0fca27fc48e899509b65d7c28888e110ba237c8e784e30b9616d44d5402789b65dac013851111c2474410384f52a6a3142103cb0511ba2c4208dc50b02e6046c243849909c617ac103820f886a076c125420789f2136c28888e123a21b7a08dd27f0a160bd49368173040e046c246843503b6083c125c83b21fd083e4f5892d14d22c3c27a8cb0840f4cac2f28fd50a862554a37411b82e605f427184db09f2144447091d10dbe142c252877f24da19e435689431f523a041f88383040e0ad412582670235081e906850904a107065859535189505f6285822129920be49368a0127a904160828a7082e727d4285926d140649fcb3587d902e6121c24c899d2ebe138c3a08ac92e0205f415a9387241a1b14b5c897d146a07042018ebe838316ec26d86f912e6021c5ca417d8a1649b4b3582f5038205f499586932bfe17a20bec2b30a1649b4b3582f50cf23ea435682c10496083c3318697040e05f4ba98e8b0b86136c47d88e110ba5c3a107d2c713e6083a0e0c4db0a22237c8e78b8b1cae2dda0b9c50b24da49fcb3587d905ea280c4fa8173091a0e8c99586930bd20704b7393868747142c93682f52cd61f641d18fa908960ad49c3920d0a135b9c005817c889707043318697040e05f4ba98e8b11dd0e8e26d976b13d624dc28888e117164fb40e0864913450706963820f0a6e5b9cb5c8a3e82e749fc285926d2cd61f6426d8a0313ea5d7c27184a50a12144446f88e1239e1b040b986930b92310c906800b2d7205f41064173a4da59ac3ec82f512863ea483586ad083a1a5c0b982b5037e07049c3964b07461ae20b9c2c1258e083c225817324c91b0642e85cb23a2136c4f5944b0d81280e17c822127aa5324500d2ff02e252a49d7964b0d6e00d44fcc38b14d52676233899c93eb142c2de811893e75ae49e849eb98a254c458849c7aa6e2c3a4c5c2b5054e356a4accd891cae38324a2c19f13150cde09f83368df3238442e89591289172e2e58e570df1097e3a0850b093210d412f91a7123a256a48fc4d5146a10e49c1483b9ad2447a39acb1328822c1a12fc741234e43dc8ac825f0e5f1be4386883b16711be66639531166d15563bf82fd2a760b7c04f8555261a285a2aac2df0372027c04b885103da17d44e3801e857b0af49f443398cca13bc28392890e5e1cd40948f450aaa1be419c891e93cf4db444649db960654b45d249c99d9a59420b3c1670049025e0df80b9073e025c03d49c781762a4a4e1cced198a550c6754027996a009c65849ab98762f84aa18c3690e714dc29c887282370d7c4e1811b135611c47ec49c3a1fa3f3c0ca911891df23bc58049aba14242747da838f032a428a36fcb850dbe2dc24d1c32516ed0eee1dd83bf0d412676740825290ab1ef442a49998f92249a4cad1ad232611c485c417fa26205fc7ed498b841a08242cb82bc930f598cb2d497d85b21a4ca24820d056a07042ce971f004925cebce8b4e92db27fc9e58e8292c70b4c26d810a92b742dc238918c8ba317442ec80248e8b1c343a2495991c2217446f91cf09b654b440f8cc91cae33c24aac2b5044a09ac105494b8efe1df43f249378a16100c49b4945903e5db458c49439f5219e448e8e81072124de9c58b08925b328c65085331895249e16c966a8b97172c5b6485183720b7c4f9429389b216d427c871105021d644928927125a219c43e91d111923274a3b850d0cf60a4c3c64747983a16445cc461f97c216445c845658f8623c215fcc41057e30f211ac59105aa08d2051c5dd2c62187c31580a28a6b2fb45fc8bf509aa0afa0a2c5b52c9d023e04785350aa6)))) (q (q (ReplayFast.packedGroup 6 0x238442e91d11cba57ec3c5878d044208945cb86c50bfa2e4412995430282276c4aa8f4502cd032e26d8105000a23c42d487db09f2081c06580ef1bb2237c4708829239e217408e8aef15e251042b289da840f16a45d08b9317221594aa18ba483b70d241f541bf931a4a74bbc41598442058cb0694c928f6007c05c81bf10ad051608886f711e2208c72d825704a64e1c3f682ad044a088c0a0826b068a0f24520412b833e082a082c487000903be290849903b501965f28c411cae30aa009c2e717c900160028065020a2e9400980ef0c3a03a45c9807189f62e44b6d8b66802701940828ba509b600145cf8013174201c45c9812b17365de4475889d15b626345c88f2316e104aeb1d844317221d6c5cb410580ca136c002810501de2e4c175812b00ca001408280ef17260bac26d8ba12a8619bc5c882071735041603284db000a2e7c08295e917220bbc5cf86512e89041627e80651732136c00282e117422accaa188e317222014a5486c505f208d49ea814516e1019603284db000a0304079c0f3091e118430e81212ebe1c14288897711c25be460b40f382b203cc08282072ebe1444470885d1d62304c55f8c170cde3032103c2e10efa52a437282212c964ebca6482f919f227e2082c2d3020a3174470885d1d62304c23d8bd8820b3b3461f8be72b6a305a079c15905a60b843be862f10e6096c37281851906049c079975f0a22081c470822105f2532408293af02e221741368a7d2eda1c14937807d12ee0f4421289da81e70b8412d88730dca0614641812702b20b4c27d80f3040f1444475889d04cd056616982e1150e03a427d851111c223ac42e889d1d62304c2b48bd8818303bc0608bf92a5654d42888af111c221747588beb0c5e10940ac829917aa550c5fa415985c21df411082f9299252a49d7964b0dca0e2c535818502e209b42cc86a4818303bc1708a87188e2faa032c00500ca056406041fbada230420e7c5c9182d0566af480131d9a3a12060c06509b60014af480c117aa2f841ae8aab17b10306009848f2ebe54d428880c111be0d748e78bf91cae2fba060c0c115562fcc0888afc81832fac0888af480cb019418084db000a0b843be850b02b21fb407c81cf2952041406081fb02e24d949ea41fb8442532417c826d14fa1c149c8801f12ee475c4ff8b8a81830b843be94a90dca0884b2593af020a532417c8449046a4f5493793a119f21c142468a6b08fa25dc0608c08839f17245f3415980ca136c00280f9039e58ec0ac81fb186e29d460941fb83f65de428a8c27081a30320fdc8e111d6217444e8eb11e4626345be41cf86020b4c2858be117b629d45ec844309e613ec5ee95350a2225ec21c8aef11c223ac14d829d2766025c42e8861113a0e4cbb6830b080201f4b6f84a5083e073c19b912707a602ec54c81fa81f30b9c742406589b60014032820701f213f428888e110ba3ac417c822105c2142c10d81110fda2fac3cd84f30c465acc21b421b85f208d401340f981f230ea103c00509b601944d580f909fa54d408e828b2a8604445ea411d97ea044457f40f989b62fe408889db1606217420c811c80cb01c45f68bf317ea2aac5f5844317de13ecbbc953511be238442e976d0aa20234040805502b22f5202ac8cd15e210e44d4871108e611dc02a834901f22fa43fb841f102201948058e45201a1eac68283df200d05ce33287bf04365e22095c1210e0a21a2090c2e10fa21bb43cc84b70f2e1dc49bd88d081e71cec9ea40ef85c214b2038c7c3124d004e17e87bd0dda500c42a936d096a1ee4135857904a5001626d820700262e8c5cc8ae902222e4c002867700e22e9427e82eb1dca1e9ca5e858b09fa3b943d382d70a220c8447085ef10ba4744085810d23ba1144366954f07520482038c2d7173219947148ba10f8a1c9c40084e917361c145ca8a35087215f2002cb9f174613ec16b898f134a5ecc5d091b90802237c47089c5248e233442e91d10c0e17fc085810d23ba03cc07784510d9a123c6488b9b00e20d34049847510320014476864d07dd004e26d817304be0ebc009844b081604ac97082d311c223ac42e91d1113a5db48ee878d00fa1b142fe889104ce094c27a8c168817102c60f97991845102e22788e10815113e8e88847112230fa225c01302e60ebc088825f25c20b4c26d8beb0b962fe4a958425064214442fe88e110ba4744bb691dd00fa1b141e8825309465002009c173075e097c97082d309b6112c00984fb0a2223848e891dd0f1a1b142fe93870951004e33292e105a6113c6058c1f084a13ec28888e111d621748e8889d2eda1e3456d807d0bfa2f6c7a28012889f199497082d31c52304c27d84250a225e8c470885d23a25db43c6807d0bfa3d14a5383d10d4a0c24196857105ce093c5f1444b8cca0bf40888beb0b96109422543af84be05cc16982070a16046422785bd1089097e0b9820709b62c040888bf704be1724620425f82222fdc17e866509f6144447088eb10ba22747588c15084a097c2258c3c84bf2b6c2a14173840e136c2dd83af022205cc2f2863f0cf222544708cd3146a30b412f89c88cf347442c88891187518fe2dd8207075e05cc26d84fb05a604442f285112f4623848e8830905ce28e430f45e58a662fca0b9c5bb09f6136c288923b02e5172e27d817c8b77) (q (ReplayFast.packedGroup 6 0x2274a3a8b4917b62e6448181c906162dfc5d882850286307a125c005178e136c5c7829d179a109427d8ab30496238214ec25f146a2b2c5e4848d1785097e47088eb23a222742c8965103920c2c5e882e7074e2efc13c8bcf051259e45ba420f841e136ca95851111c2217411180051781083e12f820f07e2086c0c1c4db0516334c3d788e1050a09dc141885d29ea51d46108bdb183e2dfc3e881828517308ca3a96a3029a21746208c3f112a0a6446a425f841e097c13684db2a561444470885d044509b62e48c23187605342098c3f0946302212fc005041e086c2008d3e8497217411acc7b2e59086e00285c917a5083e28a88e110ba083c10d8223a8ea2fb210dc20f0a2a238426d8206841f00145e0800509b61cf45e9420790ba51d45cc890b184507e65e68b8f24e22f4a0eac9d70a25070662e8da10f5d03f66f480fc837f10644de4109880604220bec27b0e225a020bdc4db1519059e13b81cc829b51d442e88e1029905565419474829b3b2c51541358dae04d20a2c4010ca21e820a0cb2d1656237458a413584f61d5a090c27b118503e610b827b026903ce1a984470949028e2cb8e9c80ab10542038af4808f0b1c68e40278ec62c0a002c4db024203e40798047045e00140508055035e009c04784f90a22237c47088eb10ce474444e81c917ee1dd4bb794d90b221b145f58bf3084a126c3e280a317da128c6828a3916f2143c5ea815507c607e2090c0f9008e01541178027000a023c27c80a11476144408ec8e111d6217444e81c92e1503e60238055045e001404780a101f213e4117851111d622740e48bf70abe2fe207cc22f008e01540138005011e13e4050851111c223ac42e889d03922fe4b84813d17d611845f940f3a4fe011e0888027008e0b64ade4047845e001404784f90a22238442e804700aa02844ed855f01df54d45804047845e009c002808f09f2028428888e110ba276c44380472ee501561178005014201540888b9305d2281c04740cb89362e6202ac50b02322ba401382d900aa56f45d24055845e009c002808f014202f45cf86572ee62e8c023c7050241009e02a822f000a023c27c80a109b603cc0138c3d05aa011c088871d17e9011e27c80ca804f03cc117800500aa136c013844d011e13e4050977911c22394475885d23a222bc44e81c901de2fdc4d497090eea0b542c88f0d2b025dbc0868beb17e62bc42fe86c500fa21c42128e3517d249e4193834907f60e4c1bb880d2766011c21e890081df0444117800500aa136c047977911c2217405088df239e58244ed80f30b7a03ba079c22f000a015426d808f09f202845d1977911c247448ee86c501f2015411780051746023c5d0977911c24744ac085fd05ae2174086807d0142237c8e79609174a239445780270b7a2e7c5108b97093238d45ca8327082605ea02ac4db01e6009c41185fd045e16a4002808f09f2028428888df11ca23ac8e78911113a2c7402a81c917ea2fe41a9849917e610ec5f440f3804e16a4038820680ab08bc00280270b52023c27c851111be473c58e88e110ba159408889da804f08bc002808f09f2028451a88e111d6474444e802700aa0724079817d17ed01565d1814d1731009e1178005011e28d4475889d11c2218442e88df004e136c05082e1023a06bc1698eb12eda072403e808d010203cc29a8bf517da2fac5438bf300aa2f5411082fb2bce4ebc362812d123e075419385fd0281015606484f9080201520a0d237099e133208ec22f000a023c27c80a1022203e62918b9281e7044401340c18652247a013c22f000a023c27c8027041e0b4ca9a8aff15ee2694580402789b608bc002808f09f2028401380c101d228d4470885d13b60bc43378ba1019754d457f40c1804e0b8426d822f000a023c51a88df11c2473c42e88b1163a276c543970f2a6e2e640558b96804f142c08c8027045e0014047846b1432152c06985a726ca579a013c2e109b608bc002808f09f202843838a3511c221744ed8027023a54d45788afd2e1e1f0c3cd85fd10b1009e1178005011e02844c78ba115d208745cf4005800a126c00280c109b603cc07c80cb02b2121c0138c3d18524b8460981c12ee1009e00280c10196121c0ac80f901e6136c013810525c2050427d81c12581050660681bf16f9041661581bf1711032e07c80f3004e0014060810501962f8c61482e7140d032e16484db02821ad45f28bdd25c25de45ec88e1084a21748e8972d00fa0ccc0658bd68283136c0a08be517ba26c430f414189b62b6c44d88c92ef20e8c61540f9804e136c00280c1174201c40ac848716e206fc5cd40f3800a16a40798be301f2009a079c027000a16a403884db01e6009c00285a901820c0428581452dbe126435a8bd717c2104cba0411d89b604745f1824b15fd047627c84db2ef254d4475895f15dd03064fb8027800a009c0888b9305a6136c0608bf725c22fac2438bef2ef21794470842510ba474440f807d06662fa4065cac91d31030608884db0192047428585a9090e2f545f787112ef20304471814517e6126440296df2d022fa2013c10509b6032c27184f9004e03bca9a851116022bc447085bd05b2397411084db2a6a5cda077c4f909b65de42ed953511c24abc57e4027820a032c27184db004e2e8c5d08b9315d20b5cbbc82d905ea) (ReplayFast.packedGroup 6 0x51d478381b109320b9c0b3886d180d0a6621284a90cca12dc0e984db09f62d2414c92c1036313bc42e91d12e5a01f4193829f29260cb400f84c103610c9e5f188db17c90a6626d92c10437052c18541d38592136c0028bcf17a213ec4d28bc709322f0c1fd886d11c221748e8972d16ae01f42fe81d11575060e24c8b94813b2e940028b8f05922d2421b88cf17220a0c6478b70808713ec05d80b909b6086c1f38425000a2d2414c818309de0c9c04e9493003e0adc0e9833b0c56010c2e183bd2602544a193cecd2ef62f8a0c1c42503050a664818b4905920a64125972704ce323c5c5424b97ca323c5c4414b90ba53d4a3a8c20826f028c0a5824b0592136c09b84fb09360f9c14ec30b06120a14265424b800a07e61938bcc839f2f345e98431074d052e26d800502962e7c5c784010f9e46e45d2829d09360d720a5c4db000a073c0fc83a309b613ec2888005039e07e4481832b053a12640a58c37170a300c142848715a2309c06f824a8297240c5a4853302f60a145f18b87187a058c0a58f0b1d3a1cdc4e6432b800a07e426d832b0747225444d885d119251d427d83a30a250cae00281f91692240c19584db2372126c14e432b97c2050c5c241f98592136c5e6853302f613ec2008bd1254209e41738bcf177e0a245588b74839f136c00281f909f60cac0e782eb15c90e8e20083fb074630720e7cc3b039e30fa195c4fb000a07e426d83e709b61314b28832b05d62174a3a849b184513164818b4918762f845c282071466186a25bc62f0f7e1a9a254c7c5084a199440087211119075620781d4866f146c24840a38a16028c08c4237800a54c45c7420789b6242a0e6c2370399041e5c9953115e1028e0518107040b2e4c1f18bea82e72fe45d584db05e2126c5fa866f0661028e10380a3020e2e4c26d8425090e2fbcbbc88e110ba0cda083c173040a081c083847b800a11dc1748c89171e20c4475889d2ef6126c02b447787c62e32083c20502e60b240028baf178a2e5c08e81c9112a041c03e84db09f6144c1f880e288e72ebc5cb89ad182d11265c68815174905ce10280a3040e112424c849b02e6111e26d8005088e118441888e110ba47447588ba111b62e8a230cbfb09f6304c60a83fb11e911262248499040d113e26d972d10ba2254470844b10622afcbbd8c12889720c45e24449840a081c26d849b08851036289840d11c1111e5c78bc525c22f42221c4fb000a144447088eb10ba227420584371d62103421dc3fb17f510de5d294ef1741103642e8eb11216305a205cb8f1d622f12204ce89074d092e1a483fb229108d610784fb046a092c2048523171910261fd89ad135e2ee2125cbad135a2e5211ac5231779083e0028b8f074e26b45e942058146109427d84db2a66136c11a40a38146081c10782051756136c5f98b93000a154412588590caa238447285fd093621744888bf52eda1a2403e81d10b662aec20f8be8840b2fcc5c98aab000a2f0426d85e517ee10242a8824b11c22394471885d10b622bc488880512c603c4102849917d108162438bef04f22fd44d4844d069216cc0be837517aa065c0a5820516f1102626d8bf917e6051424d8bf50e1a0cc62438bee832f04bca4082870d1248c40cb86030eb2163c198870911ad0f8e39f8eb087bf16345c643af8b1a2ee20fdc89b11920e2a0e7c28502f5028e05181cf075e2e7c26281fa875f001413682c5075e2e5c5c6840d05d208b21d7ca7509a23a120e7c0a3040e136c0e78b9f18223ac442e88e1146a121c61341cf800a09b40e78b97081a145447088eb10ba474444e82a116922e8c5c885c9106e192c1aed7871741073e002826d14ea073c53a82c509f64a7c299817b153e3054142864b06b9028e05183af098a3a121d7c0a3040e0c9c1628aad11d60ebc44e8a1517190ebe475889d03920c2c142825f89362ee2051c20701460e8c20080a304be0e8e24c8c0284bf1454051825f11d62274185828509361264602425f800a097c5c740a387f6136c28a88eb113a0d7c1d18005179a2e7c5a4890317c22e144858163187655541068f6b01450e8e28a83af09f60e8a1d7c8eb113a00145c7849b14f62e821d1c51511d62274470886110ba0b1c0d196512e860c2c14d82e704be240c14291b704723e0c2fe83a3093630f45f18b87040a052a1d1c26718822e2c61f8857054e4a6212fc00504be086a199c00506650e4e33284090f8a14242b68e1082cf0b2410b8166871720c48dc8c1086ef29d455f965086bb304c61b8aab17410d365d98bb90d922ea219bcc7b2ed904de26d8137053a0d344db80f5066d0d368dc84c4826f136c26484fb136e5d3407a83ed026e307219bd1b918390c9e2c683a6840f00141038332841f2e4c5f58aab17e5081e103820f09b60c9c19b84db069a25a4605851111d6210c7588b98869b51d40a6885d11c228d462e8c2d091e30fa193c005171e2f1410d8c8925c20e9c5e88173949a0a9c0b94207841e136c103832706990d4e0e48baf14ea2eda1a6c00504db2f345c78a751789081e10d826d0a2a081c470420f800a083c199c4db09f61444470885d1d6d092e27d85510a19083e107833304950cde19b8b99068b27c4a3a433791f62384475885d113a51d45a4890303922f6c5bf8a5717610cce26d832791f60a7647088eb10ba))) (q (ReplayFast.packedGroup 6 0x65c49f42778316006c001800505ba1f64bc696b5014e5bcc02a9029025e2b9cbb5882883e72c044c88c4083df062c0d1953115fd074ea988af28347126c0a0419789b6210446482a1051e144a0becbd31786074c576402797a631045c586d311b616e414394308037050424c818b003654c457e401b8036062c0138c071e022bca013c18b082623f42ed401b8036062c00181410c2e13dc6ec802710522bf2013c00305ba0504278801b0f86490c2fe818b0c2e13dcb3588590515006e0c581f303de104c01384db00360a84a9b81968037217442188e11282144c27e801a804f000c0a0818b03e607bc20990ef04ee1454470885d0542237c8e78027288205f40d1898105310a8625384fd13b50a660c581f303de009c26d888705171d8c57541ef95fa30ec0e9c4151321068e0c581f303de068c20985b70ffe31040e98b0083e707cc57941ef8316000c0a0800521de0b7427885eb29be07bc13b90d515ce5daca9a4277987e13f43b18afe84db184c5dd41a3aed62e240d18b7a82fb1d8c5774155882613e4a5b817c828305040aa8b9884ab103c14a4237a41210c211ac419052905560a0800302222ba40028b8f09aa05520a0d5310282062c57b4207895620b2102c005046e2bb20a0d531040a128c0028141040e26ea0a0c14109aa062c001820715e608d4bc68b510c8908d60028af309aa2f0c322814d083230da107d78d0fb215ec19e420789aa081c20a8644840f0504102c18b000a2bb40a68afe83e7302460181d389fa1d8a0cbc1a3160105060c58141032e074c24784e283df2bb41e58bd283a7062c00284f9146a238442e953508fd065e247800305ba5e3426a83450006001457685c50e3505060c58141032e5a8c2ed41cd933e28d20cbc0030282135424780d3032d06c60d497190065065ebaf899f0a2105060c58197091e001427184f9146a23848e895350281065e001818b000a123c069975f2a6a2bb20c5c1110005048661f8ae1185103e607a80f9185604845ee40f981ea03e45118be482f715d437e41739a0a237a051c4fd0145059e26b84070652059c470850d095e12b4275416791622314645414b89f21f820a1c2e9177504de61c8c1d01962f3208ec3f51829041e5a28a668197254c51a40bb983e22945e340b997a2513c5e740a385d628c204ec3fb1c9d02361518d5c80e31b6c75192c908b9006e61d85911881000e00d80030409015e6a28d412a8634aa010cdb3029a372200dc00309f6008426d80a3000a2f045c9810706660b3c212801b17ee12645f483fb0a26238442e91d12eda1e34635807d0bfa2aea00dc42500361264bc88bf902e62fa45fa80bb07f60adc2438ac929262fbc3a088f880a32f045f696a317ed010e26d870b28e9008600184fb09b6028c0568005178226a45c9810717e6154406485190a26237c47088e511c6233442e885b115e24444028eb72eda258ca3a808d010203b424c8be90936121c5fa8bef0b660d24406837506f212c40cb805108e9006e21284850316074a001c50b0232006c021809d017200845cb8b8d05d211240018ba1029a317c5cc8ba3049201c2001c0b9172e11240018ba32d4611ec5cc40038c0a000c5c88e731731008600d8043013a032c05c8021026e136c644811d00ae0534bbc8c0b090e303209bc477175d00863a481b10c0a000c0b38137112a0b9c13b885d1cc60082065c01b008602742398c8908ed02e60028b8f178a32241d3409d8172032c5cb883111d622745a4809d172209544c494d717462e6c078c8a51741032e05c84db01e2032c0a184470296225442e91d11d62304c46d8c1482972d244818137288a2df49708b888287095427d813705ce09dc21f413787c62f62065c66509b61f14a6b84b909d213ec0658895113621744648eb10876144a065cb49019623cc5ec40f18172136c00280f10886113c0488c1718260534bc08c0b09063032078c4db09f610341fd80cb112a217475884a317f5032e1fd8b4912060fd45fd8bd914662df205cc005081648f422540438036028c002826d008602e41ef8b9e8173028c00d800504da010c26d81fb06a5010e06484db015a07cc1c588df11c223ac923885d23a222748db972d169203c40768043172e2e7c4c78b9105420fac1a380830f9e2e8c3248ba50c960d8c5d08b9b050a26341a78b7106ae07fc0b18fc48087136c1c588eb113a2d24470885d1d62240c6088bd916fa05ec1bb81431ca1006e0518005026e1094021801b01722e3c5c682e901962e840a68c5f173212145d140cb800a2e3c0c58ba32d46032a05cc409084a136c00281cd0172121427d83e703922eec5dc8487114a2eca05cc1d3029602e40a68285112a57b45d841d3884a18bc3df89b3150e265c151953d01b60f3a0e6c749031606c624d814a82cf2d240e48ba8829702e444a88e11692072451a834c81730b2442e814b236e51d45d88c2105d207344b2401b808602e45d28b8d000a2e3c26d9641111e251c5ca885d0932006a05cc0a3015a04dc021820f09f602e411a84990516059c0a6886b177102e627d804309b60f9c05c4167851626b45d840b98392235410383fb03dd010e09b84250146001405c80bb0086199425484b702ce2e3c5d08ba3114a2e6c4c4807082cf109433284b70952136c0e98299112a226c42e91d11192) (q (ReplayFast.packedGroup 6 0x104c2d98bed0a2a121c46f88e111ca2fbc923885d115e244432a834915465dd48fd816106f200c407680b3016a07fa09dc2c902760e9c5e682e9082608b209dc28507f65d02028c0210a160144047801d01e628d4475889d11c22174001957f00a90146010807300a204ec5fb8e97178104ee09d83a7177e2f44176827f0de504ee26d80c710d901ce00182e30c621efc18c8ab5096a13c40f1807d09b60fec28a88e110ba5cb475b40518042000c028808f003a03a451a88e111d62174abf889d00ab136c5fb82c92e5a081403e85671711014601082fb00060324285807300a218cc04f842503a6116ca539279053e038c1cf87bb0f6e560c785405180aa2fdc5e08051114a0cc202ac055080e13445e282d31829015616484db0a2a238447288eb10ba4744457889d236e043401880c7074e266c5e28bd101720ba410280830eea56048ee8bc7060e0ec41d484870ea22f2402a84f9087a4eca063c8eb113a23848e891f902865dea039c7bf04924aac252405789f214aa010c1110042302402b80211806136c3e78be8804304440398c3f00ae01cc0108c3b0826000c5fc851511d622744c68adb17161c7c5f340738222015c0398c370183136c3e78bf480e713f4010805709b6030420985b30a1a238447591d1113a01cc19684db069a000a039c4db09fa1434475889d11be473c03980570a161fb400180c709b62f54a7789770f5e22cc5df8a6f01d72894b6f40c78372294438f8230818303045f997991871030626d84fd00061444475889d17e626aca77804b1799008608880c1187e0304010805717f2031c26484db05a609b2060c05709b603ac0608d0902763702060c4fd05920792010c13d187e015c001850b0fda587409e81ef05c6145447088e511d62174488889d066637146d596d30bfa490c3cb84f10d8a3aac6d9802101820062199c2c909920c22118c42d0bd6468209ec00300ae142c3f6961d09b604f41188333074e02bc61b433389fa0b3c0f24231880e145a0f2cc3717ea26fc5dc413d80ae03ae26d84fd0a2223ac44e88df239e03ac19d88b30aa6073a075cbf3027a2eaa02bc11100ae03ac60481e5180903ae02b800301d6274c6048c0517d2392c5eb40eb8222015c0758c0883cb2fa4bcc8c0681d7142c0f287e900ae000c0758633013e10940e98231073a49e20f2c0571812015c001863105c603ac21281d303ca4f32075cbe9175a20545fd40c797a60ccc27c808e80af044400180c70372015c319809f084a074c756946724f2038c15284c701d6292a02bc003018e13ec26d851111c221744588057068e0d4c1aecc3d2b1e2f3a1a9c4db000613ec288834711c20d4c1abcc412b1e2f4a1a9c4db09f614441a384db09f61444470800307f60d361a68bf72b1e2f021a6d0f12f321c145e893d5109d0d1e475889d11c247441968c3f068b2fd466f8c3c865b47e462094ef17ed015e26d86310d66274c03e8aa32e5a015c411832d068a550c6d483b51b5d0d166d583b51b650cb66b783b51ad908c6212863306590796233825a818f031c0f2811109f608c4199cbf91882132440d41e58222031c1d381e5187e136c44741e5800613ec26d851111d622741188bf917a626340f28b8a8463136c44783a6818f000c28582310c66027c21281d3022249e41ce80c70fd20cb62c997a8818f000c118809f084a038c31981d324f20e7c06393cd05c64cfc12d423184620444196846109f60b3c26d84070a26237c47088eb239e227457184c9060e53d461e432d89f6136c28888e111d6474444e91f906762fda118c0030c62044426d8231182613ec28888df11d6473c44e833b065908c600182e309f60b3c26d84070a26237c47088eb239e217444e810d021601f40f681ad06662b8c2648307046220d43bb8c3e866713ec26d851311d622741998bf906771324bbd433389b613ec28988eb113a53bc04c8baa865b1fe46d5432b85d20b4ebbd91df29f9049e171863113661efc18c87970d4e1aac25a856f0cc2177c093802527521adc15787b682cf101c94d832902ce2384b218451144d0ade203929b06520eca0d8c633145206c404f93ce85431dfc17e81a32a7614fc52585fd0c6e32cc00091e28533104c727407189be01c204ec4fb01390a3e2b9894485171e7c48d427785f2541a0b0c4ff02c109d615a8c6c848b0b4c646420585d234720f9c46b163d07be426853c83a710943ca406d8f7e01b20d8c45b0779068e04d8850832f150447b418b8fa209d20c1c3a719e9006e0e3801a811f08bc047417d859228b20a0c2e32b5103c626f8ec48007000c077801b000a2e3c5cb82cf1062238442e880702225c3a077c14101de006c0c140ef828203bc00d8487173503be0d1801b000a03bc5c780f1174503be0d1800300365e340be80ef173d05f60a0800305ba340c0c5978d07f60d7c2858435034613bc50987c308ce130a077ca3511be473c5d286b117410156122837a804f108c863401b828212640c5801b000607bc10281d3004e5e3474b88be804f000c0c5801b004e074c3e6850b014e5bcc02a842e804f062c0e98005031605f40f7802701de136c0cb8b01082a07ca077c0030036062c0a082dd0fb25e342788313014e5bcc02a879929ee413c233869b0361009e0f78005031605f413b84db004e13f4077819791b6) (ReplayFast.packedGroup 6 0x1512025c003003201440108bc10a160a84025952b17f22f54a20894d1192200c5598bec804301440018019059202d4010806d01720b7c2aa803500e62b6c44a907f023a076a039cbdb17ca02945ec406d80420144001801900e60b7c036803585be06e42a2803513ca3152010c051000600640dc8a51004200e4150844b03862efa010c2c900a2000c00c801d09b603cc76680211d9a136c27d880b17ce1f3c5f040218d66008418b40f393a6012c5e691c917a501b60368adb17ce5e645f2406d912622548e7907f06ae51045f2405180a202d40a68bec80a3006426d850b050a053407980f900a21fbc03680b5184225fc5ed41058332199c37f406d8006136c38f92ab148e0412028c01901f203cc0a6822f003a04ec24c848d00a201b209dc9890932014460c40f981e6053400e849918465e6461040f381e60064001801d017606e4528803901f2193c0a684db061a0064001801d007223ac44e8adb09322f6a07cc4db17c227841c540f3800600640dc8a51045e136c02a80f301f2049e3e78c1681f313ec73788df11d6491c44e94ef2ef6263476689b9171503ce0a6801d18763074bc08483184d0156001801903722944359807d089d0066088801900aa023c27c8bf5099625ea02ac01900aa2f3a063c2cf11c24764475405580322fd402a84fb05d20b3c530405580322ee2010c27f2dbe3c9c5df40198222006400e802109f62fdc16b89a501e5008600c8021074e0b240638055011e02e65e88e29178d0156164800309b613e4bbc88e111d621748e8889d0172261402a40b981720142063c0c7011e121c5e440c7897a0e9a00cc01d003200841d3800309b60b8c05d80c7178213ec5f98551011e19548dc88e111ca1264462891117da47ec21c8b791dda4fdc2fd85ab0d8a58743408455033a2faa063c3a7097a023c0fc40bb8852049a05ac49900390086088802080db136c07c8c188043008400e806d017602d42468bee816b053424c80c680db0534167801d09b602d403680f389322fb205ac4db2ef223ac44e80b51755031e2c68c1c8177136c5d58bb725fa02d2036c2e9029500860108003003200742148127029a01b405d848717da0cac61040bb97de0cac615406d9766121c5d840218006006400e8429024e0082028c0bb1841008626d9779114a031c5fb40198222008402883a701e6006403684c905e22fe2079cbcd178206d45e9406d80a2136c503806c80a303cc0288021099204ea079c051004203cc09dcbf317562fe45fb823723f103ce0288c5f0042136c304875c80a301442648bf905e22eaa028c0210a161fb4001961d09b6014427d83cd0a26237c8e78bf90f4e196c5d5405189b607ecbbd40218222008426d8051074e01b4039808f0a760afa039cbd12f322f4a028c003003a008428587e9045e014425d845a80a313ec0288bf917562fdc5f58a0b0421014627d84db0992031c62f811d0a25008608884db00420144036c3a717f22f04178866f011d0146001802109f6007426d84c900a23c9c047866f087e0a245c54051874e142c5e98051102a2f12010c22f003a136c001850b00a200845fc8bab17d60bc44ab4021859e0a14010405185c610a424c825b08b65014a9e85df0cea2c6a010c4db09f61324518401d803a3014010801d00da014400184db180646e447088eb23a222740398c0723f241fc16f8bc280e700e45eb8adb2b31014600e800300da00840888b3500a22fa45e18c0705a622941738bff13122f5a036c11100da00745f48c030b1a2eb2036c01d180a000c00e84db00da01cc5e18c07011e115cbbc407380da00745f48bad0656301a036c01d0042000c285831909e22ff40a680f31785007608880210006007403683fb09f6136c28988e100e62f3c150835c80e7008400e806d00e6000c27d84db07f6144c475889d17ea142c4d08b49183e2f8c01c871f027a121c3f785eb078e0d24564919280e7000c5fa84db09f60fec28988e110ba5cb403e88eb113a237c92381b9166a29343598bcf015a30f4b518b4917c614c409e81b106920fac609406d822201b4001801d0a1604ec03987ef0286058420981db0a2a2384475907f113a0b7c5e08adb177d076e5fb89c117c905865f08bf3072e30e20a1c71f0bd60f1c898413b80da008400e807302763a5c16784db17ee2f941428a0c8277142c3f7800309b61c7c95584fb0276104c28688e123a247e40828bf6827730e44528c2680e701b40108003003a06e428582e3007229441fd842d00ea01cc2d9813b1cea31a42f18ad10a3d04ee2f596df22a501ce5f08bf3038604ea036c021000600740dc84db02222cd452680ad00da2f0443688df11d6491c44e8adb177e14c44c481b11792076c5e2406d9d2e0b3c0018021003a2cd402881b9149a02b408884db17ee0a1427d886d1462237c173924717ca14c44c481b11856076c230405185c618c43df801700d90076088805117ea007402883af186d007602880210a1601cc047801d09f203cc5fa8985187901ce028807317e902ce508821280e70084028807301662f3a09ecc29090e307a059c4cb187a5a8c60f8487185213e451a8da108f1014602880b3045e006400e8a3511d6227431a8bf3146a2394488865513b104ee26d886c816b0b2414e40b380a2136c064813b175626a45e08bf3029a))))) (q (q (q (ReplayFast.packedGroup 6 0x31e2079d6c12d123ad405fc1b905b648d498680be81df06e465440eb9872229461b40d7806e000a04cc0990f86035617b924b000503063e1961d01dd026600180c1013206dc00c800d09c60e9c4528bb88133000c06080990032030c26c800d09c613e416b80d50832271428985fd11be2384433885d23a2207c08591dd00fa1b1407580f30f92106428988e51222237c92380b10caa035c839892f07dd03ce0e380f3147a497407c83d717c61c4c5c340f98162195410e811f03f903ce4cd821d179d03ae27c84d90832144c47091d123ba0b5c42e810b103e01fc04288df248e271430385ff0032030c45294f501da1b3c07587c9016241ca075c3d713aa22b206ac019001a138c27c84d9013202ec201851311c20354abf8bcc81ab08bc4528137093630da04cc4d90032003427184f9017603546ec89c50a2619542fe88e111ca21748e88911103e477403e86c501322bb451e925d15de2b9c149892915fe128c579409980320034271822f0172126c04c40d580322bf2060cbbb0032000c00684e3038e030427c8401160202c426d80d70a26237c47289dd10ce491c41289110caa08740c680d4818330e405dc1e1000502e658088a515fd02d62ce8270801f5a7400740af91822db2052c4972a5102760588bb08133136c27c8af7052a11fa049cd131a663432047c6c5140901e6735812f05360912039c2a52ecd01b609486a70d56015632e8c4880a307cc6e487111af1012e3ba86db0965010e39296268033044400c40358956081c5db40219b8636c40218d42803b28d461540198032136c001801d0372008401a855109f6012c04f8a5117ee144c4e288e10bfa21749e7849b1d6d012e010803517e613ec5f58055006a000c00e8beb00422fcc27d85510032136c2a68bf90ca2144c19288df17aa491c4fe87e2806b008400e80350096000c0dc8a5100a20e9400c84a309f61dd400184db00360324341851311c2239442e91d120fe22bcb9691b723ba560416f80310ac226ec0368bc7179a266c366845108a617fc9d9839b0126206447685af06960dd2036c8eb113a086c47040518006136c61c87cf237231044758555113a01445e840358042000c00e8019006a126c16484db09f60e2c470907f05be01b4b518bcd14f22f12036cc0b2f66307201ac019094600d2028c00316922f9438f8903171100d6001801909b60c7c24d8035182a301c61084fb07160adc4d088e10bfa2f4442e972f279d00d600182e309b60c7c00c854d09f6144c470885d2e5a01f490085fd236e237c8e782c9006a03d407988a9056e049c6084035983a1f3c61140218032128c001801d003200d40108beb07ea0e545aa8bf90eee1a3c5fb84fb09b62fa40258bed1c9e0adc0b39585178100d6319809f084a06c438f88530bba24840714021803a0064251800300322d5427d84db0042144c470885d23a246dc025803520fe477416f805117a62f145e38451072a553a028d6a3018e0bac61140358006006427d84db0042144c47088eb113a012c42e972d00fa1a3c60a8c07006a30849e785fd056d012e24d8018806b0064001868f16aa31045e8874d16920a0c125401d8032007401a804b0aa213ec5f9805100da128c5f4406d800628745fb849b17da0a6494d84571781014600e804b17e613ec5f5805100ab05b45fb4051803a00d402585510032000c28582e30f7a2a242518bed17d610b45f4883321b5012e27d80190096162425186828097006426d83a707da144c470885d28ea05aa01ac01d09b600d42a88bab17f202bc5f94035803a136c264803509565d142c68c3a806b2ef43e78bb6803b0064001801d0f8a00d43198a29084a4f340a88d8c806b000c00c801d006a126c04780a1094613ec0c584db00962fac5fb8be917da1dd41ca8173020d012e0108588806b0064251801d006a000c00c818b00962fdc5e08be9013a126c5f6404b800600640c587c509b6014447088eb009622745e88bc3177e1734a4b8b7524d6214c2ee848f249e00ca028c0210619012e475889d16922ea45f282e9018d00d6001801903161f1424d8cd50e52558c0cb84bf09ee197452f86c50946136c010851311c247448ee8bd11342308200ec0190006007416f803528ce0ad437884a303a500d604784f9014200d45f583ad17f100d616484c909a5007600c8003003a18cc04f842508b6214c071958300f2128c93c81d2803b006400e80350946136c5f48bab111e2fe201ac019094600d201cc4c9007100d626d84fb004200d426d80210992144c01cc8df018e473c5dd96411881007600c84db00061f44318815109f6008400e8bab01322fe201ac4fb074e02645e9402187ea10ea00ec4c90b81006608880030032136c0108035007200741178b350aaa0d74470838a803b008401c8c3d003a2f3cb518499183d00e60108003003200d45fa81b9003a136c52882a1017600e45e7838b13c22f8a01ac003003200845fa82c9187e0bac0258051179e0d7401a8947112a0484075830680a300840258c3d17ea070461f404b800600640108bf5187e0bac00e84db009630dc35989d300aa3c9c03e8ece80970304010c003003201440108bc100962fdc16b806d166a155427d8bf32f662faa036c003003200840258bf700a22f0416f850b0fd22fe40368bd5288241fc4a3406d9e36) (q (ReplayFast.packedGroup 6 0x43dc029811f01f9021624d8003003a136c0508a3511c22174551807d0d66023c46f91cf09fa25bc05080ef0d622cf201ac039010a136c00e80230006028427c8a3511c223ac42e889d154601f401a92350c76041c5814035803a136c551807d0d66008c04780351692360cad88b38810b007426d80390006028417181b9146a238442e8aa300fa0214051d2351af64c342fa862503ba00940b887791f1e09c2042c01d0006136c0508a3511c22174551807d0d6623ac44e88df248e13e4011808f006a02142488dfb08325e1c24d8dfc810b028427c8035000600740118b5916d226e44818b1280730074011803909b6021405e84fd0a22237c47088eb239e217444e82cf01422a8ca3a8e5700fa2564001832129ea17f43a692351add021601c84db017a13f428888e110ba51d4167801d000603ec04282eb01465d1406382830c924a1c65140fb803a000c26d84fd0a22238416d907f18410216001803909b602f427e851111c22174050947504b202146d840d78046142c3f595a522b102f601c8023014202f40e68a3516b62a8470640bd803a008c00180a105b6073451a8a911c1900e601c80d701f6028427e896f003a136c0e68a3511be23848e7885d1cae2a8c6b7807d017a000a07dc0a108d6035c27e8039003a008c285800301d6587426d851111c22174551807d0d6603ce4b887ec81af035c01181cd184503ae16e8023000606e42a791fd0c7654f49d48e4726ca1c0c38040cb858a591201cc039014103064f68bd88073136c01c84fd0a22238442e822b039a27b46054039814200e426d80a109f21444470885d021502f631d92348143000c00c8036812713f41758760811f008c28581f0806b008c00c8035168500e601181cd16bd00d601180192e3636ac26d82551545007600c801d011e2eec0118bbd074e00d40018037114a2ee404988df239e395c01c8ba9159e2eaa049c01d15d6023c7298bba811f000c00e8aeb00462ef41d38035006e023c5dc9781175629b4bc689ed0125023e0118bbd074e3a8408e401d811e2a5401a801d011e0bc426c8003006e19bc57f80a115e22b3c2368aee8143000c1788628810b02149fd8bd4811f007401180a11846126c0118003006e136461f88a5011e5de2050c003006e008c51a80cb011f2384abf8bd2803b000c0068037006a028404782f109f2008c26d866f017a3a8400e88df239e0194567897b17ed02f626d84f900460afcbc6897b17e9023e00180a105e200dc01a84db0cde023c05e849b05e2136c337802318260afc4f69735179d02f601a800301420bc401b84db0cde023c05e8a3511be473c72b80c12bca30545f295c7159e2fda060c003001a008c28580c1159e1f7c0078be4818303045e295c71781030647088eb10ba2274b4b8222817b00d400180a105e200dc26d866f011e008c60982bf11b2571c17188df17ea473c3ec93b51639023e01b8b0115fe579474687d115da2bdc0478ab4814300dc27c803500462c0c62084db0142305cbc68bf9099225d2050c4db09f2008c20795c70a262fe446f88e114da217445880ab184502165e080cb17d9015ebc68118806b008c07d8eeb01ae028404280c101f6106401a84db017a0e9c5dd805704bd00d6001841900465aa44838bb909b600d43d840a189f2021406080fb0832008c0508bd3000a25e462084db138a144c2fe88e111ca21748e888af103e477403e86c524ba126471a8b8b04823022050c023010a03ec20c80a11882015c24d8c3e8143030404284db01f6106427c80ea810b035c06080fb024200140508085024e182c05e40858142001416f84f90832008c4f18c23146a237c47088cd10ba474409a8c411cba5e7440f95732b02088436c808500fe17fc0798be6826b008c4f18005038e378410e8c3e824303ec09081350c1602f41d38bbb01962ec209ac0fb018204840018127a3fa1b1454a83a7140a2ec2090c4f90832008c61189a117a50306090802301825d7c07d8137182e2ef409a84d71cde23944758911113a049c0018419004616a42d8882317ce2e2c2fe892329022fe48778c3e826f241c08e83a6826b008c5e98337182d049eaf5885e8243008c07d8b4501825d7c36a88df239e238442e8121014202f49238d57182d048601181cf02163ae408ec9ed175d042e01181078922305a07dc0d700465d5c57e8aeb160622dc75c40eb8a16144c470885d000618ec07591fc81f30b7c09c8e750c4e3b82079c4fb08720a5c1a780fb08e9027604e8af681df03041c084f909b62cfc0ea8da881d72a8c03e86e881ab12446b640238032008c93f40c1801a000a05dcb4b167502e63f792aa80470064011409985ee02fc3348b2080af136402b40238006026402e80d30132008c00180bb0212003427184f909b6144c47097a517a2008e05d850b00461f0c06087391f39008e01184db000600dcbbc88e10172217404c800305b641fc2488c148173000c16d95bd017200da011c0990176000c16d803709f256f426d8dd901d6144c47088e323a22014011832701aa229409a81551842126460340d5a0fe30f2011c4db000600dc27c80990176376428988e51222238416d95bd01d602e412c80d50bda4a1c0b1802281ab026400180d505b656f401b822f05ee03bc32486690f5603cc07c907f1b3503e620c88a523f6) (ReplayFast.packedGroup 6 0xca10426d8006386a014c0030051097e00188b884b7000c3ce425580060f82125c00313690926001832e81b3000c06c424580064212120c0032d9508de0018dee846b000c6974231800658aa116c00325a908ae001946c8447000c569421d8006387210dc0031be508660018b528427000c7004211800633fa103c0031afd08160018d728403000c6c841ff8006364a0fec0031b2907ee0018dac83f3000c70141f5800638120f9c003184907c60018de683df000c6da41e5800630020f1c003181d07760018bde83b7000c61741d580062bea0e9c0031b79073e0018da4839b000c6dd41c5800629520e1c003197d07060018d4c837f000c6a941b7800634f20dac0031abd06ce0018d608363000c6b1419d8006330a0ccc00319cd065e0018b9c831b000c66b418b800633320b9c00319c905b60018c6282d7000c626416780062e0a0b0c00318e505560018c7c82a3000c656414d800632ba0a5c003193d05160018c948287000c655413d8006343a09dc0031a3d04de0018d20826b000c70b4127800630ca090c0031b7d047e0018c34823b000c6fa410b80063882084c0031c3d041e0018ce881f7507c07540f382c603cc94380fb01de0a9497f40fd8c8e1b0a07dc0f3250e03ec0c282291cb103ee316936681e717e44d380db0bf103be0dc921b240103b63c08783004903ae3e380eb05fa506a075cddb2a09035e2b9935681ab0a8c9e140cb80062ed2063c08f0069001621c86db01ea001422c40c180060c6a05fd6a30006080205ec003291230d2047c003022600a46198113010a023c24d8003022630940019409183502be0018113005202bc05e8d611c423814162962928e902f608980af010a5a8c05dc003183502be24d808e8157000c96a8c5e814734cc5fe4093948e301a047c003011e024a050c0031861023e001807f011e044c619408f948e023a049c1131861023e0018113179502160018bca80ff000c089802880d701ac5e386d117a101ae3698c9680d30f14a0640658006191c0e2405b819e4182029c0030365013e001880f1b7634f41438c7c8097292461e40398006220201bc003176a303c45e8c34806b000c5f84023800601aa010c0031979007613d81f480370d7c034401990f202ba002c4df0872012c1d482b08007000c00c8005003a017493f400d825200942e986a480070064006801d000649fc64c8037006a2f42006c00d0042006a006c01b006a00e400688911a7d003601c800d006a06fc5e0400d803600e40068035164a2cac02d841309322c9a00dc03517a2003400d8039003a000c16d80a121de008c31d920100fa136c01a8a3511c22f3c42e86410cdd008e01a801b014200e426d80532ef1006e01a801b0046019405084f90006136c0068035011e24ac28988df009e2382011c01b09b600d459287cf1655006e05084f90006136c006803500462cbc6b38235003501966b281bf1a85013e42e9247239e028427c800309b600d4047892b009e06fcad88d4e809f34fc1f48d388037008c5978d6b1a8a56c40478d50801b003400d8021806e000a00dc00d09b200e427e851111c2217440f82d7064255cc8e891dd006a0084228954f075217c436689a50ac2237c8e7801b0142395c084806500fe296469f86192e7a1964027407f8212008436684d90f0a06fc5228e0f028a035c38b8885051901960068039006a016c5924021965234ec0df8d54801b136c01c84fd0a22237c8e78035003a000c050800d1cae00840328bd101d62efa032c0a1006a014e46f91cf1cae238442e8aed17a22f145df88072d220a44a438bce804300e426d805312d6000c011850b004203ccb0e405389b613f4288896f11c222c442e88df006a02ec69d80ab1a7100e601a802317a500d600c8039006a014c01180030142003451a88df239e01940508a3511be473c03f8e5711c2021445294f50f5e126c6ba4085814228d446f91cf00fe395c475889d1aee53bc24d8d9a80ff028451a88df239e000c006802300fe019601b806480ff028451a88eb113a01fc452849b004636745a48dc880ff008c6e58b491b3d00de00e803705b62a4451a405380a6007417c80350046142c00180a105b635ec26d82cf146a238442e907f154601f491a8085160227b403f8c14810b007491a82f91af6008c2858b6f1bfe01fe05f82191949014e01c849b00a613f44b78053006a028451a88e111d6227403f88a5068901fe0298039006a01fc0508a3511ca22bc46f91cf000600746e388e9093219246d19287082a0e6463f407f814228d424d807f05d65e040638b6a80ff2d044528b3e80a700e424d8039006a028451a88eb113a2384001800d0046014c6e48b611c49014e00e850b00461fa405088a51b960a1424c8ddf15920d248a84035806a014c03f801d0006028426d8a3511be23848e7885d1cae2a8c03e92350c760304577407f807200d4029801d0006028403f84db146a27b446f88e1239e217472b8aa300fa1acc0478d810126035203fc0a109fa136c28888df11d6473c44e8e5701962cc2029c01d006a00e400180a105c606e426d8a3511c22174551807d0146007400184db014228d4470885d154601f4359977501da00c4011850b010a01fc029849b0fd9014e001808f003a0b8c12c84f10a161e6492186e31b1605c439c8433216e))) (q (ReplayFast.packedGroup 6 0x1f4c3a4878503c23854089945705d607fcae28ac52f6e07e20ffcd4728ea37320f0c49305d60b2418094d10226060c18491f703c107e65a78b2729a22d3208dc11b14ca2bd20f0cd37021a31bc10241cb8f0a19dc2508029001e5a4492a81d483070c84abd4165a80209320a0cbd702ca0b2c3c281831786024c0a041838566088416f8e5d112a49d42a28bac82cb2e54780811315e505066028acd23923022096c6a503b5040e01b8021009d01de16e93b480bb065c7808126806f00dc081805d00ee1f243e687c303b6049c0968085014216d41439100825b06042f59675010a16b4b51849903f101de096805d022200dc08181d503020b6c042807703c6059424887d50fb220fc19780a103b624442da84112202072c345412d80ba044408182bf0fbe1f6413a4037825a059c0a0805d022200dc3ef82be806f00dc0a0810302220b0403d80a0806f0504088803703a90596042812703c657ac24881db10861f7c4a091f90141050608881d50206050408f92870c9206e442b80ad010a01dc167896703c5050602e811103aa01ec03b80a10fbe1f540ed81e32bd6049a096c141025a01743e681db0222075403b95eb03c5050602e81378f86049a096c05d0f86049c096805d0f9a076c081811103aa57ac16081e2825b01743e187c902060b6c0ee8085024e028436982d10eea09ec10b91f909ce24d449d893f10ee21041218aa3025a01f40f381ad287e032a081c111004103f632a890881df032cb20811e80bb026c06c80c905b64ed40f0807b0142126c08881d5004602ec042867705b64ed400782d728ea017407a86db107a17f443b9239025a091c10b81dc813704440ea407b8e9207540118085023e077413d870f0136003c03d87412211026e17782cf23f2317c49a801d006901ee0ee81d5004602144e580bb023e120c0f284050b66483a00ec70f05de1ddc13d8217239e21f400e88350f46099406581ad2a010176a3a92191585004e08981a30efe0bf4a9d8a4b03720824150855505be2cd403d809b064e059445d80ef00fa076c02e801309ce0bdc0f1401383a607fc0a88013043609f44e7409b8206026a069c7330452121c07e405785960b540c5400f824e0d2c0ed800f00ae008c05882e301a61f640a082af0625034e92a834a816349540cb80230112032405387d905ba5ad40b383150109015e0ed834b024e5e3492a400f869603240ed812700ae003a00bc0b10195003e1a581db024e008c06481190fb20b7429780d306260abc09b8a6d0c6207b455a8015001e005ca0292590cea57dcaa4400f81a61f64247800e826f032406180a7011204dc251884a826f0324061901d205a02c409b40898192022209bc211026e09ec0c1434b868a049a1a3c1b901be038463b80d504110d1601481d4831b00a408c4089811208640c6433ba6da01b2040c0810fe10cde11b8440824b04942b342b594365c1a101c2b504050cd624d83188667388c7098d9686631d1466041738656070a09ac1730c1e04d2197c167050e0282196d1290cf644aa195c1b30c1e2f32193c2f9291d0c960a8816b25c2051210cc08701220862190c1c7010e2c5a18fd14122920d947f0431b8b8e174c076420589c237320fdc1b7040a07ec4e581cc80cb1fa40324319836e07ecb5181d2862f19dc136c7eb04da5a4a113c2df1e6a31643628226861f18e419a931085e30bec640411785e2147c2ca8116861b11f41bf958685ef18345608a2085e3147c178836f06c23ff2178cfef06d2459a176ce8f271a1dca062c26d018a46a20ddc6cb03b90256116803480f706ec04a807b074218f2169c35528c216843f3406f80de1fea15dd1392d7644c2145c28b00a236e2154d57f112909aea6d88dc84ab5b9474f41d9853607620f4c173025e06d207fc2dd1c8501ae2088684809701ac02540bf8c1e474c46e400185760aa400085fd03d25632002c49b000a07ea04cc7230e0501de08882f505b60c4c04c81d5004601dc09380bf0109026616981d5004601dc093808505ea0b6c0508255129647e449f884101fe07747ad809881ff47e449d88770da60b3c0dc821704f6538490b812d0176079c0f484ef268e17f41df86390f5a09ac00080fe85a707543ef978d12a20284093807d0d7e0b16011808485830b6c1608acf2b7a0afa160c2752f1a321c15fc1db0196047c32981d50186031438a42758142032c042827503c2047c507812684eb021405081270da6032c0ea81db23ba5a8c49e80bb122212640f286552c2101de04282cf0a9e02848fe86c50c760b6c0dc93a903d204b413a8947129221d440294e100ee07742d5955484eb321c08f978d03b609d40ee82ef017909d6281898080ef321c08f91fd0d8a153c050807703ba09ecb2c4077ac3a0c3c8fe86c50a9e028416d964f0c7647f4b44826f04e20ad413a816302d2572403b8d2c8563028408c8289056205640b342b7813e159a10fc7fd043d0ac6042828501410a7e01487ee853b1394970809103a607fc1739762852b15c42bb86aa81370b7c1608a971c6e026c14a42999112204c9ac4281840a0a040e642978fde08d4032413d824e076c51081e2827704ec306813c852b0a94b0342938596528a112c2252ad5081e103827d02890a461aa8e7f1e1d0a36370936d044a0a8c1284283813e18cc21283d08007) (q (ReplayFast.packedGroup 6 0x43c28315184602ec4f78c1d06062bdc7808b9909ce0b2442e8843112a2504184878d2be20b9c2fe86c517b62124566804a80d727bcb108bb0800302ec000806b06062bdc5bf832717da0c5461187cb04fa127c0308fe880d700045bf830315ee02eca4587d7173201ac60583e508422f1cb63812f218e127c169406b96fe0c9c5f680010396307c14480bb29162e643eb84ed01d601e42fe9245178d00061938bed06522e6418f8c2305920c0c60e8af701760cb40358c0b0002066e3e0961c80030c0c57b8b7f064e2fb460e82c9065a01ac605832917320c7c611827d1842139c18588951132217442d8911021a01f42028809015a02740dc82fd061e0004344882103350c3e17e80bb0a0a0ca45cc8c1d16fe106c24e830f183e58542da9004865b2dfc05d8303065a2bda194c30315ee2dfc05d8329065b127c0304329983a0c9c5f680bb0642308c5bf827d141230843e08fda864f045405d427d817609f41448bdb159a307a190c31f173249c460e431f859202ec18a948b2392307218ac3151842139c16582eb01760c0c57b91c12b8a3cd41848c591732302c44988950bfa10848e7885d103e01f4b20850307a22ec43d393cf0c92525c02587dd00810c5660e91cd18410c0e08980ba833b067413e816a829f078c0cb814f01950bde088803480af015c17b878d0c1e065a17bc941113a0ad693a803485030bec11082b48457119c07e415584560554115828085df035445d42e395ee5714605406786be019a170c35f0b7d0b6e1af92be800316dc00042d586e20002030c06100010b4e1ff800085a30ff400042c787e60002160c41700010afe1b7800085730db400042b386d60002155c36900010aa61b3800085430d94000429586c20002146c37300010a1e2dc800084eb16cc000406d8f8a01b210bc7c5042d07e692f81f884cf0b1cb6742658f8a0a3212ac48f155d08561c68214849b503412a4247891e0b4a06bc59d01ad010e3e28042828f051c0ff424385560ae211cd4d103fd085e17e8cd881db03b4554420b83961ef406c41ada80203f20a9c0d903a9007604281dd0142047c0678037032e0b3400e8152819f1fb43f48677019d054e0a98503023d054e49a81dd0142021413d8217023e0bbc38792f30f4a252443f826502a647e40d68925121a0774050808504f6047c387800f024e19dc01487ed03aa00dc0cb81af01960bd410586492c22000411c94710eaa56ec0b342398dae126405d421b883e106c0ea4215892a4a12108c4cf1e5908261428b22840b4bdc19692f70cfa19fc899405ba1fe016c7e540cda07a03347d5901e82fb05f400042038ba206aa0ffc029004107e6927936f041107a6014812683cb0d2400041e185f2082c101820c8307006457c417f86621c4438694eb1b3d033e3c2800e819b033c0668fa682fb0c7ca938fdd06d244fa0a3c2e102831f5cad94033800200cc935817e822f0a541a140fd8722045c00040f1a1f603a619480008147065c01b803501460b2401080290026049c13482a904cd028e0cb8037006a032c0108029024e0aa493a40938046028c01b81c30126059a051c167045e04bc1438239047600dc0f487d52a3e0662049c12f0109022e22f8ed88003022c0008be8811704540f2400183ca044c0458c09042230140be82e901460b240008309112a217444c891123a2024c5798c0717863c0440f91dd2b022e5403e86c50bfa03f492e8b7a814707943e084a1180a442c13f828517ae0bec2a38bc2800300045d681e505d2028c1088c05092a301c0788bfc8147050460181f906020e0407481e5030610843fa8485178608440518c048283122c0f240e983c22fec0a08bd705920844602808b2b62217444a814702fa0ba418182851812300c0748bc282fb00045d64147ab62210c4a0885d112a084460280012b8e342c49891f9131a32e4679812318ad05061088c0504fe0b9c16481e50606225442e95b1182212546e680f11c4e374ca458cce821f188432e86a681f318547588091286d00060458001181103ae731829b042900060f28113000207944f78c0315e603ac7808c0681d700040f289ef18060bf428287c10a8e1ee43db8bc30c92167c3338a75080a2fec13c8c0502fa0a145fe865f061500065ca81e503060bf44ef89ef037207840648c03180e57ac5fd81ff05be03ac5bd91f5027203e43f98001251903ae0758c0503ca060c17e89df180e07844f78c0301920c044c68895112e4744402884717fa12041c0810f028103ae0c181e505fa277c0f089ef1806301caf58bfb03fe0b7c27380eb0282051c31c85ed05ce07ac5bd807d18b507fe60381e5178626ec523820483073024045c1e10486022c17584e723822e52045c08b180e0b2c175830903ca07e4180818317ae224c8e78e57070207fc16595dc8307060c10d8bc283070b7c0c1421b85d607941218c5f0435090e0458c068437128460241e183f22bca0c1c2cb05d60884ab3408ba42a300c0f287d72916086c27681f903060b8447892430bfa2bcc1758bfb172a2ff41ca83f90116594426e83b683070794a45821b03c230140fc818317860bac14289cf17f5086e0f28211180a086c3eb83e5091607e418083812f022f0a10dd2151805084625081e4840b124c60241ff891230120fcc11303c9078617582c929a2) (ReplayFast.packedGroup 6 0x225416b877510ba47444379573103e4774a25803101ce03dc363821e81130274044849b14720c6204ec48f023228e404740898052082c0ea407b891e02e2020c041013e207201ec49905a5009e32182372271007611781970cee0364064803d004e049c3ba860f220601ec89a86db0da608ec119806b014200243e48e79014a065c166807d003a08c4a0a407b832e009c093860f059a1b143c4893d10c601ec03e94dd003901ee0cb8027024e183c0439036804f00f411781970cee036406482dd0faa1f0c2798e430142047c04484051c7a032c17a80ff073a009ca94810929be547404e807b2d720a3c06b8322821302840cb9551065e09ec0ee81630646080a013ce790772009a07fc4f307a64dac21a40898cee03643e1811f032e38f400e403d832e19dc06c80c903c608643089037003a31d4a7d8137023d0076117819700fa19dc06c80c9003a1f54084810d024e0024307803d03ae54744309135121e1b6c343806b092e0b0200ec0cb011208bc050801d220609ec0ee80a7023644d436980ff024d00760658089032e08bc3078611024e078c16e8e43003a046e828811a803b1f0c117801c8237058c0d0410d832e0b3403e867701b21f543e481270c1e440c11d8789123224d414d91cf0179042633b80d90f920422044c197045e059c0a480888213194408f41038d7a159a080d115223a03461508fda81634034150918c813b555403d4041850628a43e28043084a11a419d8040811304bc0044053894602742138037085203440ea841d0162027421380370852075420e80210112029c029903b0932092a029c42708520084068943300a60022068c0d10bbe0604214842703aa107433b80a7011240d408086970d3a40e481b85830ab20b8447f8389070609cc7d2902f206224cc810410181a210a420e80a7084e0754044903e81cb1f7c81f40d1884e00dc04ec429084e046203bc7d900ed020e08481b10da6042a040cff7052a4002037d17723160a8480540699ffe0a5480440679cfe06b2017c333013a1c346cc402b9d16038c0ea401b8d6e21ec0ff870080130024864801b00560e0c1c48fbf218a430c2c3804d0aba00bc033849f094633f44088273114623fc16d82e1074a19dc03480fb005200dc19b40698aba161c13988ff11420b82015d32d0055019e7df800919364322015c01b0012123425184991f7e431c86490c1035606540a1874f0ea2434c86890cf26f2227c9d8812c80370024864801b218e0a347df401b8a4a0024864801b218a0acc7df401b9d9200ac861801b07720f0465393ff1cfe00240d28e7b217a4324840909721824c8412e90cf02c24cfc18682708057002486482d51f7d006e7df90970012432415982d5051a012486290c3218e3e6484090cf005603942ad801b14c601a44c1833f067a122c247847d204e432c005853721a24e241be85850e961abc866905b044617bc037401b8012432424a849b090e39fc73d81a502861d2c08d40099f7e006c8638101218a0e3c15090c327f200241e181eb2196420484b80e500ce00ac813804d0102020c3b680d103fe0084b7384252ae903463b6953d0c8e55d4014820f0231020e8609081219e094c11e81c3010e0754014842506550206860844d08ce433c129823d038a03dc0e180811055002608090c50036431c1c782a12186420484b80e52182019c01593f9204e01349428f99089a118c22f9711219e08f40e281c101ee020c0044067821a006e86985270036076c202801b03b6040486282ab01a217842ec8181071a430c017804d00ce0f640ea8811219a00a407d88a307ee0b6c2b190cb006e48a2068c01b0206409c068932d03aa434c014876f02ad040e996801b0202431415590d30ede0404862848d0932425c860815b009e044418887db020611c4868859927424e948678e430495056e0ff802102af04443f7401b8202431400d83d92199040e05381032181006e08090c50556177c1c690c307b6416c017804d254a1a3485e90cb0ac60eac16d88a7102e006c0c490c08273002c1a1411b9d1e4342086c525218d040609c905b021a431c08083871f7e0afc861934f02360f7486641398b360e1c1ac411b8d26434a086c101021a1a7c869410d870e17ac92d81a082031dbc86940fb80521fbc86940eba01e4674155918e813b1c4419940798eda0942008c22105be4c340dc81a3279e0be400881e680d700041938bec80030c0c57b800101d6302c035815b184501ae1818af7017600040758c0b2b6220fc41280791842522c08d806a800301e46108303017630741908c230002302c53a82e317320b944ef400186062bdc05d83211846307403c8c21059200040cd849f17320b0404e8c1f01f6245444e81c9061615a45d8828517b6055c5e3409d817601e4610819b17320c0c24f8acd091e08e413c824717b630645e38bb1013a030c0f28e87132503ee3e08275020103ae05d80791842522c5cc81cb183e1f5c1818af707ca10842458bc718320a141338c23093e257416981e5229101e61818af709ce01e45d880eb23862e62075c07917620ba4164945700f22ec417484e705920004086807d01d6307c62f8bc70272089a075c4a1017501e63c2830315ee02ec18a8c2309ce0b2400089ef183a3c045cc81b900f2043403e91f5178e291c07d8c1e80f3)))) (q (q (ReplayFast.packedGroup 6 0x14c0bb817905fe50e4005834100ca1a8c0f6898b019d019612182df261a014c34e81df00f6586477b81e680230384002888305be001c21580df006e000421280530cee0fc40dc8011068e0bbc45d8cb300ea003c92d85fd0d361a7417284e705ae0944362878f127a250445a889d00f6126c032407b82aa01ea032c035060e00cc10380ab29390016215803700021094002849b085600dc0008029009e1fa4885400781c210ac01b8001084a014c34886970d2a07ac9358065000e02bc92d849b009e01ea057c42b00021a5c34a89ff02cd019616f8883279e07b499a81bd02ce1b744ff4007884a10ac01b8001000b00a4002804f00c90016014848f015e073c0e98121036e07bc281800480031094029842b000e1a4434b869501c2577c01b80e9016e06a40768000816f121c215800701c21a44aef8037018d000601485a324b6093400093350cea14e40de86fb1c5603c2000c0290cee03cc35d8001001d001e05b842b000e043e24d8054800f02dc05d842b000e03b6014849b015e0c6205bc0bb016e10ac014805301da1fa408084251422014c93589170ce206aa078c24b029101ee8a8807b228d03b621580bb01c2159c074c05501a3121c06340b78856014c92d80b703520e1410681f7019502ee2158036816f014c92d95568157052c07481448123140417591c7297901b60cb92e103c50156020802102b61e1405584e300d6502404240418156056c3c2804100861094029806d0f8a02dc08797230b7a009402a8035017603840688fcd205e0acc88885dd033a024410340d180a6034205dc7c522390156055815b0f0a0104021842500a601b43e280b7021e5c8c02a90fc816f0d549c69785016d01560f2821301e207c2021c10f008601b43e282650d4e1aac330805480db02ac0ad810f0b7a03b4036810e8087043c021806d8b7a0092021c10f0222010c132806d09465b9405d406d8f8a01b4330888c8177078c05d80e9058e443a09ec2170bee0e4a087c1110156031a076c06b006a02840dd81f28083058401b8041008704f40ad40418f8a00dc05580c726a20b7c0208225021e2d7476f404181c202ac01b80c70082128c1f8815b05ae078c16f84e7044a010c15680d504a217f4362878f127624f446388b5017603a4982404391064c3416f804301da061cb0b4161806e00920adc677001e056c0b081cb158e074a0b0c677001e05840ad80ab02d207d427181d3043a10e42de8245154a06ca0b4c077004905860ad80290222074a0adc677001e055e1808024815719dc055800f11a60092055c0ab004a123c09ec035027a096c116962c815716f4055413d80d61b4405040ab8f0a02ac2478507150a191c1258111026f0754061801720d102ae012848f000304dc0fd800101562af41004137846a06dc0da81bf045a209a052c0a500764e4a09ac59727ea178a096cfdd227e0acc8a140d38d4a08140ed403b825a15c42ec803b02ae496c058c137221d01360589178807704f42b985710ada17542ec85d70aae06040ab925b0a4a07542168029074a04d4069816102b6113401d8fe5229a0a848a2403b82d200ec0264169a1be3f0415090dc82b7056c125404da2d23fc4026815e826b04f429281d50ada15cc2ec85d5085a18042b8856f02d2444c01485730ae204d40cc800903a2038481741358bae175409a81db0ae615bc30786d304a6070a09ac135043905a609e852503aa15b42b985d90baa10b4300802902ae496c2b7816904a605ca0b4c00902d208ec7e582a121f905a688d82a11fad05862b6856f232a3a9c150901482bf00b49f793ea8293052480c41578baa14dc2eb85d91d3905268c182a1233104f62ea85d927c904de7e882a1222d04be0af83b1139d04b62ea812d0a6e04dc2b885d5025a076c2ec812e826f56240ed412f8a4e039a096c5d905a104360868fe922b20aac146915125c6456a092d179201a0b548d0411b824a046c15f82b91fc504968a08fe105aa454a08dcfdd051a450a086cfe9228e0afc8ac4109a1660afc85640ff85962d8a07bc2a12161011e388804681cf039c14a82ab1ff1039e80182bf22e101a6034918920120a848ba40d3a02e465c150918080d301a48b682ab1fe901a615f8068805f00bc68040b984fe510a023c287008e0a2441740b3a2ae3f9c155914e814b1a4c2f5409f8442027c2f482d92e3d027e01287e8813b056418b40898bd60924898407b85423fa2012d25503aa00d404f800305920224012825900520274184889523a2049c09e807b24aa075401a809f000600a404480a5011e013c243824b2c59029617d8221016602e493b8737014902e605c8175050102e617d80a527cd02ce16f964a814b08fc398822105f6093c076865d042101ee92a81d500f652ac3758169024901ee92a81d5005200d4044808f06c601ec069865d0165027e0448035056200d492a81d5005209540478013004a0c2c44a819710ba3ac40f14025823200d404482fb0052009412a808f02b2027c332842504420ac418590ff220a22540938e5d07b20a9c0fc90fc813f1fbc04f4025805200d404480a5004a1fbc03d808f0246027e0b396bf0141009604f84251da618cc1418a29294e15fc178824f0cc2009433680d3011d029601a80290112096404ec0a10063049c52380030196049c0cb81c9035e) (q (ReplayFast.packedGroup 6 0x9408f40038046003c00180052b3a0c0400881d5000200c400340058046003c001830102aa08b41658307112a028462f957f0109000e0018181002207541808037004a007c0024003803e000c011800f060200441a281d50066001c3f48107023a0534158861502b2457c0418f9702f64582019c01103aa000c33280010086007c1a28033064a023c023805b093200f202dc46704ad011e00881d5008e04fcb86851d01b62932023c01103aa0004021866505fa0f2405480e3088a292a01ed30f272a034a00fc0030022075400080370086011c243801103aa00f400f808e808f00dc180801103aa00040218025045a008c0078003059606040aa8305112a12648e88197014207748fc80850672011c0f9401f82ce00440ea80010086126419c8ac9003e1b9c11586991e8a27a200fc01103aa0004021809704ae4e1ca4c8445003d00f618080250cca0bf400881d500023b8c40086a9011e059c2cc87430d6e094c9c3812a806f000c1808011068a001c3f482b12215000e011811f0046003c001814f02ae096a001c01103aa000402180370046003c0ab825b09ce000c24c88cb05261b142fe848701160d444ce90ff1f960a4415590fc806f00440ea80010063010c18080d0801f0c040088677068a042c012800e8047008c180879f000e096400b82cb00220d1405081f32f025b3ca6080850562251cabf803080471234180879f0036001e01a802304be005c003811f0a06077416580b9153601740504023806a00440ee811f03aa008c01b80168057005c01a811f019600ac00881dd03aa008c01bc2cb003a5774050402b84be03fa00ec48f0039008e0ed8017006a0b2c0038023023e02f428180b9129e028444e8b49010a09ac051402383b6005c01a82cb239207f2010c011068a09b200ec0010bba214c00e94d4801b174c2e3888b030a0af4006401d8936128c03340178696004600880370046016c0cb80210109004601e8017006e007492a80c900b6065c0ee831d09460a9c169801109ce24e401580ad00c2215c0b3403d803a49543ef801705ea19dc0648259001e00f40438f0d062620e48e780e5011a1924332811f0f52017624781f2807b00dc0cb401780ba032406180170046016c3c2808501421b4c8348647006e065c0648011007a2ada02dc01d0cee003c02d812680bb00740e58037024e128c0cb801705a647ba02dc01d00ee495201bc03724a900fe14a8fb8803b495416280d903b600dc167803f0f86047c00e81970bfa1944043878703b23d3201fd255006e01740ed402ba376207a014c48d00350086b3880a0803700ac01080290036123c243803f022200fc21a81d50d3e1f64011824b010a01ac0938fd7225a03d416a807080570084294802880430084089848f00520084000802b008317ac01d8094805700a4010800103b6123c0158275014100ae01480210002123c95580c52aaa0222010c4870052006c247848b086a008408c8077049644f2014c48b090e123c0158041023200a4064801b08d6096402d976904a611f4032d4010099016e02d824b0302425485d82992031016e027810c808300ac00d848f022a121c17981110042054c03b824b27323f5c892925b0556446a015c48b090e123c015803f823200a414f80410fd100ae032848b090e016c049807b24b603f41a1803f0055024e245803700ca121c049405b891600dc032848700b6024e0498a19034e09c473c847d01f9024e92d80fd280206aa02dc48b00ca121c00d848f00f6496c07e94010aee034c952805b0f86234cb1d8249049603aa02dd21d0fb2044401081d50496016c04990ce80f7122c243827108fa03f4a0080759cf6059a032c4870916006c24780a506c601d42f580650fb201ec0558537013e092c03480af9d1e4dca055c5e908de02d203ac48f014a0d8c243848b003600ec04a930300ea019204ac055016a178a03dd71d007e0194015c1112d7200aa03ac1150fb20444010824b026d01960c687e880ab17ac01d92228037122c00d848f00aa00a424386472c7604443f440558042121c00d848f0c8e5014a9e87930f2204643ec876903b610d49f8866b0409006e24592ab091e121c02a80290222191c00d81db013a022200dc487091e122c02a80290c8e0884000801b04e201cc92d8165009b039c026401b8036173c2ba86aa80ab054c08c802100ee191a029c0530bd600ec17e9223026a1eca029c263007617aa008c08703a900062158029084a00041f881e309ca049c07c8196800b05540148197053a078a000c0e101be019400280010cca0bba000c42b000a0154029842501c201940f5926b0176004492d80010cee01d424d802503c605540078095025a04bc01a407580a650e4ab4859d0ae6002c2f480b719a1019606f80bb00a6004492d800108561094348869d0c5a18840028055252e1604afe82a3055e01d424d807a80230d1c21580110195017e24780c6802310ac01b8011006900ce2438054802310ac01b8011004a0012008c42b00224f6c0ee4011800210ac0b34007848200d2002c42b000200a421283f101c2001c002801102ce00cc02f8ad6806700dc0b3888305be014c92d8065044202ac0578032816f0884986869b0b3a0c6c06a8e310ddd02be05794a8806704cc01940af8eda00ca055cd5b0fd1019644182df006e) (ReplayFast.packedGroup 6 0x4c3a48023004a5b9c9b2801f06aa191c3628021002e00141c0804d2802258433988ab02ca27ec039805b00bb466c8d382ab2035016e3a4817f0305007600f80250046006c00987492f1a00d40a3801d054a0a8c161953d06aa4d9403f826f009a1d24a9e936506aa258433996b900b602cc066818280b719ccb5c896107021d24a9e936500b6017414582d30a9101763a4827f050a34d438c809080b71d24517827f0411006e010801f0036008c0188a5d00b3079488e4057857e0ae4809403f807e42ac07b8fba807f00fc15582bf21510026004919f20220aac8c84053800a00f201bc03702120b5414690aa809f5e14026403f807e3eda01ec053007a013c155901280a746848c682b3201901464ca800912b6013e154803c809302c40248295057e3f3a024cfcd05564432023c023004a00a601492630a6e04e2022c02508c900260049001051a462a021c06f01020afc155916e807b464c14690028077165c00640398e82014400740379f763edc15c8fbc80030854000403582820002019d39d000100c61768000805b1dcc000402b92ba0002014d5890001009ea458000804b1254000402389160002010c1130001007e24f8000803b1f5c000401b8f96000200bc1150001004e210800080231284000400f801e004480582b92021004616a82bf233d003e8bd8ff7051a45da004c2a90566402a003d22b00990016293800080071494000c01103aa044400280070142000400881d5053e000c0ed8345004e44c42da827502ce126410d803922160aec788875113a21bec89e4007800e00140088345001200d411680a1024e317c042400980220754000829f000600240e68eed000600040ed94f302cd0026000801103aa0a7c12d910a800f009400080050022075414f8007000600040ed8011068a0022002c0030002076c0088345003a00140078025000e0026aaa8316800f000c0b3910b226206547ed40038002001c001859d001200362f5803b0bc5002600881d50222000c00481810002001c00881d5053e035c2ce80fb1fb600b4abb88111146499c00688e7222900360008011068a15ac16d815d074a071c01340098002001c00881d5053e000c06b859d274a44e407d8fdb001a063c8854007800e00440ea8111004a002400080208013001c00881d50222003c001859d0002058c251801b1cfe179c2b88100800f00440ea81110006007c0cf80110012001c01182fd0302004c00081db068a00a47ed910b214e0124016806302be005c408913d24ce00ac89c8dcf13a21ed43af8c648057181c30792b680530004008802b03a9008e0118003003e067c0c0859d0b56000400881d5249a496402280590012031c117802900571dbc14f40298002076c0088fdb223a41b40168063002e2044933813107b602fa011c003003e00ec2ce8001091e12342f1401f8026005c011801f0315008e12f822d000203040ed4013802207540038001068a00a40098023091e121c14b4029800650e400881d500020d14015848f090e0a5c01481e8805700440ea80c7002e00a6000801103aa55fc08182b7112a0ad409d400f800200441a280250fd5000e0078003000a00040ed801103aa0d149b080250fd62b5c0b385e1034200a4148831705f2056404c8e79051e037c0264029802207540918029018d003e002801103aa000c01480c7000a000c000801103aa0a7c015802503b60d1404e40038002001400881d5003a0a7c003800f0a0e000c01880530906000400881d5053e0d1401c40038002001400181db002e139c02b80ca801f0014011800f0063000400881d5000a007414f94ab00572b5c0b3401d800a00440ea848f018e005c00f80a280070014003801103aa000c009800f802e007c0cb40038002001400881d5003a0a7c0038023001e00ec2b98e830005008e00880c703a900760028011068a07542478017003e00740478334803f00d400081db045a17ca00ec005000e00440ea8013032d003e17e8104801b00441a281510002076c0ea860d0c1e0514300816a8007050c000801103aa0a7c1a2815102da013cb3a96228003007c0188005001a00cc0158221002e000416f8e5d128e03ba000c037003a000c002800d006600ac007801103aa0004011803d1f52088403c8767054649da01ece8127ba03f49e5800b2ad1008e01b8009004606440c78fd3001a0014019802b003a000c3b3876d2ed100de0078166804700248858fcb001e008c880819302cd008e00280330022008a019c10f000500c600881d5000a031a00ec0050006004402f81d4801b00440ea8111006200440ea8003000200742848007001a1aac3b587652ed203b2006c2f9000238c400640318006128c00f8ac903e6079401882c703c500c600881d50002445a011c3450ef5007e2478002803b003c001801103aa000400e813d0222001a00ec003091e007c00881d5022207bc001801d02de05c417c80010946494c0f29117058e008c0e7401f800600740b8801f05f2008e7188128803f00740b882f9000600440ea801f04d2061c04782292849007e0368016803b000c00e872b0cc609da00ec00305f2007c00e85d30d1a0f5200ec00305f2007c00e81e0803f1c8cacb401d801e06142bc8074801f000c008801d03a90016008809a8007000c00882f703a9000e18080230006))) (q (ReplayFast.packedGroup 4 0x1400f80508017000c0108005003e0004008802500460104003800b030600bc160804d2e3a5cc4b5c8d4a8017015401d802c800f166c0064001803e000c0108007000a008c57c800100b1001e0008025000e03240028e8b00925ae408b4001800200440118047000a002c0578031023600dc3a0800f04c22f8a005c0232f09001e0118021000a001c00a97530c66002c0238033271a5e141dd400b8042001c00a97530c66002c01180250002001400b83810026004400e801900960194129401d80224cfc32396e701fa3cc4993401980d25c7400e4007804600940008021000a005c1c08013002201f4003801926a650044b086a104a64cc4025801d81d6007415982a9201100767ff828d2311006600880fd006e046c73f835b26621694350800f04e217f413092f91b35001e0118025000a5cc400340138022009c05397531d3600d40a386c512c25014a9e926301fa00fc993817d13d21adc021807304c2361c5028d308003008c012801f0042000c00b80050026000400e94610056006200ec01d01f90006000804e8033007c02280231cfe0e043a48271001e00e438686f500323b34ae2401da50a00f2009c0050042007c0118013003a5e14a3080dc803b007c0028023002e01641c0401b803e008c023978528c2003a009c01b003a) (q (ReplayFast.packedGroup 2 0x4008800500aa014a002c003000a007c0008011004a008c0058009000e0172004c003001e00a4004400b8046007c012800d005200040118025003e00140108003001600340928e7f04e20044014803702360054009874f00ae45f200ac2610052046a009cb370582365a006c00b002e008c01083810006) (ReplayFast.packedGroup 0 0x3000a1c1400d801f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40622 : (runProg 6 (evenMask 217) (s40622,get4 s40622 0) p40622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h64 h76 h79 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z6854 u68 68),(R u1 Z3 1)⟩,⟨(R Z1173 u24 24),Z4312,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2038 39),(R (R Z5272 u15 15) u79 79),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2737,Z5838,Z2737,Z2737⟩⟩,⟨⟨(R u14 Z255 14),Z3581,(R (R (R Z7203 u24 24) u74 74) u88 88),(R u14 Z255 14)⟩,⟨Z1422,Z4520,Z1422,Z1422⟩,⟨(R u108 Z2269 108),Z5373,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2861 u64 64),Z6118,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z538 u15 15),Z3800,(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z538 u15 15)⟩,⟨Z1606,(R (R Z4782 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u45 Z2394 45),Z5529,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2996,(R (R Z6462 u24 24) u88 88),Z2996,Z2996⟩⟩,⟨⟨Z989,Z4040,(R Z7762 u64 64),Z989⟩,⟨Z1847,(R (R Z5202 u15 15) u79 79),Z1847,Z1847⟩,⟨Z2575,Z5676,Z2575,Z2575⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6664,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,(R (R (R Z6905 u24 24) u74 74) u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),Z4352,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2070,(R (R Z5296 u15 15) u79 79),Z2070,Z2070⟩,⟨Z2764,Z5868,Z2764,Z2764⟩⟩,⟨⟨Z292,Z3632,(R (R (R Z7335 u24 24) u75 75) u88 88),Z292⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4579,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5399,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2887,(R (R Z6232 u64 64) u74 74),Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3856,(R (R Z7662 u24 24) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4824,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5578,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3026,(R Z6502 u92 92),Z3026,Z3026⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R Z4204 u15 15) u79 79),(R Z7807 u64 64),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z1917 109),(R (R Z5219 u15 15) u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),Z5710,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3232 u64 64),(R Z6710 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R Z6984 u92 92),(R u65 Z71 65)⟩,⟨Z1328,Z4422,Z1328,Z1328⟩,⟨(R u109 Z2110 109),(R (R Z5312 u15 15) u79 79),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,(R Z5994 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R Z349 u103 103),Z3706,(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z349 u103 103)⟩,⟨(R u93 Z1499 93),Z4660,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z5448,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u113 Z2939 113),(R Z6288 u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z924,Z3879,(R Z7689 u92 92),Z924⟩,⟨Z1761,Z4857,Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z5605,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3048,Z6548,Z3048,Z3048⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4228 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1961,(R (R Z5236 u15 15) u79 79),Z1961,Z1961⟩,⟨Z2652,Z5747,Z2652,Z2652⟩,⟨Z3293,(R Z6801 u68 68),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z160,Z3528,(R (R (R Z7107 u24 24) u88 88) u92 92),Z160⟩,⟨Z1370,Z4462,Z1370,Z1370⟩,⟨(R u108 Z2165 108),Z5345,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2818,(R (R Z6056 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z394 80),Z3759,(R Z7538 u64 64),(R u80 Z394 80)⟩,⟨(R u93 Z1533 93),Z4722,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5498,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2976,Z6426,Z2976,Z2976⟩⟩,⟨⟨Z962,Z3995,(R (R Z7731 u64 64) u92 92),Z962⟩,⟨Z1819,Z4894,Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z5645,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u108 Z3081 108),Z6594,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z1138,(R (R Z4248 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u39 Z1990 39),(R (R Z5254 u15 15) u79 79),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2674,Z5796,Z2674,Z2674⟩,⟨Z3309,(R (R Z6831 u68 68) u92 92),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z6860 u68 68),(R u1 Z18 1)⟩,⟨(R Z1195 u88 88),Z4322,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2042,(R (R Z5276 u15 15) u79 79),Z2042,Z2042⟩,⟨Z2746,Z5850,Z2746,Z2746⟩⟩,⟨⟨(R u14 Z262 14),Z3591,(R Z7248 u74 74),(R u14 Z262 14)⟩,⟨Z1431,Z4538,Z1431,Z1431⟩,⟨(R u108 Z2274 108),Z5378,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6148,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3813,(R (R (R Z7641 u24 24) u88 88) u92 92),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4789,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5539,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3002,(R (R Z6474 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z997,Z4047,Z7773,Z997⟩,⟨(R u108 Z1855 108),(R (R Z5206 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2579 49),Z5691,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3180 u64 64),(R Z6672 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R Z6958 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),Z4362,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2075,(R (R Z5300 u15 15) u79 79),Z2075,Z2075⟩,⟨Z2771,(R (R Z5907 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R Z298 u78 78),Z3642,(R Z7353 u75 75),(R Z298 u78 78)⟩,⟨(R u93 Z1487 93),Z4588,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2891 u88 88),(R (R (R Z6248 u24 24) u75 75) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3860,(R (R Z7673 u24 24) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z4831,Z1723,Z1723⟩,⟨(R u80 Z2481 80),Z5586,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3032,(R Z6520 u92 92),Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z4209 u15 15) u79 79),(R Z7839 u64 64),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1934,(R (R Z5223 u15 15) u79 79),Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z5722,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3237,(R (R (R Z6736 u24 24) u68 68) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R Z7000 u64 64),(R u1 Z90 1)⟩,⟨Z1333,Z4428,Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z5318,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,(R Z6006 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z353,Z3713,(R (R Z7506 u24 24) u88 88),Z353⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4672,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2323 109),Z5452,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2949,(R (R Z6354 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨Z930,Z3883,(R Z7697 u92 92),Z930⟩,⟨(R u39 Z1770 39),Z4863,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2515 113),Z5615,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3052,Z6558,Z3052,Z3052⟩⟩,⟨⟨Z1101,(R (R Z4234 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1967,(R (R Z5241 u15 15) u79 79),Z1967,Z1967⟩,⟨Z2660,Z5751,Z2660,Z2660⟩,⟨Z3297,(R (R Z6817 u64 64) u68 68),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3538,(R (R Z7115 u24 24) u88 88),(R Z165 u12 12)⟩,⟨Z1404,Z4476,Z1404,Z1404⟩,⟨(R Z2187 u74 74),Z5351,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2831,Z6066,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R (R Z7572 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R u29 Z1555 29),(R (R Z4769 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z5502,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2983,Z6436,Z2983,Z2983⟩⟩,⟨⟨Z970,Z4006,Z7736,Z970⟩,⟨Z1825,Z4900,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z5651,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3089,(R Z6600 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4252 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1998 39),(R (R Z5258 u15 15) u79 79),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2678,Z5803,Z2678,Z2678⟩,⟨Z3313,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R Z6872 u68 68),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),Z4330,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2046,(R (R Z5281 u15 15) u79 79),Z2046,Z2046⟩,⟨Z2750,Z5854,Z2750,Z2750⟩⟩,⟨⟨(R u14 Z267 14),Z3613,(R (R Z7264 u64 64) u74 74),(R u14 Z267 14)⟩,⟨(R u29 Z1468 29),Z4550,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2279 108),Z5383,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2869,(R (R (R Z6188 u24 24) u74 74) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z3829,(R (R Z7646 u24 24) u88 88),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1648 80),Z4797,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5555,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3009,(R (R Z6482 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z1004,(R (R Z4194 u15 15) u79 79),Z7785,Z1004⟩,⟨(R Z1867 u68 68),(R (R Z5210 u15 15) u79 79),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2589 49),Z5699,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3195,Z6692,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,(R (R Z6973 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1310,Z4376,Z1310,Z1310⟩,⟨(R Z2079 u103 103),(R (R Z5304 u15 15) u79 79),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2775,(R Z5978 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u39 Z310 39),Z3672,(R Z7362 u75 75),(R u39 Z310 39)⟩,⟨(R u93 Z1491 93),Z4604,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z5412,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u49 Z2901 49),(R Z6262 u75 75),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z904,Z3866,(R (R (R Z7677 u24 24) u64 64) u88 88),Z904⟩,⟨Z1737,Z4838,Z1737,Z1737⟩,⟨(R u49 Z2500 49),Z5595,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3038,(R (R Z6530 u64 64) u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4214 u15 15) u79 79),(R Z7852 u64 64),(R u29 Z1050 29)⟩,⟨Z1943,(R (R Z5228 u15 15) u79 79),Z1943,Z1943⟩,⟨Z2639,Z5736,Z2639,Z2639⟩,⟨Z3254,(R (R Z6755 u68 68) u74 74),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7025,(R u1 Z100 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4444,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨Z2146,Z5325,Z2146,Z2146⟩,⟨(R u39 Z2795 39),(R Z6024 u68 68),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z366,Z3722,(R (R Z7510 u24 24) u88 88),Z366⟩,⟨(R u29 Z1507 29),Z4696,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z5468,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2958,(R (R Z6402 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z934,Z3915,(R (R Z7704 u64 64) u92 92),Z934⟩,⟨(R u39 Z1784 39),Z4867,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2519 113),Z5624,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3067,(R Z6566 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z1114,(R (R Z4239 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1973,(R (R Z5245 u15 15) u79 79),Z1973,Z1973⟩,⟨Z2664,Z5758,Z2664,Z2664⟩,⟨Z3301,(R (R (R Z6821 u24 24) u68 68) u88 88),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3560,(R Z7126 u92 92),(R u1 Z201 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4498,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2209,Z5357,Z2209,Z2209⟩,⟨(R Z2837 u103 103),Z6080,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u14 Z476 14),Z3769,(R Z7583 u92 92),(R u14 Z476 14)⟩,⟨(R u29 Z1568 29),(R (R Z4773 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),Z5508,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2988,(R Z6446 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z980,Z4016,(R Z7740 u64 64),Z980⟩,⟨Z1834,(R (R Z5193 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z5657,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3100 u92 92),Z6614,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z1147 u88 88),Z4277,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,(R (R Z5263 u15 15) u79 79),Z2030,Z2030⟩,⟨(R u49 Z2687 49),Z5808,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3317,(R Z6843 u68 68),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z6882 u64 64) u68 68),(R u65 Z26 65)⟩,⟨(R u29 Z1261 29),Z4336,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2050,(R (R Z5292 u15 15) u79 79),Z2050,Z2050⟩,⟨Z2757,Z5864,Z2757,Z2757⟩⟩,⟨⟨Z283,Z3617,(R (R (R Z7320 u24 24) u75 75) u88 88),Z283⟩,⟨(R u29 Z1473 29),Z4568,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5387,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2877,(R Z6212 u74 74),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z3840,(R (R Z7654 u24 24) u88 88),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4811,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5572,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3018,(R (R (R Z6490 u24 24) u64 64) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z1012 u24 24),(R (R Z4200 u15 15) u79 79),(R Z7795 u64 64),(R Z1012 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5215 u15 15) u79 79),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2603 113),Z5704,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3207,Z6702,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R (R Z6978 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1321,Z4396,Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R (R Z5308 u15 15) u79 79),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,(R (R Z5986 u68 68) u92 92),Z2779,Z2779⟩⟩,⟨⟨Z329,Z3679,(R (R Z7387 u64 64) u75 75),Z329⟩,⟨(R u93 Z1495 93),Z4618,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z5421,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u113 Z2927 113),(R Z6278 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z920,Z3875,(R (R (R Z7681 u24 24) u64 64) u88 88),Z920⟩,⟨Z1755,Z4848,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z5599,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3044,Z6536,Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4219 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,(R (R Z5232 u15 15) u79 79),Z1951,Z1951⟩,⟨Z2648,Z5742,Z2648,Z2648⟩,⟨Z3261,(R (R Z6770 u68 68) u75 75),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R (R (R Z7056 u24 24) u75 75) u88 88),(R u65 Z126 65)⟩,⟨Z1360,Z4453,Z1360,Z1360⟩,⟨(R Z2159 u44 44),Z5340,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u39 Z2804 39),(R Z6038 u75 75),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3738,(R Z7519 u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1527 93),Z4708,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z5479,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2963,Z6412,Z2963,Z2963⟩⟩,⟨⟨Z954,Z3986,(R (R Z7711 u64 64) u92 92),Z954⟩,⟨(R Z1814 u103 103),Z4875,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z5640,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6572,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4243 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1983 39),(R (R Z5249 u15 15) u79 79),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2670,Z5779,Z2670,Z2670⟩,⟨Z3305,(R (R (R Z6827 u24 24) u68 68) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3569,(R Z7136 u64 64),(R u65 Z233 65)⟩,⟨Z1415,Z4508,Z1415,Z1415⟩,⟨(R u108 Z2217 108),Z5361,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2841,Z6094,Z2841,Z2841⟩⟩,⟨⟨Z528,Z3793,(R Z7622 u64 64),Z528⟩,⟨(R u93 Z1590 93),(R (R Z4778 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z5519,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2992,(R (R Z6454 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z984,Z4035,(R Z7747 u64 64),Z984⟩,⟨(R Z1843 u44 44),(R (R Z5197 u15 15) u79 79),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2555 113),Z5662,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6626 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z1169 u24 24),Z4296,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2034 39),(R (R Z5267 u15 15) u79 79),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2719 113),Z5812,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3323,(R (R Z6847 u64 64) u68 68),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R (R Z6855 u64 64) u68 68),(R u1 Z8 1)⟩,⟨Z1186,Z4316,Z1186,Z1186⟩,⟨(R u39 Z2039 39),(R (R Z5273 u15 15) u79 79),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2738,Z5844,Z2738,Z2738⟩⟩,⟨⟨(R u14 Z256 14),Z3585,(R (R Z7204 u74 74) u92 92),(R u14 Z256 14)⟩,⟨Z1424,Z4526,Z1424,Z1424⟩,⟨(R u108 Z2270 108),Z5375,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6122 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3801,(R (R (R Z7638 u24 24) u88 88) u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4783 u15 15) u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5531,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z2998,(R (R Z6464 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨Z991,Z4042,(R Z7767 u64 64),Z991⟩,⟨(R u108 Z1849 108),(R (R Z5203 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2576 49),Z5679,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6666,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,(R Z6914 u74 74),(R u65 Z32 65)⟩,⟨(R u93 Z1286 93),Z4356,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2071,(R (R Z5297 u15 15) u79 79),Z2071,Z2071⟩,⟨Z2768,Z5870,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u78 78),Z3633,(R (R (R Z7337 u24 24) u75 75) u88 88),(R Z294 u78 78)⟩,⟨(R u93 Z1484 93),Z4583,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5401,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R Z2888 u88 88),(R Z6242 u75 75),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3857,(R (R Z7663 u24 24) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4826,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2478 108),Z5580,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3029,(R Z6510 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z4206 u15 15) u79 79),(R Z7811 u64 64),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1920 u103 103),(R (R Z5220 u15 15) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),Z5715,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3233 u64 64),(R Z6712 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3458,(R Z6986 u92 92),(R (R Z87 u68 68) u74 74)⟩,⟨Z1329,Z4424,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z5314,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,(R Z5996 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3707,(R (R Z7502 u24 24) u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨Z1500,Z4662,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z5449,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2942,(R (R Z6290 u64 64) u75 75),Z2942,Z2942⟩⟩,⟨⟨Z925,Z3880,(R Z7691 u92 92),Z925⟩,⟨Z1762,Z4858,Z1762,Z1762⟩,⟨(R u113 Z2512 113),Z5606,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3049,Z6552,Z3049,Z3049⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4231 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1962,(R (R Z5237 u15 15) u79 79),Z1962,Z1962⟩,⟨Z2653,Z5748,Z2653,Z2653⟩,⟨Z3294,(R (R (R Z6806 u24 24) u68 68) u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3531,(R (R Z7110 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1380,Z4464,Z1380,Z1380⟩,⟨(R u108 Z2173 108),Z5347,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2820,(R Z6058 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3760,(R (R (R Z7567 u24 24) u88 88) u92 92),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1535 93),Z4724,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z5499,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2978,Z6428,Z2978,Z2978⟩⟩,⟨⟨Z967,Z3996,(R (R Z7732 u64 64) u92 92),Z967⟩,⟨Z1821,Z4896,Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z5646,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3083,Z6596,Z3083,Z3083⟩⟩,⟨⟨Z1139,(R (R Z4249 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u39 Z1993 39),(R (R Z5255 u15 15) u79 79),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2675,Z5797,Z2675,Z2675⟩,⟨Z3310,(R (R Z6833 u68 68) u92 92),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R Z6861 u68 68),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),Z4324,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2043,(R (R Z5278 u15 15) u79 79),Z2043,Z2043⟩,⟨Z2747,Z5851,Z2747,Z2747⟩⟩,⟨⟨Z263,Z3593,(R Z7249 u74 74),Z263⟩,⟨(R Z1434 u12 12),Z4542,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5379,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6166 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3823,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4792,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z5549,Z2435,Z2435⟩,⟨Z3003,(R (R Z6476 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z998,(R (R Z4190 u15 15) u79 79),Z7774,Z998⟩,⟨Z1856,(R (R Z5207 u15 15) u79 79),Z1856,Z1856⟩,⟨(R u49 Z2586 49),Z5694,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3181 u64 64),Z6680,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R (R Z6959 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1299 93),Z4364,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2076,(R (R Z5301 u15 15) u79 79),Z2076,Z2076⟩,⟨Z2772,Z5947,Z2772,Z2772⟩⟩,⟨⟨(R Z299 u78 78),Z3644,(R Z7354 u75 75),(R Z299 u78 78)⟩,⟨(R u93 Z1488 93),Z4596,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),Z5409,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2892 u88 88),(R (R Z6252 u75 75) u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3861,(R (R Z7674 u24 24) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z4834,Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z5587,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3034,(R Z6524 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z4210 u15 15) u79 79),(R Z7841 u64 64),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1936,(R (R Z5224 u15 15) u79 79),Z1936,Z1936⟩,⟨Z2628,Z5724,Z2628,Z2628⟩,⟨Z3242,(R (R Z6737 u68 68) u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7007,(R u1 Z91 1)⟩,⟨Z1342,Z4432,Z1342,Z1342⟩,⟨Z2133,Z5320,Z2133,Z2133⟩,⟨Z2791,(R Z6008 u68 68),Z2791,Z2791⟩⟩,⟨⟨Z354,Z3715,(R (R Z7507 u24 24) u88 88),Z354⟩,⟨(R u29 Z1504 29),Z4676,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z5453,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2950,(R (R Z6356 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨Z931,Z3884,(R Z7699 u92 92),Z931⟩,⟨(R u39 Z1771 39),Z4864,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2516 113),Z5619,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3054,Z6560,Z3054,Z3054⟩⟩,⟨⟨Z1102,(R (R Z4235 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1969,(R (R Z5242 u15 15) u79 79),Z1969,Z1969⟩,⟨Z2661,Z5752,Z2661,Z2661⟩,⟨Z3298,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3540,(R (R Z7116 u24 24) u88 88),(R Z166 u12 12)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4488,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2189,Z5353,Z2189,Z2189⟩,⟨(R Z2834 u103 103),Z6070,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3764,(R (R Z7575 u24 24) u88 88),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1557 29),(R (R Z4770 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z5503,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2984,Z6440,Z2984,Z2984⟩⟩,⟨⟨Z971,Z4008,Z7737,Z971⟩,⟨Z1828,Z4901,Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z5652,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u108 Z3090 108),Z6606,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z1144 u88 88),Z4254,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1999 39),(R (R Z5259 u15 15) u79 79),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2679,Z5804,Z2679,Z2679⟩,⟨Z3314,(R Z6839 u68 68),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R (R Z6873 u64 64) u68 68),(R u65 Z23 65)⟩,⟨Z1200,Z4331,Z1200,Z1200⟩,⟨Z2047,(R (R Z5282 u15 15) u79 79),Z2047,Z2047⟩,⟨Z2752,Z5857,Z2752,Z2752⟩⟩,⟨⟨Z270,Z3614,(R (R Z7271 u64 64) u74 74),Z270⟩,⟨(R u29 Z1469 29),Z4556,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2280 108),Z5384,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2871,(R (R Z6192 u74 74) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z3830,(R (R Z7649 u24 24) u88 88),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z4798,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5556,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3011,(R (R Z6484 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z1005,(R (R Z4196 u15 15) u79 79),(R Z7786 u64 64),Z1005⟩,⟨Z1871,(R (R Z5211 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z5700,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3196,Z6694,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,(R (R Z6974 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1311,Z4383,Z1311,Z1311⟩,⟨(R Z2080 u103 103),(R (R Z5305 u15 15) u79 79),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2776,(R Z5980 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u39 Z316 39),Z3674,(R Z7371 u75 75),(R u39 Z316 39)⟩,⟨(R u93 Z1492 93),Z4608,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5413,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u49 Z2902 49),(R Z6270 u75 75),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,Z3868,(R (R Z7678 u24 24) u88 88),Z906⟩,⟨Z1749,Z4844,Z1749,Z1749⟩,⟨(R u49 Z2502 49),Z5596,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3041,(R (R Z6532 u64 64) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4215 u15 15) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1945,(R (R Z5229 u15 15) u79 79),Z1945,Z1945⟩,⟨Z2645,Z5737,Z2645,Z2645⟩,⟨Z3258,(R (R Z6756 u68 68) u74 74),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R Z7026 u64 64),(R u1 Z102 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4448,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨Z2156,Z5326,Z2156,Z2156⟩,⟨Z2796,(R (R Z6026 u64 64) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3733,(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4697,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2329,Z5474,Z2329,Z2329⟩,⟨Z2959,(R (R Z6404 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨Z936,Z3946,(R Z7706 u92 92),Z936⟩,⟨Z1789,Z4871,Z1789,Z1789⟩,⟨(R u113 Z2520 113),Z5633,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6567 u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4240 u15 15) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1974,(R (R Z5246 u15 15) u79 79),Z1974,Z1974⟩,⟨Z2665,Z5759,Z2665,Z2665⟩,⟨Z3302,(R (R (R Z6823 u24 24) u68 68) u88 88),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3563,(R (R Z7127 u64 64) u92 92),(R u65 Z221 65)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4502,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R Z2210 u44 44),Z5358,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2838 u103 103),Z6084,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u14 Z477 14),Z3771,(R (R Z7587 u64 64) u92 92),(R u14 Z477 14)⟩,⟨(R u93 Z1580 93),(R (R Z4774 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z5511,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2989,(R Z6448 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z981,Z4023,Z7742,Z981⟩,⟨Z1837,(R (R Z5194 u15 15) u79 79),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z5658,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3105,Z6618,Z3105,Z3105⟩⟩,⟨⟨Z1148,Z4278,Z1148,Z1148⟩,⟨(R u39 Z2031 39),(R (R Z5264 u15 15) u79 79),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2705,Z5809,Z2705,Z2705⟩,⟨Z3318,(R Z6844 u68 68),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R (R Z6883 u64 64) u68 68),(R u65 Z27 65)⟩,⟨(R u29 Z1267 29),Z4344,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,(R (R Z5293 u15 15) u79 79),Z2067,Z2067⟩,⟨Z2759,Z5865,Z2759,Z2759⟩⟩,⟨⟨Z285,Z3618,(R Z7324 u75 75),Z285⟩,⟨(R u29 Z1474 29),Z4573,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5388,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2878,(R Z6216 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z830,Z3842,(R (R Z7657 u24 24) u88 88),Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4816,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),Z5573,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3019,(R (R (R Z6492 u24 24) u64 64) u88 88),Z3019,Z3019⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4201 u15 15) u79 79),(R Z7796 u64 64),(R Z1014 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5216 u15 15) u79 79),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2604 113),Z5705,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3208,Z6704,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R (R Z6979 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1322,Z4404,Z1322,Z1322⟩,⟨(R u45 Z2089 45),(R (R Z5309 u15 15) u79 79),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2780,(R (R Z5988 u68 68) u92 92),Z2780,Z2780⟩⟩,⟨⟨Z332,Z3680,(R (R Z7396 u64 64) u75 75),Z332⟩,⟨(R u93 Z1496 93),Z4620,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z5426,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u113 Z2928 113),(R Z6280 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z921,Z3876,(R (R (R Z7684 u24 24) u64 64) u88 88),Z921⟩,⟨Z1756,Z4852,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z5601,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3045,Z6538,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4220 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,(R (R Z5233 u15 15) u79 79),Z1954,Z1954⟩,⟨Z2649,Z5744,Z2649,Z2649⟩,⟨Z3263,(R (R Z6771 u68 68) u75 75),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R (R Z7083 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1363,Z4454,Z1363,Z1363⟩,⟨Z2161,Z5341,Z2161,Z2161⟩,⟨(R u39 Z2807 39),Z6046,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u80 Z381 80),Z3739,(R (R Z7521 u64 64) u92 92),(R u80 Z381 80)⟩,⟨(R u93 Z1528 93),Z4709,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5489,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨Z957,Z3990,(R (R Z7722 u64 64) u92 92),Z957⟩,⟨Z1815,Z4885,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z5642,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6578,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4244 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1984 39),(R (R Z5251 u15 15) u79 79),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2671,Z5780,Z2671,Z2671⟩,⟨Z3306,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z244,Z3570,Z7150,Z244⟩,⟨Z1417,Z4512,Z1417,Z1417⟩,⟨(R u108 Z2220 108),Z5362,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2843,(R Z6098 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z532,Z3794,(R (R (R Z7633 u24 24) u88 88) u92 92),Z532⟩,⟨(R u93 Z1592 93),(R (R Z4779 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5521,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z2993,(R (R Z6456 u24 24) u88 88),Z2993,Z2993⟩⟩,⟨⟨Z985,Z4036,Z7757,Z985⟩,⟨(R Z1844 u44 44),(R (R Z5198 u15 15) u79 79),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2556 113),Z5667,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6628 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z1170 u24 24),Z4298,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2035 39),(R (R Z5268 u15 15) u79 79),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2731,Z5813,Z2731,Z2731⟩,⟨Z3325,(R Z6848 u68 68),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R Z6857 u68 68),(R u1 Z11 1)⟩,⟨Z1187,Z4318,Z1187,Z1187⟩,⟨(R u39 Z2040 39),(R (R Z5274 u15 15) u79 79),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2742,Z5845,Z2742,Z2742⟩⟩,⟨⟨(R u14 Z258 14),Z3587,(R (R Z7214 u64 64) u74 74),(R u14 Z258 14)⟩,⟨Z1426,Z4528,Z1426,Z1426⟩,⟨(R u108 Z2271 108),Z5376,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2863 u24 24),(R (R Z6124 u24 24) u88 88),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3810,(R (R (R Z7639 u24 24) u88 88) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4784,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2411 109),Z5533,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z2999,(R (R Z6470 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z992,Z4043,(R Z7768 u64 64),Z992⟩,⟨Z1850,(R (R Z5204 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z5688,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3158,Z6668,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R (R (R Z6920 u24 24) u75 75) u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),Z4358,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2072,(R (R Z5298 u15 15) u79 79),Z2072,Z2072⟩,⟨Z2769,Z5872,Z2769,Z2769⟩⟩,⟨⟨(R Z295 u78 78),Z3639,(R (R (R Z7341 u24 24) u75 75) u88 88),(R Z295 u78 78)⟩,⟨(R u93 Z1485 93),Z4584,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2289 108),Z5402,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R Z2889 u88 88),(R Z6244 u75 75),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3858,(R (R Z7664 u24 24) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4827,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5582,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3030,(R Z6512 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z4207 u15 15) u79 79),(R Z7816 u64 64),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1924,(R (R Z5221 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z5720,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z6719 u24 24) u68 68) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z6990 u92 92),Z88⟩,⟨Z1330,Z4425,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5315,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,(R Z5999 u68 68),Z2785,Z2785⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3708,(R (R Z7503 u24 24) u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨(R u29 Z1501 29),Z4666,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z5450,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2946,Z6350,Z2946,Z2946⟩⟩,⟨⟨Z926,Z3881,(R Z7692 u92 92),Z926⟩,⟨Z1763,Z4859,Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z5607,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3050,Z6554,Z3050,Z3050⟩⟩,⟨⟨Z1091,(R (R Z4232 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1963,(R (R Z5238 u15 15) u79 79),Z1963,Z1963⟩,⟨Z2654,Z5749,Z2654,Z2654⟩,⟨Z3295,(R (R Z6807 u68 68) u92 92),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3533,(R (R Z7112 u24 24) u88 88),(R Z163 u12 12)⟩,⟨Z1382,Z4468,Z1382,Z1382⟩,⟨(R u108 Z2174 108),Z5348,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2822,Z6062,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R (R Z7568 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1553,Z4732,Z1553,Z1553⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5500,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2979,Z6432,Z2979,Z2979⟩⟩,⟨⟨Z968,Z3998,Z7733,Z968⟩,⟨Z1822,Z4897,Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z5648,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u108 Z3084 108),(R Z6598 u64 64),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z1140,(R (R Z4250 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u39 Z1995 39),(R (R Z5256 u15 15) u79 79),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2676,Z5798,Z2676,Z2676⟩,⟨Z3311,(R (R Z6834 u68 68) u92 92),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R (R Z6862 u64 64) u68 68),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),Z4326,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,(R (R Z5279 u15 15) u79 79),Z2044,Z2044⟩,⟨Z2748,Z5852,Z2748,Z2748⟩⟩,⟨⟨(R u14 Z264 14),Z3595,(R (R Z7256 u64 64) u74 74),(R u14 Z264 14)⟩,⟨(R Z1436 u12 12),Z4546,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5380,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2867,(R Z6180 u74 74),Z2867,Z2867⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3826,(R (R Z7643 u24 24) u88 88),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4794,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5552,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3005,(R (R Z6478 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z999,(R (R Z4192 u15 15) u79 79),(R Z7775 u64 64),Z999⟩,⟨(R u108 Z1858 108),(R (R Z5208 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2587 49),Z5697,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3182 u64 64),(R Z6688 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R (R (R Z6971 u24 24) u88 88) u92 92),(R u1 Z38 1)⟩,⟨Z1304,Z4368,Z1304,Z1304⟩,⟨(R Z2077 u103 103),(R (R Z5302 u15 15) u79 79),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2773,(R (R Z5964 u68 68) u74 74),Z2773,Z2773⟩⟩,⟨⟨Z300,Z3649,(R Z7356 u75 75),Z300⟩,⟨(R u93 Z1489 93),Z4600,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z5410,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2893,(R Z6256 u75 75),Z2893,Z2893⟩⟩,⟨⟨Z883,Z3863,(R (R Z7675 u24 24) u88 88),Z883⟩,⟨Z1735,Z4836,Z1735,Z1735⟩,⟨(R u49 Z2493 49),Z5592,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3035,(R Z6526 u92 92),Z3035,Z3035⟩⟩,⟨⟨Z1042,(R (R Z4211 u15 15) u79 79),(R Z7842 u64 64),Z1042⟩,⟨Z1937,(R (R Z5225 u15 15) u79 79),Z1937,Z1937⟩,⟨Z2633,Z5733,Z2633,Z2633⟩,⟨Z3245,(R (R Z6747 u64 64) u68 68),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7014,(R u1 Z92 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4436,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2136,Z5322,Z2136,Z2136⟩,⟨(R u39 Z2793 39),(R Z6016 u68 68),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z357,Z3716,(R (R Z7508 u24 24) u88 88),Z357⟩,⟨(R u29 Z1505 29),Z4688,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5459,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2952,(R Z6360 u92 92),Z2952,Z2952⟩⟩,⟨⟨Z932,Z3885,(R Z7700 u92 92),Z932⟩,⟨(R u39 Z1782 39),Z4865,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2517 113),Z5620,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3056,Z6562,Z3056,Z3056⟩⟩,⟨⟨Z1105,(R (R Z4236 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1971,(R (R Z5243 u15 15) u79 79),Z1971,Z1971⟩,⟨Z2662,Z5754,Z2662,Z2662⟩,⟨Z3299,(R (R (R Z6819 u24 24) u68 68) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3542,(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z167 u12 12)⟩,⟨(R Z1408 u92 92),Z4492,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2203,Z5354,Z2203,Z2203⟩,⟨Z2835,Z6072,Z2835,Z2835⟩⟩,⟨⟨(R u14 Z465 14),Z3765,(R (R Z7576 u24 24) u88 88),(R u14 Z465 14)⟩,⟨(R u29 Z1564 29),(R (R Z4771 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),Z5505,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2985,Z6442,Z2985,Z2985⟩⟩,⟨⟨Z972,Z4011,Z7738,Z972⟩,⟨Z1830,Z4902,Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z5654,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u108 Z3092 108),Z6608,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z1145 u88 88),Z4262,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2001 39),(R (R Z5261 u15 15) u79 79),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2680,Z5806,Z2680,Z2680⟩,⟨Z3315,(R Z6840 u68 68),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z6875 u68 68),(R u65 Z24 65)⟩,⟨Z1254,Z4332,Z1254,Z1254⟩,⟨Z2048,(R (R Z5283 u15 15) u79 79),Z2048,Z2048⟩,⟨Z2754,Z5859,Z2754,Z2754⟩⟩,⟨⟨Z276,Z3615,(R (R Z7291 u64 64) u74 74),Z276⟩,⟨(R u29 Z1470 29),Z4563,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5385,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2872,(R Z6194 u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z3832,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1659,Z4800,Z1659,Z1659⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5567,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3012,(R (R Z6486 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z1009,(R (R Z4197 u15 15) u79 79),Z7788,Z1009⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5212 u15 15) u79 79),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2591 49),Z5701,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3205,Z6696,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R (R Z6976 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1315,Z4386,Z1315,Z1315⟩,⟨(R Z2081 u103 103),(R (R Z5306 u15 15) u79 79),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2777,(R (R (R Z5982 u24 24) u68 68) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u39 Z319 39),Z3675,(R Z7374 u75 75),(R u39 Z319 39)⟩,⟨(R u93 Z1493 93),Z4612,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z5414,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2916,(R Z6272 u75 75),Z2916,Z2916⟩⟩,⟨⟨Z907,Z3873,(R (R Z7679 u24 24) u88 88),Z907⟩,⟨Z1750,Z4845,Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z5597,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3042,Z6534,Z3042,Z3042⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4216 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1946,(R (R Z5230 u15 15) u79 79),Z1946,Z1946⟩,⟨Z2646,Z5738,Z2646,Z2646⟩,⟨Z3259,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,(R Z7030 u64 64),(R u1 Z103 1)⟩,⟨(R Z1358 u74 74),Z4449,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2157 u44 44),Z5327,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u39 Z2797 39),(R (R Z6028 u64 64) u68 68),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3735,(R Z7516 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),Z4700,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z5475,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2961,(R Z6406 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z941,(R (R Z3983 u15 15) u79 79),(R Z7708 u92 92),Z941⟩,⟨(R Z1812 u103 103),Z4872,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z5634,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3074 u64 64),(R Z6568 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4241 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1975,(R (R Z5247 u15 15) u79 79),Z1975,Z1975⟩,⟨Z2667,Z5760,Z2667,Z2667⟩,⟨Z3303,(R (R (R Z6825 u24 24) u68 68) u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3564,Z7132,(R u65 Z227 65)⟩,⟨(R Z1412 u75 75),Z4504,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2211 u44 44),Z5359,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2839 u103 103),Z6090,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z478 14),Z3773,Z7589,(R u14 Z478 14)⟩,⟨(R u93 Z1581 93),(R (R Z4775 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2381 u78 78),Z5516,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z2990,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z982,Z4024,Z7745,Z982⟩,⟨(R Z1839 u44 44),(R (R Z5195 u15 15) u79 79),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2553 113),Z5660,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6620,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1161,Z4280,Z1161,Z1161⟩,⟨(R u39 Z2032 39),(R (R Z5265 u15 15) u79 79),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2708 113),Z5810,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3319,(R Z6845 u68 68),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R (R Z6889 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u29 Z1273 29),Z4348,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2068,(R (R Z5294 u15 15) u79 79),Z2068,Z2068⟩,⟨Z2762,Z5866,Z2762,Z2762⟩⟩,⟨⟨Z286,Z3619,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z286⟩,⟨(R u29 Z1476 29),Z4575,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2285 108),Z5389,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2880,(R Z6220 u74 74),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3848,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4819,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2472 108),Z5576,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3021,(R Z6496 u92 92),Z3021,Z3021⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4202 u15 15) u79 79),Z7805,(R Z1015 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5217 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z5706,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3209,(R Z6706 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R (R Z6980 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1323,Z4408,Z1323,Z1323⟩,⟨(R u45 Z2096 45),(R (R Z5310 u15 15) u79 79),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2781,(R Z5990 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R Z347 u79 79),Z3684,(R (R Z7489 u24 24) u88 88),(R Z347 u79 79)⟩,⟨(R u93 Z1497 93),Z4652,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z5434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u113 Z2933 113),(R Z6284 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z922,Z3877,(R (R (R Z7686 u24 24) u64 64) u88 88),Z922⟩,⟨Z1759,Z4855,Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z5603,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3046,Z6540,Z3046,Z3046⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4226 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,(R (R Z5234 u15 15) u79 79),Z1956,Z1956⟩,⟨Z2650,Z5745,Z2650,Z2650⟩,⟨Z3291,(R (R Z6773 u68 68) u75 75),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,Z7093,(R u65 Z130 65)⟩,⟨Z1368,Z4456,Z1368,Z1368⟩,⟨(R Z2162 u44 44),Z5342,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2815,Z6050,Z2815,Z2815⟩⟩,⟨⟨Z383,Z3756,Z7526,Z383⟩,⟨(R u93 Z1530 93),Z4712,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z5494,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2970,Z6416,Z2970,Z2970⟩⟩,⟨⟨Z959,Z3991,(R Z7724 u92 92),Z959⟩,⟨(R Z1817 u103 103),Z4887,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z5643,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3079,Z6580,Z3079,Z3079⟩⟩,⟨⟨Z1127,(R (R Z4245 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u39 Z1987 39),(R (R Z5252 u15 15) u79 79),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2672,Z5785,Z2672,Z2672⟩,⟨Z3307,(R (R Z6829 u68 68) u92 92),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z247,Z3572,(R Z7151 u64 64),Z247⟩,⟨Z1418,Z4514,Z1418,Z1418⟩,⟨(R u108 Z2223 108),Z5368,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2846,(R Z6100 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3795,(R (R (R Z7634 u24 24) u88 88) u92 92),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1594 93),(R (R Z4780 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z5526,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2994,(R (R Z6458 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z986,Z4038,(R Z7758 u64 64),Z986⟩,⟨Z1845,(R (R Z5199 u15 15) u79 79),Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z5674,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6656,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1171 u24 24),Z4300,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z2036 39),(R (R Z5270 u15 15) u79 79),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2734,Z5815,Z2734,Z2734⟩,⟨Z3326,(R Z6850 u68 68),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R Z6859 u68 68),(R u1 Z16 1)⟩,⟨Z1193,Z4320,Z1193,Z1193⟩,⟨Z2041,(R (R Z5275 u15 15) u79 79),Z2041,Z2041⟩,⟨Z2745,Z5846,Z2745,Z2745⟩⟩,⟨⟨(R u14 Z261 14),Z3589,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),(R u14 Z261 14)⟩,⟨Z1428,Z4530,Z1428,Z1428⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5377,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6135,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3811,(R (R (R Z7640 u24 24) u88 88) u92 92),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4787,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),Z5537,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3000,(R (R Z6472 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨Z993,Z4044,Z7770,Z993⟩,⟨(R u108 Z1852 108),(R (R Z5205 u15 15) u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2578 49),Z5690,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3175,(R Z6670 u64 64),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R (R Z6947 u24 24) u88 88),Z35⟩,⟨(R u93 Z1292 93),Z4360,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,(R (R Z5299 u15 15) u79 79),Z2073,Z2073⟩,⟨Z2770,Z5879,Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),Z3641,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),(R Z297 u78 78)⟩,⟨(R u93 Z1486 93),Z4587,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z5403,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2890 u88 88),(R (R (R Z6246 u24 24) u75 75) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3859,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z4828,Z1712,Z1712⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5584,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3031,(R Z6518 u92 92),Z3031,Z3031⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4208 u15 15) u79 79),(R Z7817 u64 64),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1930,(R (R Z5222 u15 15) u79 79),Z1930,Z1930⟩,⟨(R u113 Z2616 113),Z5721,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3235 u64 64),(R (R Z6720 u68 68) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R Z6991 u64 64) u92 92),(R u1 Z89 1)⟩,⟨Z1332,Z4426,Z1332,Z1332⟩,⟨(R u109 Z2121 109),Z5317,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,(R Z6000 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3710,(R (R Z7504 u24 24) u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1502 29),Z4668,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z5451,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2947,Z6352,Z2947,Z2947⟩⟩,⟨⟨Z927,Z3882,(R (R Z7696 u64 64) u92 92),Z927⟩,⟨Z1765,Z4861,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z5608,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3051,Z6556,Z3051,Z3051⟩⟩,⟨⟨Z1095,(R (R Z4233 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1966,(R (R Z5240 u15 15) u79 79),Z1966,Z1966⟩,⟨Z2659,Z5750,Z2659,Z2659⟩,⟨Z3296,(R Z6813 u68 68),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z164,Z3536,(R (R Z7114 u24 24) u88 88),Z164⟩,⟨Z1401,Z4470,Z1401,Z1401⟩,⟨(R u108 Z2176 108),Z5350,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2828,Z6064,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R (R Z7570 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R u29 Z1554 29),(R (R Z4768 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5501,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2982,Z6434,Z2982,Z2982⟩⟩,⟨⟨Z969,Z4000,Z7735,Z969⟩,⟨Z1824,Z4898,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z5649,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u108 Z3086 108),(R Z6599 u64 64),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z4251 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z5257 u15 15) u79 79),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2677,Z5802,Z2677,Z2677⟩,⟨Z3312,(R (R Z6837 u68 68) u92 92),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R Z6871 u68 68),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),Z4328,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2045,(R (R Z5280 u15 15) u79 79),Z2045,Z2045⟩,⟨Z2749,Z5853,Z2749,Z2749⟩⟩,⟨⟨(R u14 Z265 14),Z3596,(R Z7257 u74 74),(R u14 Z265 14)⟩,⟨(R Z1437 u12 12),Z4548,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5381,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2868,(R (R (R Z6186 u24 24) u74 74) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3827,(R (R Z7644 u24 24) u88 88),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u80 Z1642 80),Z4796,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5554,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3006,(R (R Z6480 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨Z1003,(R (R Z4193 u15 15) u79 79),Z7784,Z1003⟩,⟨(R u108 Z1861 108),(R (R Z5209 u15 15) u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2588 49),Z5698,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3183,Z6690,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R (R Z6972 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1307,Z4372,Z1307,Z1307⟩,⟨(R Z2078 u103 103),(R (R Z5303 u15 15) u79 79),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2774,(R (R Z5968 u68 68) u75 75),Z2774,Z2774⟩⟩,⟨⟨(R u39 Z307 39),Z3656,(R (R Z7361 u64 64) u75 75),(R u39 Z307 39)⟩,⟨(R u93 Z1490 93),Z4602,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5411,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u49 Z2895 49),(R Z6258 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z894,Z3864,(R (R Z7676 u24 24) u88 88),Z894⟩,⟨Z1736,Z4837,Z1736,Z1736⟩,⟨(R u49 Z2497 49),Z5593,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3037,(R Z6528 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4212 u15 15) u79 79),(R Z7847 u64 64),(R u29 Z1044 29)⟩,⟨Z1940,(R (R Z5226 u15 15) u79 79),Z1940,Z1940⟩,⟨Z2634,Z5735,Z2634,Z2634⟩,⟨Z3246,(R (R Z6754 u68 68) u74 74),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R Z7015 u64 64),(R u1 Z99 1)⟩,⟨(R Z1355 u92 92),Z4442,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2145,Z5324,Z2145,Z2145⟩,⟨Z2794,(R Z6020 u68 68),Z2794,Z2794⟩⟩,⟨⟨Z360,Z3719,(R (R Z7509 u24 24) u88 88),Z360⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4694,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2326 109),Z5464,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2953,Z6392,Z2953,Z2953⟩⟩,⟨⟨Z933,Z3886,(R Z7703 u92 92),Z933⟩,⟨(R u39 Z1783 39),Z4866,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2518 113),Z5621,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3061,Z6564,Z3061,Z3061⟩⟩,⟨⟨Z1112,(R (R Z4238 u15 15) u79 79),Z1112,Z1112⟩,⟨Z1972,(R (R Z5244 u15 15) u79 79),Z1972,Z1972⟩,⟨Z2663,Z5757,Z2663,Z2663⟩,⟨Z3300,(R (R (R Z6820 u24 24) u68 68) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3559,(R Z7120 u92 92),(R u1 Z195 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4496,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨Z2204,Z5356,Z2204,Z2204⟩,⟨(R Z2836 u103 103),Z6078,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z466 14),Z3767,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u14 Z466 14)⟩,⟨(R u29 Z1566 29),(R (R Z4772 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z5507,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2987,Z6444,Z2987,Z2987⟩⟩,⟨⟨Z979,Z4012,Z7739,Z979⟩,⟨Z1831,Z4903,Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z5656,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u108 Z3095 108),Z6612,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z1146,Z4274,Z1146,Z1146⟩,⟨(R u39 Z2002 39),(R (R Z5262 u15 15) u79 79),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2682 49),Z5807,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3316,(R Z6842 u68 68),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R Z6877 u64 64) u68 68),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),Z4334,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,(R (R Z5284 u15 15) u79 79),Z2049,Z2049⟩,⟨Z2755,Z5863,Z2755,Z2755⟩⟩,⟨⟨Z277,Z3616,(R (R (R Z7308 u24 24) u75 75) u88 88),Z277⟩,⟨(R u29 Z1472 29),Z4564,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2282 108),Z5386,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2874,(R Z6196 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z823 80),Z3835,(R (R Z7652 u24 24) u88 88),(R u80 Z823 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4803,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5569,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3016,(R (R Z6488 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R Z1011 u24 24),(R (R Z4198 u15 15) u79 79),(R Z7790 u64 64),(R Z1011 u24 24)⟩,⟨(R u45 Z1879 45),(R (R Z5213 u15 15) u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2602 113),Z5702,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3206,(R Z6698 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,(R (R Z6977 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1317,Z4388,Z1317,Z1317⟩,⟨Z2082,(R (R Z5307 u15 15) u79 79),Z2082,Z2082⟩,⟨Z2778,(R (R (R Z5984 u24 24) u68 68) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z321 u15 15),Z3677,(R (R Z7376 u64 64) u75 75),(R Z321 u15 15)⟩,⟨(R u93 Z1494 93),Z4616,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z5415,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2921 113),(R Z6276 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z908,Z3874,(R (R Z7680 u24 24) u88 88),Z908⟩,⟨Z1751,Z4846,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z5598,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3043,Z6535,Z3043,Z3043⟩⟩,⟨⟨Z1065,(R (R Z4218 u15 15) u79 79),Z1065,Z1065⟩,⟨Z1948,(R (R Z5231 u15 15) u79 79),Z1948,Z1948⟩,⟨Z2647,Z5740,Z2647,Z2647⟩,⟨Z3260,(R (R Z6769 u68 68) u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R Z7054 u75 75),(R u1 Z104 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4452,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R Z2158 u44 44),Z5330,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2802,Z6030,Z2802,Z2802⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3737,(R Z7517 u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4706,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2331 45),Z5476,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2962,(R Z6408 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z953,(R (R Z3984 u15 15) u79 79),(R Z7710 u92 92),Z953⟩,⟨(R Z1813 u103 103),Z4874,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z5638,Z2522,Z2522⟩,⟨(R (R Z3075 u44 44) u64 64),Z6570,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4242 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1976,(R (R Z5248 u15 15) u79 79),Z1976,Z1976⟩,⟨Z2669,Z5774,Z2669,Z2669⟩,⟨Z3304,(R (R (R Z6826 u24 24) u68 68) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3566,Z7133,(R u65 Z232 65)⟩,⟨Z1414,Z4506,Z1414,Z1414⟩,⟨(R Z2212 u44 44),Z5360,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2840,Z6092,Z2840,Z2840⟩⟩,⟨⟨(R Z483 u12 12),Z3774,(R Z7611 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1583 93),(R (R Z4777 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,Z5518,Z2382,Z2382⟩,⟨Z2991,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z983,Z4032,Z7746,Z983⟩,⟨(R Z1840 u44 44),(R (R Z5196 u15 15) u79 79),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2554 113),Z5661,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6622,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1167,Z4288,Z1167,Z1167⟩,⟨(R u39 Z2033 39),(R (R Z5266 u15 15) u79 79),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u113 Z2714 113),Z5811,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3320,(R Z6846 u68 68),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3382,(R Z6890 u92 92),(R u65 Z29 65)⟩,⟨Z1278,Z4350,Z1278,Z1278⟩,⟨Z2069,(R (R Z5295 u15 15) u79 79),Z2069,Z2069⟩,⟨Z2763,Z5867,Z2763,Z2763⟩⟩,⟨⟨Z289,Z3620,(R (R (R Z7334 u24 24) u75 75) u88 88),Z289⟩,⟨(R u29 Z1477 29),Z4576,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5398,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2883,(R Z6224 u74 74),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3854,(R (R Z7661 u24 24) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4822,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2473 108),Z5577,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3023,(R Z6500 u92 92),Z3023,Z3023⟩⟩,⟨⟨Z1019,(R (R Z4203 u15 15) u79 79),Z7806,Z1019⟩,⟨(R u109 Z1906 109),(R (R Z5218 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z5707,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3211,(R Z6708 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R (R (R Z6981 u24 24) u64 64) u88 88),(R u65 Z68 65)⟩,⟨Z1327,Z4412,Z1327,Z1327⟩,⟨Z2107,(R (R Z5311 u15 15) u79 79),Z2107,Z2107⟩,⟨Z2782,(R Z5992 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3697,Z7496,(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1498 93),Z4656,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z5438,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u113 Z2934 113),(R Z6286 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z923,Z3878,(R Z7688 u92 92),Z923⟩,⟨Z1760,Z4856,Z1760,Z1760⟩,⟨(R u113 Z2510 113),Z5604,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3047,Z6546,Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4227 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,(R (R Z5235 u15 15) u79 79),Z1960,Z1960⟩,⟨Z2651,Z5746,Z2651,Z2651⟩,⟨Z3292,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3527,(R (R Z7095 u24 24) u88 88),(R (R Z139 u68 68) u75 75)⟩,⟨Z1369,Z4458,Z1369,Z1369⟩,⟨(R u108 Z2164 108),Z5343,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2817,(R (R Z6054 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z388 80),Z3758,Z7534,(R u80 Z388 80)⟩,⟨(R u93 Z1531 93),Z4716,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z5496,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2973,Z6420,Z2973,Z2973⟩⟩,⟨⟨Z960,Z3992,(R (R Z7726 u64 64) u92 92),Z960⟩,⟨Z1818,Z4888,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z5644,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3080,Z6592,Z3080,Z3080⟩⟩,⟨⟨Z1128,(R (R Z4247 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u39 Z1989 39),(R (R Z5253 u15 15) u79 79),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2673,Z5788,Z2673,Z2673⟩,⟨Z3308,(R (R Z6830 u68 68) u92 92),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u14 Z249 14),Z3575,(R Z7162 u64 64),(R u14 Z249 14)⟩,⟨Z1420,Z4518,Z1420,Z1420⟩,⟨(R Z2241 u75 75),Z5371,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2852,Z6114,Z2852,Z2852⟩⟩,⟨⟨(R Z536 u12 12),Z3799,(R (R (R Z7635 u24 24) u88 88) u92 92),(R Z536 u12 12)⟩,⟨(R Z1604 u79 79),(R (R Z4781 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5527,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z2995,(R (R Z6460 u24 24) u88 88),Z2995,Z2995⟩⟩,⟨⟨Z988,Z4039,Z7760,Z988⟩,⟨(R u108 Z1846 108),(R (R Z5201 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2558 113),Z5675,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6660,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1172 u24 24),Z4306,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2037 39),(R (R Z5271 u15 15) u79 79),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2736,Z5816,Z2736,Z2736⟩,⟨Z3327,(R Z6853 u68 68),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40622 ok40622)
